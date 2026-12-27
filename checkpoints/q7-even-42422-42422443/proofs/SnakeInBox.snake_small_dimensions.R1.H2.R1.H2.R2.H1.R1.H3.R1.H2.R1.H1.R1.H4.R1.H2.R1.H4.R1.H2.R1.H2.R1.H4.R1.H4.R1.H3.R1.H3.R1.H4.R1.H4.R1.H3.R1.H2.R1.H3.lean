import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s40638 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16577781943) (lf 828759095103651888) (lf 90117)) (node (lf 1297071879269629968) (lf 981871589245796382) (lf 8560172038198548529174) (lf 1297071879269629968)) (node (lf 35738221977645) (lf 8855355976573503766558) (lf 35738221977645) (lf 35738221977645)) (node (lf 52233044189211) (lf 9298194966416557129828) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 1384593) (lf 3227927) (lf 107758784020548) (lf 1384593)) (node (lf 1400875) (lf 837769595174993974) (lf 7231970443788607258660) (lf 1400875)) (node (lf 106115490054320) (lf 8855392013067104190508) (lf 106115490054320) (lf 106115490054320)) (node (lf 122610245034143) (lf 747675610113163278) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 936845489248256140) (lf 3342661) (lf 6936651389728249266190) (lf 936845489248256140)) (node (lf 1071961176731336846) (lf 1035933474257108999) (lf 8117504250012521594950) (lf 1071961176731336846)) (node (lf 13893197963) (lf 8043645207327418089526) (lf 13893197963) (lf 13893197963)) (node (lf 16175145189) (lf 1130500273559961622) (lf 16175145189) (lf 16175145189))) (node (node (lf 14698143899) (lf 3441003) (lf 7231862348601457147924) (lf 14698143899)) (node (lf 101717107957927) (lf 1080983764853276677) (lf 101717107957927) (lf 101717107957927)) (node (lf 101553901283135817486237712) (lf 8412634137495366893632) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175194319) (lf 107758783856672) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1597575) (lf 8389369917) (lf 1022438073504071728) (lf 1597575)) (node (lf 55528894275619) (lf 864785690750451719) (lf 999883785980084250) (lf 55528894275619)) (node (lf 35738356244511) (lf 8855473070163815612446) (lf 35738356244511) (lf 35738356244511)) (node (lf 120410684874907) (lf 138004279394403) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 13624270987) (lf 3326245) (lf 1130524466037358662) (lf 13624270987)) (node (lf 33538393350181) (lf 1080963975053443126) (lf 7010591507102250238000) (lf 33538393350181)) (node (lf 125907840311491) (lf 1080963973643681844) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859747) (lf 137998239465486) (lf 1859747) (lf 1859747))) (node (node (lf 1220629) (lf 3260753) (lf 8191048001141289992206) (lf 1220629)) (node (lf 16174686377) (lf 1026932871938015237) (lf 16174686377) (lf 16174686377)) (node (lf 100344827939109294114897932) (lf 8855392018564662329398) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 811051) (lf 124804636803094) (lf 811051) (lf 811051))) (node (node (lf 14832607387) (lf 3252619) (lf 8560280123490093989908) (lf 14832607387)) (node (lf 9076653869361651925142) (lf 1135033558861054054) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16174948497) (lf 8486484164185122619456) (lf 16174948497) (lf 16174948497)) (node (lf 132507191877809) (lf 138003608223776) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1613957) (lf 3260675) (lf 1022424880169648188) (lf 1613957)) (node (lf 10847144904496058220550) (lf 1135001672419213317) (lf 999895880608120864) (lf 10847144904496058220550)) (node (lf 105015911309471) (lf 7822239236948668891180) (lf 105015911309471) (lf 105015911309471)) (node (lf 16980353243) (lf 792710506875322380) (lf 16980353243) (lf 16980353243))) (node (node (lf 13758505101) (lf 3260721) (lf 639588115048153100) (lf 13758505101)) (node (lf 103915728511141) (lf 954865384510095418) (lf 8117450199120411656248) (lf 103915728511141)) (node (lf 8486430125394151096454) (lf 1035933474257109044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8707908163813707907236) (lf 828743701940862996) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 100615985504407) (lf 3293529) (lf 7010555459613533536270) (lf 100615985504407)) (node (lf 92484965266054652776169490) (lf 1026933973664432206) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 52232238784583) (lf 8486367067296275890234) (lf 52232238784583) (lf 52232238784583)) (node (lf 1663147) (lf 846761398985261082) (lf 1663147) (lf 1663147))) (node (node (lf 34636831121431) (lf 3539327) (lf 891795194289324054) (lf 34636831121431)) (node (lf 12953526425) (lf 864777994169122846) (lf 12953526425) (lf 12953526425)) (node (lf 64327672078421) (lf 9298113888429124780108) (lf 64327672078421) (lf 64327672078421)) (node (lf 1666395640378834994) (lf 882795693562429476) (lf 1666395640378834994) (lf 1666395640378834994)))) (node (node (node (lf 335889) (lf 3293453) (lf 882809987213590590) (lf 335889)) (node (lf 3288670245) (lf 116557158711348) (lf 999906875724562464) (lf 3288670245)) (node (lf 35738221944865) (lf 8043645201829859950636) (lf 35738221944865) (lf 35738221944865)) (node (lf 16980353237) (lf 1130517865075179532) (lf 16980353237) (lf 16980353237))) (node (node (lf 1140973581) (lf 3277113) (lf 8191147079233580695564) (lf 1140973581)) (node (lf 12819243179) (lf 918839886160166976) (lf 8560181067388035842110) (lf 12819243179)) (node (lf 14027399367) (lf 1135026961187029044) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 137998642118676) (lf 1908841) (lf 1908841))) (node (node (lf 5972959257) (lf 3457381) (lf 8191345238716696985614) (lf 5972959257)) (node (lf 93091568007182266614972436) (lf 1026937272199315540) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122609573945487) (lf 8486457139288823463994) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177901) (lf 90166597550112) (lf 16175177901) (lf 16175177901))) (node (node (lf 122606218076303) (lf 837756401035460638) (lf 7010609507207108591638) (lf 122606218076303)) (node (lf 105016045559963) (lf 8412553054010376405022) (lf 105016045559963) (lf 105016045559963)) (node (lf 1098999269653250196) (lf 8855473096552094679118) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9224480056518695862450) (lf 828753597545512998) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 155659) (lf 135256306679992) (lf 1022421580829409328) (lf 155659)) (node (lf 2617548835) (lf 1035914784774340638) (lf 990874387568328726) (lf 2617548835)) (node (lf 11658900736126696767532) (lf 8412643126002923978782) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 50033349713947) (lf 137998239555598) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1646761) (lf 3277083) (lf 1022438074846249028) (lf 1646761)) (node (lf 1417387) (lf 918834384642424837) (lf 8191210142822503530532) (lf 1417387)) (node (lf 13624713411) (lf 9298140892434703007788) (lf 13624713411) (lf 13624713411)) (node (lf 14899970256) (lf 828740403405979662) (lf 14899970256) (lf 14899970256))) (node (node (lf 3422724115) (lf 3375437) (lf 7674521152677973508110) (lf 3422724115)) (node (lf 62126769446957) (lf 1080969472745799744) (lf 1044956066809086040) (lf 62126769446957)) (node (lf 1679437) (lf 9298023804341949300790) (lf 1679437) (lf 1679437)) (node (lf 15638241449) (lf 1022420479572934678) (lf 15638241449) (lf 15638241449))) (node (node (lf 14698111115) (lf 3375473) (lf 8117360107336654782484) (lf 14698111115)) (node (lf 135802505339063) (lf 1135026961791287386) (lf 135802505339063) (lf 135802505339063)) (node (lf 14027448525) (lf 7822347334334842257472) (lf 14027448525) (lf 14027448525)) (node (lf 1958095) (lf 124807857881120) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1335443) (lf 1139548161054703804) (lf 1130525564072607792) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 927836090298646572) (lf 8191210137324945391642) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 837764092583641132) (lf 4362592287) (lf 4362592287)) (node (lf 9224362949183415074970) (lf 1022398488668962828) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1155085) (lf 3260711) (lf 1044959921408114758) (lf 1155085)) (node (lf 90671650296583557193433100) (lf 1135007170581987382) (lf 7305757426680649449520) (lf 90671650296583557193433100)) (node (lf 7822338331541218279556) (lf 927843783054671924) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 107598678076773038304280612) (lf 693635713119502356) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10182981044251920580612) (lf 3424597) (lf 846754799298019342) (lf 10182981044251920580612)) (node (lf 106114751766697) (lf 1080976068271767557) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510062301381) (lf 9298140897932261146678) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941731) (lf 1022439171270885398) (lf 1941731) (lf 1941731))) (node (node (lf 14832607373) (lf 3375485) (lf 6936669408524805292054) (lf 14832607373)) (node (lf 1515577) (lf 1135039056553410672) (lf 1515577) (lf 1515577)) (node (lf 6107603027) (lf 8855464081656258527296) (lf 6107603027) (lf 6107603027)) (node (lf 132506789224625) (lf 1022408385884373028) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 319495) (lf 3514795) (lf 936852083230507068) (lf 319495)) (node (lf 12282306727) (lf 100064618266676) (lf 990893079265738784) (lf 12282306727)) (node (lf 1581121) (lf 9297978762848117375020) (lf 1581121) (lf 1581121)) (node (lf 14832853205) (lf 1022418279878557708) (lf 14832853205) (lf 14832853205))) (node (node (lf 43432789811215) (lf 3391797) (lf 666609712812425228) (lf 43432789811215)) (node (lf 130304812916909) (lf 1026922978682372154) (lf 7231979464182001549372) (lf 130304812916909)) (node (lf 1646665) (lf 1035940071326974004) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 855765299705135124) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 819738705199775878) (lf 3440987) (lf 8117414147233648443406) (lf 819738705199775878)) (node (lf 12550824099) (lf 1035941173053407310) (lf 12550824099) (lf 12550824099)) (node (lf 52232104501263) (lf 7822338323837052616762) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389533805) (lf 1130507970409906202) (lf 8389533805) (lf 8389533805))) (node (node (lf 52231030448159) (lf 125353386082309) (lf 999881586956828694) (lf 52231030448159)) (node (lf 34638710399003) (lf 1134993975837884446) (lf 34638710399003) (lf 34638710399003)) (node (lf 102762974726248130400632900) (lf 8855464088253328293964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007251) (lf 1022425978070679588) (lf 2007251) (lf 2007251)))) (node (node (node (lf 598057) (lf 3244303) (lf 1130517868430622782) (lf 598057)) (node (lf 7046832169) (lf 125353251864628) (lf 999913472794427424) (lf 7046832169)) (node (lf 4362543153) (lf 9298023798844391161900) (lf 4362543153) (lf 4362543153)) (node (lf 778331) (lf 1022439170599796748) (lf 778331) (lf 778331))) (node (node (lf 2214731789) (lf 3391803) (lf 8117450174931155845132) (lf 2214731789)) (node (lf 16040468647) (lf 954868683044978752) (lf 1044939574134636606) (lf 16040468647)) (node (lf 15638077641) (lf 1135033558256894004) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243913) (lf 1044916484390543380) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12416393365) (lf 3408231) (lf 675621313871790100) (lf 12416393365)) (node (lf 31339772796967) (lf 1080980467727859796) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609439694991) (lf 8486484160886587736122) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484301) (lf 124805710135328) (lf 16980484301) (lf 16980484301))) (node (node (lf 122608365592727) (lf 864777998933950494) (lf 846759199223808022) (lf 122608365592727)) (node (lf 9224227824150620029098) (lf 7527136360068471586846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376071191) (lf 8486484175180238897236) (lf 6376071191) (lf 6376071191)) (node (lf 8389566517) (lf 855775195309785126) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16376463544) (lf 1130511270421233712) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 1134993975837704197) (lf 8560289131788860375062) (lf 11208532131)) (node (lf 12685107373) (lf 8486457123895660675102) (lf 12685107373) (lf 12685107373)) (node (lf 12765561280206010400794) (lf 137999715950628) (lf 12765561280206010400794) (lf 12765561280206010400794))) (node (node (lf 1812045835) (lf 3277089) (lf 1044942872669610052) (lf 1812045835)) (node (lf 1400995) (lf 927841587856785462) (lf 8560172045895129923620) (lf 1400995)) (node (lf 14161633475) (lf 9298194935630231552044) (lf 14161633475) (lf 14161633475)) (node (lf 1802448) (lf 882783598934523918) (lf 1802448) (lf 1802448))) (node (node (lf 12013707411) (lf 3539277) (lf 693632410088325134) (lf 12013707411)) (node (lf 11216124826914660876304) (lf 1135012668274344000) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535388872717) (lf 8486421108292781178934) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 1022424877619511318) (lf 909421) (lf 909421))) (node (node (lf 120409073901723) (lf 3482023) (lf 7231970434992514236436) (lf 120409073901723)) (node (lf 105015642841239) (lf 1080989262411497477) (lf 105015642841239) (lf 105015642841239)) (node (lf 16174948559) (lf 8855365002464456196160) (lf 16174948559) (lf 16174948559)) (node (lf 7584194665) (lf 6644498464) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1089541) (lf 778303) (lf 891813887933464632) (lf 1089541)) (node (lf 125905692598437) (lf 1026915281966759980) (lf 846766893925957664) (lf 125905692598437)) (node (lf 4228309023) (lf 954857684640104492) (lf 4228309023) (lf 4228309023)) (node (lf 68725718605909) (lf 1022401787203895308) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 9887797105876965343236) (lf 3375405) (lf 120952923586648) (lf 9887797105876965343236)) (node (lf 90673421238057828838834188) (lf 864793391962521658) (lf 8117450194722365145136) (lf 90673421238057828838834188)) (node (lf 8412670172896167501956) (lf 1035930175722176564) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 130307766132933) (lf 137998641659924) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14295408787) (lf 3408215) (lf 936826793187606542) (lf 14295408787)) (node (lf 132503030833297) (lf 1135019265344110668) (lf 132503030833297) (lf 132503030833297)) (node (lf 121509793800333) (lf 8855473083357955145782) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958115) (lf 124804904779802) (lf 1958115) (lf 1958115))) (node (node (lf 120958896783500) (lf 3473789) (lf 8117261029244364079126) (lf 120958896783500)) (node (lf 94298575369917379513745432) (lf 7084324430306089467934) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14295916691) (lf 9298239982621621616704) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367650955440) (lf 828752498033885220) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1368199) (lf 3227913) (lf 124807186939964) (lf 1368199)) (node (lf 127005875298467) (lf 105562042269748) (lf 999902477677985824) (lf 127005875298467)) (node (lf 35738356228129) (lf 8043618180232095678508) (lf 35738356228129) (lf 35738356228129)) (node (lf 14832804045) (lf 1130507969470382092) (lf 14832804045) (lf 14832804045))) (node (node (lf 9961593097067841052678) (lf 3522869) (lf 6936651388628737638412) (lf 9961593097067841052678)) (node (lf 130304812884109) (lf 1080966174076698682) (lf 8117450201319434911804) (lf 130304812884109)) (node (lf 7047028807) (lf 1080977167783411764) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777095) (lf 1022424877485293588) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1677910037) (lf 3195229) (lf 8117423154432903200782) (lf 1677910037)) (node (lf 29140480991253) (lf 1135020364117164037) (lf 29140480991253) (lf 29140480991253)) (node (lf 100949364644899552838074382) (lf 8855355991966666555450) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7315693645) (lf 1022425977399590938) (lf 7315693645) (lf 7315693645))) (node (node (lf 34636696870927) (lf 138547525812229) (lf 7010501420816051503126) (lf 34636696870927)) (node (lf 34638576050203) (lf 7822239229252087496734) (lf 34638576050203) (lf 34638576050203)) (node (lf 117112149942421) (lf 8043735292514105196622) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 137999715860516) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1253511) (lf 3178773) (lf 990896378270679102) (lf 1253511)) (node (lf 12416524455) (lf 131948911951877) (lf 1044956066809085984) (lf 12416524455)) (node (lf 106115691421873) (lf 8412634126500250615852) (lf 106115691421873) (lf 106115691421873)) (node (lf 6376087583) (lf 675618016075104270) (lf 6376087583) (lf 6376087583))) (node (node (lf 5436088337) (lf 3522875) (lf 8191246158425383026700) (lf 5436088337)) (node (lf 12819194023) (lf 981890280809250880) (lf 8191246189211708604484) (lf 12819194023)) (node (lf 6107537483) (lf 7822257256844736544822) (lf 6107537483) (lf 6107537483)) (node (lf 13282128667113555558440) (lf 124804636344342) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 50031738707987) (lf 3178857) (lf 882786895388737556) (lf 50031738707987)) (node (lf 34638307680295) (lf 1135023662652096519) (lf 34638307680295) (lf 34638307680295)) (node (lf 8781587041621250719886) (lf 8855464078357723643962) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 138000520839200) (lf 1957999) (lf 1957999))) (node (node (lf 999903581552459926) (lf 927828389891653637) (lf 7305766419586253045782) (lf 999903581552459926)) (node (lf 9224227823600260169882) (lf 8412580075608140677150) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1540282755513466950) (lf 9298185950421209350228) (lf 1540282755513466950) (lf 1540282755513466950)) (node (lf 2072821) (lf 1022425978204897318) (lf 2072821) (lf 2072821))))) (node (node (node (node (lf 1597573) (lf 2072701) (lf 96763667742768) (lf 1597573)) (node (lf 12013854883) (lf 819749699107340332) (lf 855768595756744730) (lf 12013854883)) (node (lf 16980091053) (lf 9298140884738121613342) (lf 16980091053) (lf 16980091053)) (node (lf 122610379350171) (lf 138001326563388) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 10403029131) (lf 3195173) (lf 108858295648326) (lf 10403029131)) (node (lf 12550758539) (lf 981884783251111990) (lf 8117360117232259432486) (lf 12550758539)) (node (lf 55531042086981) (lf 918834384642424884) (lf 55531042086981) (lf 55531042086981)) (node (lf 811043) (lf 1022431474152505358) (lf 811043) (lf 811043))) (node (node (lf 14161207443) (lf 3457359) (lf 7010456380421731205134) (lf 14161207443)) (node (lf 12953460909) (lf 954875280114745420) (lf 12953460909) (lf 12953460909)) (node (lf 100344237589254090412032012) (lf 8855364996966898057270) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909411) (lf 1130512368188047382) (lf 909411) (lf 909411))) (node (node (lf 12684845205) (lf 3424627) (lf 8117450179329202356244) (lf 12684845205)) (node (lf 135802505322647) (lf 1135032459483644004) (lf 135802505322647) (lf 135802505322647)) (node (lf 16174948557) (lf 8486457142587358347328) (lf 16174948557) (lf 16174948557)) (node (lf 7583965233) (lf 124809334456352) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 565253) (lf 925761) (lf 1044936275599843384) (lf 565253)) (node (lf 1026915284114751620) (lf 1035922481355735084) (lf 846773490995822624) (lf 1026915284114751620)) (node (lf 12953575607) (lf 1135001672419278892) (lf 12953575607) (lf 12953575607)) (node (lf 1567320846287716436) (lf 738667311346778124) (lf 1567320846287716436) (lf 1567320846287716436))) (node (node (lf 11610988683) (lf 3506477) (lf 127550328954968) (lf 11610988683)) (node (lf 97318390292621) (lf 918836587625283642) (lf 8560280138883256778800) (lf 97318390292621)) (node (lf 6912860231) (lf 927847081589604404) (lf 6912860231) (lf 6912860231)) (node (lf 130307497435301) (lf 1022408384810631188) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 2080579607) (lf 3178841) (lf 6936714440123032567822) (lf 2080579607)) (node (lf 1466419) (lf 981897974504865797) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 7600923351756606799930) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859787) (lf 792718203456716826) (lf 1859787) (lf 1859787))) (node (node (lf 18144022454287) (lf 3408255) (lf 828744798566613014) (lf 18144022454287)) (node (lf 12953526455) (lf 8486276979910565527582) (lf 12953526455) (lf 12953526455)) (node (lf 1744981) (lf 9298086866831360507980) (lf 1744981) (lf 1744981)) (node (lf 958515) (lf 1130506871569350692) (lf 958515) (lf 958515)))) (node (node (node (lf 204805) (lf 3178765) (lf 999902478013808700) (lf 204805)) (node (lf 2751782949) (lf 112159112134708) (lf 999903577189629984) (lf 2751782949)) (node (lf 4362592289) (lf 9297996777246626889772) (lf 4362592289) (lf 4362592289)) (node (lf 1810637) (lf 891789698677653516) (lf 1810637) (lf 1810637))) (node (node (lf 10671480971) (lf 3522871) (lf 6936714439023520940044) (lf 10671480971)) (node (lf 8707709976289488486540) (lf 1135009369000722439) (lf 8560172060188781084734) (lf 8707709976289488486540)) (node (lf 5973352521) (lf 1035944469373550644) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394310) (lf 1022431474555158548) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214797333) (lf 3514795) (lf 8117459183229922230286) (lf 2214797333)) (node (lf 33538661720085) (lf 981901275925528660) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609573945543) (lf 8855364999165921312826) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315497005) (lf 990876587061379098) (lf 7315497005) (lf 7315497005))) (node (node (lf 87421577519247) (lf 86870344499230) (lf 7010555464011580047382) (lf 87421577519247)) (node (lf 11584834534455803985946) (lf 9297978755151535980574) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 990909030104334484) (lf 8855419053356566134862) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056371) (lf 1044925280483565604) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1253509) (lf 3293461) (lf 891820485003231300) (lf 1253509)) (node (lf 15637749925) (lf 138546787024901) (lf 7305703376888051138596) (lf 15637749925)) (node (lf 869299194305118384) (lf 8855364991469339918380) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6375989279) (lf 78071969611790) (lf 6375989279) (lf 6375989279))) (node (node (lf 14026940559) (lf 3457347) (lf 5682272792713718054926) (lf 14026940559)) (node (lf 855780697633505422) (lf 1026926274868150279) (lf 1044942872669519940) (lf 855780697633505422)) (node (lf 14698520779) (lf 8855274924974350483510) (lf 14698520779) (lf 14698520779)) (node (lf 15638257893) (lf 747680008159674390) (lf 15638257893) (lf 15638257893))) (node (node (lf 10404369013426501148682) (lf 3309929) (lf 999880487445200916) (lf 10404369013426501148682)) (node (lf 11437260579666835947542) (lf 1026940570868416602) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1712209) (lf 9298239979323086733370) (lf 1712209) (lf 1712209)) (node (lf 909415) (lf 124807186710560) (lf 909415) (lf 909415))) (node (node (lf 35736342749201) (lf 954849991347306526) (lf 8191210135125922136086) (lf 35736342749201)) (node (lf 68723839311931) (lf 7600977379558972555294) (lf 68723839311931) (lf 68723839311931)) (node (lf 5973385241) (lf 9298185953719744233562) (lf 5973385241) (lf 5973385241)) (node (lf 16980549845) (lf 124805710544934) (lf 16980549845) (lf 16980549845)))))) (node (node (node (node (node (lf 286725) (lf 16577798329) (lf 1022418282294476848) (lf 286725)) (node (lf 10625612834976808763408) (lf 1026907583170199557) (lf 891795195497594902) (lf 10625612834976808763408)) (node (lf 68723839311925) (lf 9298077834343338311710) (lf 68723839311925) (lf 68723839311925)) (node (lf 51133398278171) (lf 9298240002412830916708) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 1646737) (lf 3277079) (lf 124807723810884) (lf 1646737)) (node (lf 3959791659) (lf 864791188308672517) (lf 7231979450987862016036) (lf 3959791659)) (node (lf 4765294659) (lf 9298113870836938735660) (lf 4765294659) (lf 4765294659)) (node (lf 122610177917086) (lf 792711606386950158) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1204243) (lf 3162439) (lf 7010438366023221690382) (lf 1204243)) (node (lf 1071961176328683662) (lf 1035933476472012864) (lf 990900775847395398) (lf 1071961176328683662)) (node (lf 14698504387) (lf 8412580088802280210486) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388489) (lf 828744801452490774) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 12550627475) (lf 3457387) (lf 7305649324896429572116) (lf 12550627475)) (node (lf 101717107957911) (lf 1080983766262743130) (lf 101717107957911) (lf 101717107957911)) (node (lf 12396716465226540220432) (lf 8486421113790339317824) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1974511) (lf 124807723647008) (lf 1974511) (lf 1974511)))) (node (node (node (lf 1204363) (lf 14020088509751603462204) (lf 1130524464560963632) (lf 1204363)) (node (lf 55528357437477) (lf 864785695515344940) (lf 1044919782924877850) (lf 55528357437477)) (node (lf 4362592315) (lf 9298194927933650157598) (lf 4362592315) (lf 4362592315)) (node (lf 9224371956933029675210) (lf 639588119544446988) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 11476885643) (lf 3162407) (lf 1022439174492110918) (lf 11476885643)) (node (lf 26941055082509) (lf 1080963973643681799) (lf 8117396151526836600880) (lf 26941055082509)) (node (lf 125907840344261) (lf 1135007169977434164) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 990869989991612430) (lf 1876069) (lf 1876069))) (node (node (lf 46732801122323) (lf 3293521) (lf 738668406630514702) (lf 46732801122323)) (node (lf 12953460881) (lf 1026932874152804428) (lf 12953460881) (lf 12953460881)) (node (lf 114912724082885) (lf 9298113876334496874550) (lf 114912724082885) (lf 114912724082885)) (node (lf 614443) (lf 137998776336406) (lf 614443) (lf 614443))) (node (node (lf 12684796045) (lf 3449251) (lf 693636808134836246) (lf 12684796045)) (node (lf 9076626847213796245654) (lf 1135033558995271782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8855378520966094717072) (lf 8855419045659984740416) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 127550328954912) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1105927) (lf 3293443) (lf 1130511271226540092) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 1135001673023848492) (lf 846777889042399264) (lf 88859811120682653817520134)) (node (lf 12819325087) (lf 8412535047308448284716) (lf 12819325087) (lf 12819325087)) (node (lf 1810651) (lf 1022413881831981068) (lf 1810651) (lf 1810651))) (node (node (lf 13758734477) (lf 3309873) (lf 6051171644292049518604) (lf 13758734477)) (node (lf 97318390243469) (lf 981886982408585274) (lf 8117459206319666413624) (lf 97318390243469)) (node (lf 1035937878814244998) (lf 1080969471201902644) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9003056068993060733092) (lf 846758100450377748) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 100615985488019) (lf 3342681) (lf 7674638246268285353998) (lf 100615985488019)) (node (lf 12550856883) (lf 1026933973798649934) (lf 12550856883) (lf 12550856883)) (node (lf 44535523106831) (lf 8855301948771138011194) (lf 44535523106831) (lf 44535523106831)) (node (lf 9224444023323630321834) (lf 1022420479841370138) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 52229017165847) (lf 105562176487429) (lf 936831191234117654) (lf 52229017165847)) (node (lf 864792845495894168) (lf 918821190502875166) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 51133264076821) (lf 8855419052257054507084) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023669) (lf 1022424878559035428) (lf 2023669) (lf 2023669)))) (node (node (node (lf 598033) (lf 3326221) (lf 1022424880303865918) (lf 598033)) (node (lf 3825541157) (lf 119855693643828) (lf 108857557303328) (lf 3825541157)) (node (lf 4362575921) (lf 8412580083304722071596) (lf 4362575921) (lf 4362575921)) (node (lf 16980353229) (lf 76972458442764) (lf 16980353229) (lf 16980353229))) (node (node (lf 2214731791) (lf 3309881) (lf 7231970430594467725324) (lf 2214731791)) (node (lf 11879669903) (lf 927847081589604357) (lf 8191291221909447508030) (lf 11879669903)) (node (lf 15638012103) (lf 1035953265466703924) (lf 15638012103) (lf 15638012103)) (node (lf 62129454243941) (lf 990873288526495764) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5973155865) (lf 3506533) (lf 8560280120191559106574) (lf 5973155865)) (node (lf 93091568025196665124454420) (lf 1035944469373550597) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 131405666967695) (lf 8855392020763685584954) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 124805575901216) (lf 16980484325) (lf 16980484325))) (node (node (lf 122608365592731) (lf 837756401169678366) (lf 7231970436092025864214) (lf 122608365592731)) (node (lf 103916399648939) (lf 8486340030305348829214) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973368903) (lf 9298194954321929224270) (lf 5973368903) (lf 5973368903)) (node (lf 2007157) (lf 846767996055027750) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 286731) (lf 16510779576) (lf 1130507971886301232) (lf 286731)) (node (lf 2885984291) (lf 1080950779503951877) (lf 999881586957287446) (lf 2885984291)) (node (lf 106115557187757) (lf 8855364983772758523934) (lf 106115557187757) (lf 106115557187757)) (node (lf 12765570287955625001034) (lf 137998642208788) (lf 12765570287955625001034) (lf 12765570287955625001034))) (node (node (lf 7379454317793767374980) (lf 3178785) (lf 1130524465903140932) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 918834388467810358) (lf 7305793448880598712356) (lf 11611234467)) (node (lf 14161584323) (lf 8855464070661142249516) (lf 14161584323) (lf 14161584323)) (node (lf 1818844) (lf 846754801915494414) (lf 1818844) (lf 1818844))) (node (node (lf 1812127763) (lf 3440973) (lf 675618015336906766) (lf 1812127763)) (node (lf 62125695672337) (lf 1135012667535654917) (lf 62125695672337) (lf 62125695672337)) (node (lf 42336231399437) (lf 7600977392753112088630) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145161) (lf 1130506870629826582) (lf 16175145161) (lf 16175145161))) (node (node (lf 14698373275) (lf 3408241) (lf 7231952420594004721684) (lf 14698373275)) (node (lf 101717107859607) (lf 1135026961925505114) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178595533) (lf 8043708263219759530048) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 138001997414432) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1597587) (lf 1139548161054572732) (lf 846777891659677752) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 954857687928700972) (lf 990876586591584282) (lf 88255274378863047984037892)) (node (lf 34638576148511) (lf 864785690750517292) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956382669815962) (lf 675616916563476492) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 42334217674763) (lf 3309863) (lf 124808529117264) (lf 42334217674763)) (node (lf 90673421238059478307651620) (lf 1135007169977434119) (lf 8191201142220318539824) (lf 90673421238059478307651620)) (node (lf 8412634141899923931268) (lf 954865381221548084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598382910851810972958756) (lf 1022401787740766228) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 83418980840614172431630340) (lf 3473749) (lf 855761998686978062) (lf 83418980840614172431630340)) (node (lf 132503030833321) (lf 1080976069681348684) (lf 132503030833321) (lf 132503030833321)) (node (lf 130306155323589) (lf 8486529194683838267446) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056429) (lf 1130525562327777302) (lf 2056429) (lf 2056429))) (node (node (lf 103364428988556) (lf 3391869) (lf 7010456384819777716246) (lf 103364428988556)) (node (lf 35737953558581) (lf 774706000816341022) (lf 35737953558581) (lf 35737953558581)) (node (lf 745555) (lf 9298185939426093072448) (lf 745555) (lf 745555)) (node (lf 1085498367919587536) (lf 792723701014855716) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 581639) (lf 3383707) (lf 1022431477239513148) (lf 581639)) (node (lf 15503532199) (lf 102263507337268) (lf 999900278654697504) (lf 15503532199)) (node (lf 35738356260897) (lf 7084387488397454164012) (lf 35738356260897) (lf 35738356260897)) (node (lf 139103053766861) (lf 846753702403866636) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 9961376916589078724614) (lf 3424565) (lf 6051198665889813790732) (lf 9961376916589078724614)) (node (lf 103915460010125) (lf 1035930177802911802) (lf 8191210156016643063868) (lf 103915460010125)) (node (lf 4899528773) (lf 1080976068271767604) (lf 4899528773) (lf 4899528773)) (node (lf 13208364209916567371846) (lf 1022421578950361108) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 819742003801809030) (lf 3473755) (lf 8191201123528620867598) (lf 819742003801809030)) (node (lf 12550824083) (lf 1080977167783411717) (lf 12550824083) (lf 12550824083)) (node (lf 100949364644900102929465414) (lf 8043699252721969889338) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194637) (lf 882790196004290586) (lf 7584194637) (lf 7584194637))) (node (node (lf 17044242358287) (lf 125353251864583) (lf 1044917583901622294) (lf 17044242358287)) (node (lf 33539064487979) (lf 7084369466302363254814) (lf 33539064487979) (lf 33539064487979)) (node (lf 102762974708232082422267924) (lf 9298185946023162839116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007219) (lf 1022431475628900388) (lf 2007219) (lf 2007219)))) (node (node (node (lf 79791760605869320014184452) (lf 3260687) (lf 104460249137214) (lf 79791760605869320014184452)) (node (lf 7046897705) (lf 125353386082356) (lf 120952453791776) (lf 7046897705)) (node (lf 4362543137) (lf 7600977387255553949740) (lf 4362543137) (lf 4362543137)) (node (lf 6376087583) (lf 1044912086344032268) (lf 6376087583) (lf 6376087583))) (node (node (lf 3288473613) (lf 3440955) (lf 8191237151226128269324) (lf 3288473613)) (node (lf 12819243151) (lf 954868679756480519) (lf 8191345265104976052286) (lf 12819243151)) (node (lf 1044949476249747652) (lf 1135039055815114804) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129454243881) (lf 693636812631130134) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 101165338640532) (lf 3424615) (lf 8117243013746342936596) (lf 101165338640532)) (node (lf 34638441930791) (lf 1080980467862077524) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609439662223) (lf 8855419042361449857082) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484269) (lf 137999849668640) (lf 16980484269) (lf 16980484269))) (node (node (lf 122608365592719) (lf 918821190502694917) (lf 8117414151631694954518) (lf 122608365592719)) (node (lf 9224227824150620029082) (lf 7600923336363444011038) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973270551) (lf 8855419056655101018196) (lf 5973270551) (lf 5973270551)) (node (lf 7852564565) (lf 882796793074057254) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 1138821) (lf 2072827) (lf 891809489886953520) (lf 1138821)) (node (lf 11476967587) (lf 1134993976442454046) (lf 792718200034033690) (lf 11476967587)) (node (lf 16980091067) (lf 8855392005370522796062) (lf 16980091067) (lf 16980091067)) (node (lf 12765570287405265141786) (lf 137999850168358) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 2885787659) (lf 3293473) (lf 1044959921273897028) (lf 2885787659)) (node (lf 1532075) (lf 954863182198259717) (lf 8117459195324550135844) (lf 1532075)) (node (lf 8338874188302428700867) (lf 9298239971626505338924) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 827491) (lf 1022424877082640398) (lf 827491) (lf 827491))) (node (node (lf 14161191059) (lf 3359055) (lf 6493947546356924235790) (lf 14161191059)) (node (lf 11216124835161333661712) (lf 927853682350473292) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 51132727140365) (lf 8855355989767643299894) (lf 51132727140365) (lf 51132727140365)) (node (lf 893027) (lf 1130511268676403222) (lf 893027) (lf 893027))) (node (node (lf 120409073868939) (lf 3506545) (lf 846758099712180244) (lf 120409073868939)) (node (lf 100617327796375) (lf 1080989263820882020) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027448465) (lf 9298086860234290741312) (lf 14027448465) (lf 14027448465)) (node (lf 7584194641) (lf 15234433056) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 106501) (lf 210014103650366) (lf 101161714253880) (lf 106501)) (node (lf 774711505958748292) (lf 1026915282100977708) (lf 882795691481792544) (lf 774711505958748292)) (node (lf 106115691405495) (lf 981879282806980652) (lf 106115691405495) (lf 106115691405495)) (node (lf 68725718605901) (lf 76972457984012) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 81000834017446539126980612) (lf 3391789) (lf 124809334456408) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 864793392096739386) (lf 8117459201921619902512) (lf 90673421238059478307602444)) (node (lf 1630279) (lf 1080966172666970164) (lf 1630279) (lf 1630279)) (node (lf 130307766132901) (lf 738671709393289236) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14295441557) (lf 3424599) (lf 78071231414286) (lf 14295441557)) (node (lf 132504104607913) (lf 954876376337989637) (lf 132504104607913) (lf 132504104607913)) (node (lf 8707854109071898132676) (lf 9298194941127789690934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056431) (lf 137999044313114) (lf 2056431) (lf 2056431))) (node (node (lf 120958896734348) (lf 3506557) (lf 8191048005539336503318) (lf 120958896734348)) (node (lf 11511056563710617518104) (lf 7527046288075924013086) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14698569923) (lf 7822347340931912024140) (lf 14698569923) (lf 14698569923)) (node (lf 1085497268139327664) (lf 1022418281489170468) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1630343) (lf 3260681) (lf 138001326473276) (lf 1630343)) (node (lf 15503646887) (lf 105557411659783) (lf 891817184522125344) (lf 15503646887)) (node (lf 4362592313) (lf 8412553061706957799468) (lf 4362592313) (lf 4362592313)) (node (lf 16980353237) (lf 882782499422896140) (lf 16980353237) (lf 16980353237))) (node (node (lf 9731956875) (lf 3408183) (lf 6493947545257412608012) (lf 9731956875)) (node (lf 6936768500368374268044) (lf 1080966174210916410) (lf 8191246184813662093372) (lf 6936768500368374268044)) (node (lf 5436416069) (lf 1135020364117164084) (lf 5436416069) (lf 5436416069)) (node (lf 135805324288167) (lf 1130511268542185492) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214797335) (lf 3244381) (lf 8191210130727875624974) (lf 2214797335)) (node (lf 64325524332597) (lf 1135020364721520718) (lf 64325524332597) (lf 64325524332597)) (node (lf 114912858300615) (lf 9298077849736501100602) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315693613) (lf 1022431474957811738) (lf 7315693613) (lf 7315693613))) (node (node (lf 52228882915343) (lf 138547391594503) (lf 7305649325995941199894) (lf 52228882915343)) (node (lf 32439015923739) (lf 8043600158137004769310) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510330671253) (lf 8486457150283939741774) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023603) (lf 990882084619517988) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1384583) (lf 3195157) (lf 1130524465500487742) (lf 1384583)) (node (lf 15637749927) (lf 131950321729588) (lf 1044957166320730144) (lf 15637749927)) (node (lf 106115691389105) (lf 8486421102795223040044) (lf 106115691389105) (lf 106115691389105)) (node (lf 778319) (lf 1022399588314824718) (lf 778319) (lf 778319))) (node (node (lf 5436219409) (lf 3195197) (lf 666610812324053006) (lf 5436219409)) (node (lf 12819193999) (lf 981890280943468608) (lf 8560181070686570725444) (lf 12819193999)) (node (lf 6107553867) (lf 8043618185729653817398) (lf 6107553867) (lf 6107553867)) (node (lf 13282160193960348811304) (lf 137998775877654) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 50031738707979) (lf 3211625) (lf 936830091722489876) (lf 50031738707979)) (node (lf 30239992635415) (lf 1135023663390621780) (lf 30239992635415) (lf 30239992635415)) (node (lf 8781650092566125297806) (lf 9298185936127558189114) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211047) (lf 101161713991712) (lf 7584211047) (lf 7584211047))) (node (node (lf 999903581552459918) (lf 927828393583034398) (lf 7674701301061115166742) (lf 999903581552459918)) (node (lf 1548349) (lf 8486367051903113101342) (lf 1548349) (lf 1548349)) (node (lf 1540282755513466902) (lf 9298194957620464107604) (lf 1540282755513466902) (lf 1540282755513466902)) (node (lf 2007269) (lf 1022431475763118118) (lf 2007269) (lf 2007269))))) (node (node (node (node (lf 1138823) (lf 8389566557) (lf 124806381633584) (lf 1138823)) (node (lf 12013887651) (lf 837764097616855084) (lf 882790193923620890) (lf 12013887651)) (node (lf 1135012671898730668) (lf 8486529181489698734110) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 122610245066955) (lf 138001460781118) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 11476770955) (lf 3227941) (lf 124807858028614) (lf 11476770955)) (node (lf 1417261) (lf 1026920777309929477) (lf 8191210143922015158310) (lf 1417261)) (node (lf 97926090784102505085681668) (lf 927841584031383604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876195) (lf 1130517865209397262) (lf 1876195) (lf 1876195))) (node (node (lf 12013756563) (lf 3490127) (lf 7231817309306648477710) (lf 12013756563)) (node (lf 11879686289) (lf 954875280248963148) (lf 11879686289) (lf 11879686289)) (node (lf 100344827885064449117683724) (lf 9298086854736732602422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909387) (lf 1022431474689376278) (lf 909387) (lf 909387))) (node (node (lf 14832328853) (lf 3473779) (lf 8560172037099036901396) (lf 14832328853)) (node (lf 135801968320663) (lf 1080990361923141637) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027432081) (lf 8855392024062220468288) (lf 14027432081) (lf 14027432081)) (node (lf 111225344864161882050265136) (lf 138003473989664) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1155205) (lf 3162371) (lf 855787289937690684) (lf 1155205)) (node (lf 1026915284316102788) (lf 1080958476085460997) (lf 855780690384781344) (lf 1026915284316102788)) (node (lf 106115691372703) (lf 6863008545114027376684) (lf 106115691372703) (lf 106115691372703)) (node (lf 1567320846287716428) (lf 1022407284762116108) (lf 1567320846287716428) (lf 1567320846287716428))) (node (node (lf 13758472331) (lf 3522861) (lf 127558583386200) (lf 13758472331)) (node (lf 103915460059301) (lf 927843786745823290) (lf 8191201146618365050936) (lf 103915460059301)) (node (lf 98531217785703672605851654) (lf 954868679756480564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705543946405) (lf 792714904921833492) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 2080563219) (lf 3211609) (lf 7010501416418004992014) (lf 2080563219)) (node (lf 3691421747) (lf 981897977390645326) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 7822284280641524072506) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1859755) (lf 1022413882771505178) (lf 1859755) (lf 1859755))) (node (node (lf 34636831121435) (lf 3441023) (lf 846759197344530454) (lf 34636831121435)) (node (lf 12416639145) (lf 8855211861385427648542) (lf 12416639145) (lf 12416639145)) (node (lf 51133264076883) (lf 8412670172889455689804) (lf 51133264076883) (lf 51133264076883)) (node (lf 811091) (lf 855774095798157348) (lf 811091) (lf 811091)))) (node (node (node (lf 335877) (lf 3195149) (lf 1130525564877914172) (lf 335877)) (node (lf 3288670247) (lf 113258623778868) (lf 891820483057057824) (lf 3288670247)) (node (lf 35738222010417) (lf 7527136367765052981292) (lf 35738222010417) (lf 35738222010417)) (node (lf 2072797) (lf 1022425976460066828) (lf 2072797) (lf 2072797))) (node (node (lf 13892837519) (lf 3178809) (lf 7231862344203410636812) (lf 13892837519)) (node (lf 8707709974640019669132) (lf 1135009369739460666) (lf 891817185730150462) (lf 8707709974640019669132)) (node (lf 7047094345) (lf 1080980466318344244) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394278) (lf 1130517865612050452) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3825410069) (lf 3375461) (lf 8191246159524894654478) (lf 3825410069)) (node (lf 93089501971846011145191444) (lf 981901273039798279) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 131405666967751) (lf 9298086856935755857978) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177957) (lf 1022438072027676698) (lf 16175177957) (lf 16175177957))) (node (node (lf 105014032031895) (lf 86870478716958) (lf 8117360108436166410262) (lf 105014032031895)) (node (lf 11584825526706189451290) (lf 7084387480700872769566) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1098999269653364884) (lf 9298140911126400680014) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1859795) (lf 1044959919126413348) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1384581) (lf 3326229) (lf 1022425980218163268) (lf 1384581)) (node (lf 12416589993) (lf 138547391594548) (lf 8117360116132747804708) (lf 12416589993)) (node (lf 106115624304824) (lf 9298086849239174463532) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967070927) (lf 124804099473422) (lf 14967070927) (lf 14967070927))) (node (node (lf 11879456909) (lf 3178821) (lf 675618011578810382) (lf 11879456909)) (node (lf 1071961176731369638) (lf 1026926277217255488) (lf 8191345268403510935620) (lf 1071961176731369638)) (node (lf 13758980235) (lf 9297996782744185028662) (lf 13758980235) (lf 13758980235)) (node (lf 16175145191) (lf 1022408384944848918) (lf 16175145191) (lf 16175145191))) (node (node (lf 10671579283) (lf 3342697) (lf 6125057704176870785044) (lf 10671579283)) (node (lf 11437260579666835849238) (lf 1035947767908483077) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 44535523156041) (lf 7600977398250670227520) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449927759) (lf 138001326243872) (lf 7449927759) (lf 7449927759))) (node (node (lf 10625612834976808763408) (lf 954849991481524254) (lf 8560145016600784257046) (lf 10625612834976808763408)) (node (lf 33539064504365) (lf 7822338308443889827870) (lf 33539064504365) (lf 33539064504365)) (node (lf 1549287205720621080) (lf 8855473103149164445786) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 16443547861) (lf 1130525563401519142) (lf 16443547861) (lf 16443547861)))))) (node (node (node (node (node (lf 90119) (lf 16443580601) (lf 846773493613166640) (lf 90119)) (node (lf 1297071879269580816) (lf 1026907585385365534) (lf 8117459187627968741398) (lf 1297071879269580816)) (node (lf 68723839311917) (lf 7822347315643144585246) (lf 68723839311917) (lf 68723839311917)) (node (lf 51133398212635) (lf 9298240003512342544486) (lf 51133398212635) (lf 51133398212635))) (node (node (lf 1384601) (lf 3162395) (lf 138001863344196) (lf 1384601)) (node (lf 3020251147) (lf 864791192939266102) (lf 855774095059959844) (lf 3020251147)) (node (lf 97322144410151951708749891) (lf 8412697176895033917484) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14967087313) (lf 1022413881966198798) (lf 14967087313) (lf 14967087313))) (node (node (lf 1543675923) (lf 3227975) (lf 7231799294908138962958) (lf 1543675923)) (node (lf 1450033) (lf 1080969471201902597) (lf 999907975236354118) (lf 1450033)) (node (lf 14698504331) (lf 8486367065097252634678) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388457) (lf 1022418280549646358) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14698111123) (lf 3506539) (lf 8191093040436098662420) (lf 14698111123)) (node (lf 105015777091751) (lf 1080983766396960858) (lf 105015777091751) (lf 105015777091751)) (node (lf 12396716465226540187664) (lf 8855355995265201438784) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16040911055) (lf 138001863180320) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1335435) (lf 139104664527037) (lf 999895880944042032) (lf 1335435)) (node (lf 55528894308389) (lf 918828890909671468) (lf 8117360110635189665818) (lf 55528894308389)) (node (lf 35738356211743) (lf 9298239963929923944478) (lf 35738356211743) (lf 35738356211743)) (node (lf 9224371956933029675162) (lf 1022395190134030348) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 13624369291) (lf 3211559) (lf 1130525565549002822) (lf 13624369291)) (node (lf 33538393350157) (lf 1080963975187660854) (lf 8191183127821809025072) (lf 33538393350157)) (node (lf 125908377215173) (lf 864793387331960884) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 675621314609987604) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 46732801155093) (lf 3342673) (lf 792711602964267022) (lf 46732801155093)) (node (lf 16174817457) (lf 1035940071326973957) (lf 16174817457) (lf 16174817457)) (node (lf 114912724082829) (lf 8412697182392592056374) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355938164704931299370) (lf 990874388038123542) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14832279693) (lf 3187075) (lf 6493947550754970746902) (lf 14832279693)) (node (lf 9076653869361651826838) (lf 1135039055815114757) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728595) (lf 9298140903429819285568) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 127558583386144) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 122887) (lf 3326211) (lf 891816086956720188) (lf 122887)) (node (lf 10847144912192706764806) (lf 1135001673158066220) (lf 855785088431357984) (lf 10847144912192706764806)) (node (lf 12819292319) (lf 8486322023603420708908) (lf 12819292319) (lf 12819292319)) (node (lf 121510733455565) (lf 1130500272888872972) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 7527046280383705464964) (lf 3227955) (lf 6493893502061884063756) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 1026922976333217797) (lf 8191246182614638837816) (lf 130304007577765)) (node (lf 1035941177416278150) (lf 1135012667535654964) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9003074083391570215076) (lf 1022420479438716948) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6715326495144419672198) (lf 3359067) (lf 8117360104038119899150) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 1035941170838618117) (lf 12282388643) (lf 12282388643)) (node (lf 52232238784527) (lf 9298023806540972556346) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941613) (lf 855768598240018458) (lf 1941613) (lf 1941613))) (node (node (lf 34636831121423) (lf 112159246352389) (lf 82469277925398) (lf 34636831121423)) (node (lf 1531963) (lf 927828389891833886) (lf 1531963) (lf 1531963)) (node (lf 48933972254741) (lf 9298140910026889052236) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 1130511269615927332) (lf 2056437) (lf 2056437)))) (node (node (node (lf 335897) (lf 3162383) (lf 891817186468347966) (lf 335897)) (node (lf 7046766629) (lf 119855827861556) (lf 990900775847247904) (lf 7046766629)) (node (lf 4362575905) (lf 8486367059599694495788) (lf 4362575905) (lf 4362575905)) (node (lf 1826911) (lf 124803965714444) (lf 1826911) (lf 1826911))) (node (node (lf 3288473615) (lf 3326265) (lf 8191210129628363997196) (lf 3288473615)) (node (lf 12819243175) (lf 927847085414924352) (lf 990896377800884286) (lf 12819243175)) (node (lf 14027399365) (lf 1080989262411497524) (lf 14027399365) (lf 14027399365)) (node (lf 57731273498697) (lf 1022438071625023508) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10268893333) (lf 3539301) (lf 675621310113693716) (lf 10268893333)) (node (lf 93091568025198314593222676) (lf 1035944471454072916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 122609439695047) (lf 9298113878533520130106) (lf 122609439695047) (lf 122609439695047)) (node (lf 15906676941) (lf 137999715434528) (lf 15906676941) (lf 15906676941))) (node (node (lf 105014031999119) (lf 864777994168942597) (lf 7305757412386998288406) (lf 105014031999119)) (node (lf 103916399648923) (lf 8855274911780210950174) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973368855) (lf 9298239990318203011150) (lf 5973368855) (lf 5973368855)) (node (lf 8389566565) (lf 1022420480646676518) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 286739) (lf 135256306679992) (lf 882802290632196144) (lf 286739)) (node (lf 3422855203) (lf 1080950780913909790) (lf 8191345243114743496726) (lf 3422855203)) (node (lf 12953559227) (lf 9298086841542593069086) (lf 12953559227) (lf 12953559227)) (node (lf 12765570287955625000986) (lf 137998776426518) (lf 12765570287955625000986) (lf 12765570287955625000986))) (node (node (lf 1138699) (lf 3211553) (lf 999906876060319812) (lf 1138699)) (node (lf 12550774955) (lf 927841584031383557) (lf 882795692824231972) (lf 12550774955)) (node (lf 13624729795) (lf 9298185928430976794668) (lf 13624729795) (lf 13624729795)) (node (lf 14899970256) (lf 1022420479036063758) (lf 14899970256) (lf 14899970256))) (node (node (lf 10134659219) (lf 3457357) (lf 8117243010447808053262) (lf 10134659219)) (node (lf 11215908654132547092496) (lf 1135012668140126272) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 51132458688525) (lf 7822338321638029361206) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175145129) (lf 855766399216762902) (lf 16175145129) (lf 16175145129))) (node (node (lf 102815008776339) (lf 3441009) (lf 828743701202665492) (lf 102815008776339)) (node (lf 135802102669479) (lf 1035953265466703877) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027448521) (lf 8412643144694621651008) (lf 14027448521) (lf 14027448521)) (node (lf 62129856913489) (lf 124808529051680) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 1597603) (lf 1139548160517701820) (lf 882806688678707256) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 981879285692973100) (lf 8560280126788628873242) (lf 88255274414891845003001860)) (node (lf 4228341815) (lf 918828887084269612) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 1022399588180606988) (lf 1810525) (lf 1810525))) (node (node (lf 42334217707533) (lf 3326247) (lf 138002668650576) (lf 42334217707533)) (node (lf 90673421184014633310388236) (lf 1135007170716205110) (lf 7305766433879904206896) (lf 90673421184014633310388236)) (node (lf 8412670170696942895236) (lf 981886979388424244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 107598678058756990325784612) (lf 81370504495124) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10182981059645284720644) (lf 3490133) (lf 882783596853854222) (lf 10182981059645284720644)) (node (lf 106114751766673) (lf 1135019264605519877) (lf 106114751766673) (lf 106114751766673)) (node (lf 114912724033677) (lf 8855464076158700388406) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 1044917583902171158) (lf 1941707) (lf 1941707))) (node (node (lf 120956615032972) (lf 3416479) (lf 7231817313704694988822) (lf 120956615032972)) (node (lf 31339772813353) (lf 6715389548831227346974) (lf 31339772813353) (lf 31339772813353)) (node (lf 14698586323) (lf 8855473088855513284672) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919587504) (lf 1022413883442593828) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1171591) (lf 3178761) (lf 1130517868296405052) (lf 1171591)) (node (lf 12282290339) (lf 102263641554996) (lf 855787287454646304) (lf 12282290339)) (node (lf 4362592317) (lf 7527109346167288709164) (lf 4362592317) (lf 4362592317)) (node (lf 14832853197) (lf 1022420478901846028) (lf 14832853197) (lf 14832853197))) (node (node (lf 81605370651179753903570950) (lf 3473717) (lf 7674512144379207122956) (lf 81605370651179753903570950)) (node (lf 130304812884133) (lf 1035930177937129530) (lf 8560145037491505184828) (lf 130304812884133)) (node (lf 5436416071) (lf 1135019264605519924) (lf 5436416071) (lf 5436416071)) (node (lf 13208364209916567371814) (lf 1130507970007253012) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 819742003734659206) (lf 3490139) (lf 7305766415188206534670) (lf 819742003734659206)) (node (lf 837769598262853778) (lf 1080977169192976462) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 100949364644900102929465358) (lf 8412634134196832010298) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194605) (lf 1022424877887946778) (lf 7584194605) (lf 7584194605))) (node (node (lf 34636696870935) (lf 126452897726469) (lf 6125057705276382412822) (lf 34636696870935)) (node (lf 33539064422427) (lf 7527091324072197799966) (lf 33539064422427) (lf 33539064422427)) (node (lf 102762974726246480931749908) (lf 9298194953222417596492) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056439) (lf 90166597976100) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1106053) (lf 3293455) (lf 124807321157694) (lf 1106053)) (node (lf 11342766245) (lf 126450682724357) (lf 122052099637280) (lf 11342766245)) (node (lf 4362477601) (lf 7822338316140471222316) (lf 4362477601) (lf 4362477601)) (node (lf 6376087631) (lf 1044959917515800588) (lf 6376087631) (lf 6376087631))) (node (node (lf 5435957261) (lf 3473723) (lf 8560172032700990390284) (lf 5435957261)) (node (lf 16040583345) (lf 954868683179196480) (lf 8560289153779092930622) (lf 16040583345)) (node (lf 1663051) (lf 7084387493895012302902) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 1022401787874983958) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1269787) (lf 3457383) (lf 8191029990041315360788) (lf 1269787)) (node (lf 34638441930775) (lf 1135023662652096517) (lf 34638441930775) (lf 34638441930775)) (node (lf 8781650092566125297862) (lf 9298140900131284402234) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906480301) (lf 96763667415072) (lf 15906480301) (lf 15906480301))) (node (node (lf 855771350710796430) (lf 918821194328277022) (lf 8191201127926667378710) (lf 855771350710796430)) (node (lf 9224227824150619963546) (lf 7822284265248361283614) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376022087) (lf 9298140914424935563348) (lf 6376022087) (lf 6376022087)) (node (lf 7852564533) (lf 1022424878693253158) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1204357) (lf 2056411) (lf 1022425978875985968) (lf 1204357)) (node (lf 12013838499) (lf 1134993976576671774) (lf 828746997589868570) (lf 12013838499)) (node (lf 12953559213) (lf 9298113863140357341214) (lf 12953559213) (lf 12953559213)) (node (lf 122610379350227) (lf 138000521257008) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 1812062219) (lf 3326241) (lf 1022431477910601798) (lf 1812062219)) (node (lf 1400971) (lf 954863185486839862) (lf 8117504231320823922724) (lf 1400971)) (node (lf 1613893) (lf 837769590141796404) (lf 1613893) (lf 1613893)) (node (lf 843875) (lf 891790798189281294) (lf 843875) (lf 843875))) (node (node (lf 10403111059) (lf 3408207) (lf 6789095451536813932558) (lf 10403111059)) (node (lf 11216124835161333628944) (lf 927853682484691020) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 59929625468941) (lf 9298077847537477845046) (lf 59929625468941) (lf 59929625468941)) (node (lf 893003) (lf 891795196235792406) (lf 893003) (lf 893003))) (node (node (lf 8043618172539877081226) (lf 3359091) (lf 8117414150532183326740) (lf 8043618172539877081226)) (node (lf 105015642742935) (lf 1135032458745249797) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178595473) (lf 8043735284817523802176) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584161873) (lf 16845045792) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 172037) (lf 1024113) (lf 124806918504504) (lf 172037)) (node (lf 8412490009117514285188) (lf 1035922479140667397) (lf 846767993437601824) (lf 8412490009117514285188)) (node (lf 12953575611) (lf 1026915279751774252) (lf 12953575611) (lf 12953575611)) (node (lf 68725718556749) (lf 124803965255692) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 9887797121270128132100) (lf 3440941) (lf 124809468690520) (lf 9887797121270128132100)) (node (lf 97318390292645) (lf 918836583665713157) (lf 8191246178216592326704) (lf 97318390292645)) (node (lf 5302198343) (lf 1135009369000722484) (lf 5302198343) (lf 5302198343)) (node (lf 134705812644005) (lf 1022407285298987028) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 954846693886673028) (lf 3473751) (lf 990869989521358862) (lf 954846693886673028)) (node (lf 132504104607889) (lf 954876379626373198) (lf 132504104607889) (lf 132504104607889)) (node (lf 8117504253868195217548) (lf 9298239977124063477814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958091) (lf 738675007928172570) (lf 1958091) (lf 1958091))) (node (node (lf 1302559) (lf 3359103) (lf 8559982887014198624278) (lf 1302559)) (node (lf 106115288719529) (lf 7822194193255813709854) (lf 106115288719529) (lf 106115288719529)) (node (lf 14698569875) (lf 8486430127586663841868) (lf 14698569875) (lf 14698569875)) (node (lf 958563) (lf 846766896543399972) (lf 958563) (lf 958563)))) (node (node (node (lf 139271) (lf 3293449) (lf 990895278759051324) (lf 139271)) (node (lf 8486322021408760414342) (lf 105562176487476) (lf 936853181466918944) (lf 8486322021408760414342)) (node (lf 35738356162593) (lf 8486340038001930223660) (lf 35738356162593) (lf 35738356162593)) (node (lf 1810645) (lf 1022424876948422668) (lf 1810645) (lf 1810645))) (node (node (lf 10671497359) (lf 3424567) (lf 738667307118886924) (lf 10671497359)) (node (lf 8707709976289488486564) (lf 1135009369000722437) (lf 990895278289256508) (lf 8707709976289488486564)) (node (lf 5973286981) (lf 981901273039798324) (lf 5973286981) (lf 5973286981)) (node (lf 128108608413863) (lf 891794096724164628) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3825410071) (lf 3342685) (lf 8191237152325639897102) (lf 3825410071)) (node (lf 31339638464533) (lf 1135020364855738446) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609573945547) (lf 8412643141396086767674) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389501005) (lf 84669039837210) (lf 8389501005) (lf 8389501005))) (node (node (lf 34636696838159) (lf 774706006252159006) (lf 6936723451720333836310) (lf 34636696838159)) (node (lf 11584834534455804051498) (lf 8412535039611866890270) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 134704470204565) (lf 8855392031758801862734) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056419) (lf 1022438072698765348) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1646727) (lf 3227925) (lf 1022439173955239998) (lf 1646727)) (node (lf 11879653541) (lf 131948911951879) (lf 7231871364596804927524) (lf 11879653541)) (node (lf 106115557171377) (lf 8855355984270085161004) (lf 106115557171377) (lf 106115557171377)) (node (lf 6375989279) (lf 693632414584619022) (lf 6375989279) (lf 6375989279))) (node (node (lf 9731956877) (lf 3350935) (lf 6051198666989325418510) (lf 9731956877)) (node (lf 12819161231) (lf 1026926274868150277) (lf 8560226106682844512324) (lf 12819161231)) (node (lf 13893214411) (lf 8412553067204515938358) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960214593576) (lf 738672808904917014) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10404368998033136959498) (lf 3228009) (lf 81369766297620) (lf 10404368998033136959498)) (node (lf 34638307581975) (lf 1026940568519524357) (lf 34638307581975) (lf 34638307581975)) (node (lf 8781650092566125265038) (lf 8855473085556978401338) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 925807) (lf 124806918242336) (lf 925807) (lf 925807))) (node (node (lf 999903581552427150) (lf 927828393717252126) (lf 855766398478565398) (lf 999903581552427150)) (node (lf 35738222026805) (lf 8855301933377975222302) (lf 35738222026805) (lf 35738222026805)) (node (lf 1540282755110715414) (lf 9298239993616737894484) (lf 1540282755110715414) (lf 1540282755110715414)) (node (lf 2007253) (lf 1130517866820010022) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 1204359) (lf 8389566525) (lf 138000521166896) (lf 1204359)) (node (lf 8338730055520019054755) (lf 864785690750451717) (lf 891797393312579610) (lf 8338730055520019054755)) (node (lf 1564735) (lf 8855464062964560855070) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 138001863434308) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 13624254603) (lf 3260709) (lf 138001997561926) (lf 13624254603)) (node (lf 33538124898341) (lf 1026920779524898870) (lf 8117459196424061763622) (lf 33538124898341)) (node (lf 97926681115941660810297348) (lf 981884780365135924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892579) (lf 78071970070542) (lf 1892579) (lf 1892579))) (node (node (lf 14161240211) (lf 3178833) (lf 7305604285601620901902) (lf 14161240211)) (node (lf 16174686381) (lf 981896874993221637) (lf 16174686381) (lf 16174686381)) (node (lf 100344827939109294114947084) (lf 8043735279319965663286) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909355) (lf 1130517865746268182) (lf 909355) (lf 909355))) (node (node (lf 12684845197) (lf 3506547) (lf 990873288056700948) (lf 12684845197)) (node (lf 7010591510958326464662) (lf 1080990363466727526) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 132505178579089) (lf 9298113881832055013440) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192074449) (lf 122052435230752) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1220741) (lf 3195139) (lf 1130507972691607612) (lf 1220741)) (node (lf 1368103) (lf 1080958477495304236) (lf 936845484885409824) (lf 1368103)) (node (lf 12953575583) (lf 7084369473998944649260) (lf 12953575583) (lf 12953575583)) (node (lf 14832853205) (lf 747674510601535500) (lf 14832853205) (lf 14832853205))) (node (node (lf 112711552835723) (lf 3211569) (lf 999920070199853148) (lf 112711552835723)) (node (lf 95119232770189) (lf 927843786880041018) (lf 8191210153817619808312) (lf 95119232770189)) (node (lf 127007486173379) (lf 981890277923356724) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074085041039229124) (lf 1022413882368851988) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 3691241495) (lf 3227993) (lf 7231862345302922264590) (lf 3691241495)) (node (lf 3959857203) (lf 981897977524863054) (lf 3959857203) (lf 3959857203)) (node (lf 8707854109071898083468) (lf 8043645209526441345082) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056395) (lf 1130500273828397082) (lf 2056395) (lf 2056395))) (node (node (lf 52229017165851) (lf 3473791) (lf 855766396733489174) (lf 52229017165851)) (node (lf 12416639129) (lf 9297933719155262193694) (lf 12416639129) (lf 12416639129)) (node (lf 46734814781461) (lf 8486457149184428113996) (lf 46734814781461) (lf 46734814781461)) (node (lf 811059) (lf 1022421580024102948) (lf 811059) (lf 811059)))) (node (node (node (lf 598021) (lf 3244301) (lf 1044938474623098940) (lf 598021)) (node (lf 3825541159) (lf 113258757996596) (lf 107758045659168) (lf 3825541159)) (node (lf 35738222010401) (lf 7600923344060025405484) (lf 35738222010401) (lf 35738222010401)) (node (lf 139103053717709) (lf 1130512367516958732) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 7600770206283894702214) (lf 3211577) (lf 8117306059743079727116) (lf 7600770206283894702214)) (node (lf 8707709976289488437388) (lf 918839882200645637) (lf 8117459209618201296958) (lf 8707709976289488437388)) (node (lf 7047159881) (lf 1135023662652096564) (lf 7047159881) (lf 7047159881)) (node (lf 8781695141208057757862) (lf 81370504953876) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5972893717) (lf 3391845) (lf 990869989521817614) (lf 5972893717)) (node (lf 93091568025198314593337380) (lf 981901276059746388) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912858267791) (lf 8043735281518988918842) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980517101) (lf 999883786316136474) (lf 16980517101) (lf 16980517101))) (node (node (lf 122606218076311) (lf 819742002525945886) (lf 6936804516513626652694) (lf 122606218076311)) (node (lf 11584834533905444192282) (lf 7527109338470707314718) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1098995421161226388) (lf 8855464089352839921742) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1859763) (lf 792724800526483494) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1646725) (lf 3162391) (lf 1022431477776384068) (lf 1646725)) (node (lf 15637815465) (lf 138546787024903) (lf 8191147092427720228900) (lf 15637815465)) (node (lf 106115624304816) (lf 8043735273822407524396) (lf 106115624304816) (lf 106115624304816)) (node (lf 14967070879) (lf 137998239006734) (lf 14967070879) (lf 14967070879))) (node (node (lf 14026940557) (lf 3195205) (lf 6493929531958414721038) (lf 14026940557)) (node (lf 1071953479747289230) (lf 1035933474257108997) (lf 8560280149878373056580) (lf 1071953479747289230)) (node (lf 13893198019) (lf 7527136373262611120182) (lf 13893198019) (lf 13893198019)) (node (lf 15638257865) (lf 792716004433461270) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671579275) (lf 3359083) (lf 6936714443421567451156) (lf 10671579275)) (node (lf 11437260579116744491030) (lf 1035947769988956250) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 62127843434573) (lf 7822338327135587500096) (lf 62127843434573) (lf 62127843434573)) (node (lf 909391) (lf 104460248924192) (lf 909391) (lf 909391))) (node (node (lf 1297054836638023696) (lf 981871586225405957) (lf 8117450180428713984022) (lf 1297054836638023696)) (node (lf 68723570860085) (lf 8043699237328807100446) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794139) (lf 9298194960918998990938) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 1044926379995193382) (lf 2023655) (lf 2023655)))))) (node (node (node (node (node (lf 155655) (lf 16510779624) (lf 1022420481317765168) (lf 155655)) (node (lf 1335331) (lf 1035914784640122910) (lf 8191246163922941165590) (lf 1335331)) (node (lf 68723570810925) (lf 8043708244528061857822) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909905995) (lf 137998105337868) (lf 52232909905995) (lf 52232909905995))) (node (node (lf 1646745) (lf 3195163) (lf 990899676805562436) (lf 1646745)) (node (lf 10994520700901422022666) (lf 864791193073483830) (lf 8117423166527531106340) (lf 10994520700901422022666)) (node (lf 13356277955) (lf 8855419034664868462636) (lf 13356277955) (lf 13356277955)) (node (lf 14899970256) (lf 1130500273023090702) (lf 14899970256) (lf 14899970256))) (node (node (lf 1812111379) (lf 3342663) (lf 7305586271203111387150) (lf 1812111379)) (node (lf 62125695672361) (lf 1080969472611582016) (lf 8560280150977884684358) (lf 62125695672361)) (node (lf 8043708269824413548682) (lf 8855301946572114755638) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15638241481) (lf 846759199962005526) (lf 15638241481) (lf 15638241481))) (node (node (lf 12550627467) (lf 3285391) (lf 8560027921910960783380) (lf 12550627467)) (node (lf 105015777091735) (lf 1135026961187028997) (lf 105015777091735) (lf 105015777091735)) (node (lf 12396716465226405969936) (lf 9298077853035035983936) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1958119) (lf 108858295500832) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1597579) (lf 1139548161054703836) (lf 1022439173015715888) (lf 1597579)) (node (lf 55528894341157) (lf 927836090164428844) (lf 7010609509406131847194) (lf 55528894341157)) (node (lf 4362592311) (lf 819749693805723692) (lf 4362592311) (lf 4362592311)) (node (lf 9224371956933029609626) (lf 666609717308719116) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 7453250302387237781643) (lf 3227943) (lf 1044943972181237830) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 1135007169977434117) (lf 7231970450385677025328) (lf 33538124849165)) (node (lf 125908377247941) (lf 918836583665713204) (lf 125908377247941) (lf 125908377247941)) (node (lf 107598678076773038304280644) (lf 1130485979774369812) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10182836929063844724740) (lf 3375445) (lf 828740400520101902) (lf 10182836929063844724740)) (node (lf 16174686353) (lf 1035940073407561804) (lf 16174686353) (lf 16174686353)) (node (lf 112713566560397) (lf 8855419040162426601526) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 999881587292880918) (lf 1958125) (lf 1958125))) (node (node (lf 14832607381) (lf 3219847) (lf 6789095455934860443670) (lf 14832607381)) (node (lf 9076653868811560468630) (lf 1135039056419192944) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 696403) (lf 8486529200181396406336) (lf 696403) (lf 696403)) (node (lf 132507057660081) (lf 747687704741068836) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 188423) (lf 3416479) (lf 1130512370738184252) (lf 188423)) (node (lf 10847144912192639614982) (lf 100064484048948) (lf 101160975794208) (lf 10847144912192639614982)) (node (lf 864796144299327646) (lf 8855256905078282829868) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 139103053766869) (lf 828739303894351884) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 1171471) (lf 3375413) (lf 6936615359831718608908) (lf 1171471)) (node (lf 103915728511117) (lf 1026922978548154426) (lf 990893079266000952) (lf 103915728511117)) (node (lf 1035941177349128326) (lf 927853678659469364) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 1130506870495608852) (lf 1892455) (lf 1892455))) (node (node (lf 711652314142883974) (lf 3391835) (lf 6936804512115580141582) (lf 711652314142883974)) (node (lf 12282388627) (lf 1035941172919189582) (lf 12282388627) (lf 12282388627)) (node (lf 52232104534087) (lf 7600977394952135344186) (lf 52232104534087) (lf 52232104534087)) (node (lf 7584194661) (lf 1022421579353014298) (lf 7584194661) (lf 7584194661))) (node (node (lf 52229017165839) (lf 116557292929029) (lf 990874387567869974) (lf 52229017165839)) (node (lf 34638710399027) (lf 1080950779504132126) (lf 34638710399027) (lf 34638710399027)) (node (lf 51132995510293) (lf 8486529206778466173004) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007267) (lf 891802892817186852) (lf 2007267) (lf 2007267)))) (node (node (node (lf 598041) (lf 3211535) (lf 1022431477373730878) (lf 598041)) (node (lf 3825606697) (lf 125351036878853) (lf 999907975236206624) (lf 3825606697)) (node (lf 35737953509409) (lf 8855301941074556616748) (lf 35737953509409) (lf 35737953509409)) (node (lf 6376087631) (lf 999876089734742028) (lf 6376087631) (lf 6376087631))) (node (node (lf 5435957263) (lf 3359035) (lf 7305793435686459179020) (lf 5435957263)) (node (lf 11879637135) (lf 954868679756480517) (lf 999903577189843006) (lf 11879637135)) (node (lf 15638012101) (lf 1135032458745249844) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498665) (lf 999880487781253140) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 12416393367) (lf 3359079) (lf 6936651393026784149524) (lf 12416393367)) (node (lf 1499191) (lf 1080980466318344197) (lf 1499191) (lf 1499191)) (node (lf 113813078204559) (lf 8412697184591615311930) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676909) (lf 91266109194272) (lf 15906676909) (lf 15906676909))) (node (node (lf 122606218043535) (lf 864777998799732766) (lf 7674692293861860409366) (lf 122606218043535)) (node (lf 103916399583387) (lf 9297996769550045495326) (lf 103916399583387) (lf 103916399583387)) (node (lf 6376071239) (lf 8412697198885266473044) (lf 6376071239) (lf 6376071239)) (node (lf 8389566549) (lf 1130506871703568422) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 548883) (lf 16510681272) (lf 1022424879364341808) (lf 548883)) (node (lf 3422871587) (lf 1080950781048127518) (lf 8560280124589605617686) (lf 3422871587)) (node (lf 139101174472891) (lf 8043735266125826129950) (lf 139101174472891) (lf 139101174472891)) (node (lf 12765570287955624935450) (lf 16845135904) (lf 12765570287955624935450) (lf 12765570287955624935450))) (node (node (lf 1006739467) (lf 3244321) (lf 1022439174357893188) (lf 1006739467)) (node (lf 11611234443) (lf 927841587722567734) (lf 8117450188125295378468) (lf 11611234443)) (node (lf 14161600707) (lf 8855473077860397006892) (lf 14161600707) (lf 14161600707)) (node (lf 1818832) (lf 1130506870092955662) (lf 1818832) (lf 1818832))) (node (node (lf 10403094675) (lf 3490125) (lf 8191029986742780477454) (lf 10403094675)) (node (lf 11216124835161333661736) (lf 1135012667535654919) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 51132727140421) (lf 8412634131997808754742) (lf 51132727140421) (lf 51132727140421)) (node (lf 8855486620552901755048) (lf 882787996981035030) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 102815008776331) (lf 3457393) (lf 8117396136133673811988) (lf 102815008776331)) (node (lf 135802102669463) (lf 1035953267547095140) (lf 135802102669463) (lf 135802102669463)) (node (lf 132505178595529) (lf 8486430120989594075200) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913457) (lf 138002668584992) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 7158066364012550996100) (lf 9335178535360133824700) (lf 1022424879901212728) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 1026915279751708677) (lf 8560289133987883630618) (lf 125905692565667)) (node (lf 4228341791) (lf 927836086473228332) (lf 4228341791) (lf 4228341791)) (node (lf 51133398294605) (lf 693631315072991244) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 9887652990688889487364) (lf 3244331) (lf 1130525566220091472) (lf 9887652990688889487364)) (node (lf 90673421238059478307651596) (lf 864793387331960837) (lf 8191210149419573297200) (lf 90673421238059478307651596)) (node (lf 8412670172895966150788) (lf 1026922976333217844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 107598678076771388835266596) (lf 124804502126612) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10268876947) (lf 3539285) (lf 891790796242812942) (lf 10268876947)) (node (lf 132504104607917) (lf 1135019265209892940) (lf 132504104607917) (lf 132504104607917)) (node (lf 130306155323533) (lf 9298185933928534933558) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 84669039378458) (lf 1941675) (lf 1941675))) (node (node (lf 120958896783508) (lf 3441021) (lf 7305604289999667413014) (lf 120958896783508)) (node (lf 31339772813337) (lf 6862963501421172195358) (lf 31339772813337) (lf 31339772813337)) (node (lf 14295916739) (lf 9298194946625347829824) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919390896) (lf 1130500274499485732) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1237127) (lf 3211529) (lf 103360737509436) (lf 1237127)) (node (lf 15503515811) (lf 105557411659781) (lf 990895278289027104) (lf 15503515811)) (node (lf 35738356228145) (lf 7822257251347178405932) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353243) (lf 1022421578413490188) (lf 16980353243) (lf 16980353243))) (node (node (lf 9961593089371192508422) (lf 3506485) (lf 8117234002149041668108) (lf 9961593089371192508422)) (node (lf 130303739076749) (lf 1080966172666970117) (lf 882808886963765308) (lf 130303739076749)) (node (lf 5973286983) (lf 954876376337989684) (lf 5973286983) (lf 5973286983)) (node (lf 13208364209366475784230) (lf 882786897469407252) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 1253401) (lf 3539291) (lf 7674701296663068655630) (lf 1253401)) (node (lf 33538661834789) (lf 1080977169327194190) (lf 33538661834789) (lf 33538661834789)) (node (lf 100949364644900102929432590) (lf 8486421110491804434490) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501029) (lf 891797395259047962) (lf 8389501029) (lf 8389501029))) (node (node (lf 52228882915351) (lf 131950455947269) (lf 6936714444521079078934) (lf 52228882915351)) (node (lf 34638576115739) (lf 7600878300367170224158) (lf 34638576115739) (lf 34638576115739)) (node (lf 121510330785989) (lf 9298239989218691383372) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023651) (lf 124805576327204) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1187975) (lf 3326223) (lf 138001460691006) (lf 1187975)) (node (lf 11879653543) (lf 126452897726516) (lf 999920069864292384) (lf 11879653543)) (node (lf 106115691421881) (lf 8043699245025388494892) (lf 106115691421881) (lf 106115691421881)) (node (lf 52232909873183) (lf 666610816820346894) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 3288604689) (lf 3506491) (lf 8117459182130410602508) (lf 3288604689)) (node (lf 16040468623) (lf 981890277923356677) (lf 8117459212916736180292) (lf 16040468623)) (node (lf 5302231115) (lf 7527109351664846848054) (lf 5302231115) (lf 5302231115)) (node (lf 108807456308923179341512744) (lf 82470016122902) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 50031738740763) (lf 3506535) (lf 8117261028144852451348) (lf 50031738740763)) (node (lf 31339772698647) (lf 1135023663256404052) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191291231262545068174) (lf 8486529196882861523002) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007367613317292) (lf 124806381305888) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 999886538786652302) (lf 918821194462494750) (lf 8560136009401529499670) (lf 999886538786652302)) (node (lf 9224218816401005428890) (lf 8043645194133278556190) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6375923735) (lf 8855464092651374805076) (lf 6375923735) (lf 6375923735)) (node (lf 7852433461) (lf 891803992328814630) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1335429) (lf 2056379) (lf 1022431476434206768) (lf 1335429)) (node (lf 11476983971) (lf 94566925893676) (lf 846761396367786010) (lf 11476983971)) (node (lf 16980123837) (lf 8855419026968287068190) (lf 16980123837) (lf 16980123837)) (node (lf 122610379350219) (lf 138001058127928) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 9597722763) (lf 3178789) (lf 1130517868967493702) (lf 9597722763)) (node (lf 12550758563) (lf 981884780365135877) (lf 1044925280483475492) (lf 12550758563)) (node (lf 55531042054213) (lf 864791188308672564) (lf 55531042054213) (lf 55531042054213)) (node (lf 811075) (lf 1022425976594284558) (lf 811075) (lf 811075))) (node (node (lf 12013723795) (lf 3440975) (lf 6936669404126758780942) (lf 12013723795)) (node (lf 91882494649641645356941328) (lf 954875276826345477) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 100344827939109294114947140) (lf 8412643139197063512118) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 892971) (lf 1022425977131155478) (lf 892971) (lf 892971))) (node (node (lf 10403094669) (lf 3391859) (lf 8191210134026410508308) (lf 10403094669)) (node (lf 135802505322663) (lf 1135032459349426276) (lf 135802505322663) (lf 135802505322663)) (node (lf 14027432137) (lf 8412670166292385923136) (lf 14027432137) (lf 14027432137)) (node (lf 7584161841) (lf 120952923586592) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 303109) (lf 1024065) (lf 999900278990553144) (lf 303109)) (node (lf 1026913085091496068) (lf 1035922481221517356) (lf 828759092217905184) (lf 1026913085091496068)) (node (lf 106115691405471) (lf 1080958476085526572) (lf 106115691405471) (lf 106115691405471)) (node (lf 1567303803656110156) (lf 137998104789004) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 9887797121270329483268) (lf 3457325) (lf 138003608223832) (lf 9887797121270329483268)) (node (lf 103915728511147) (lf 918836587491065914) (lf 990888681219489840) (lf 103915728511147)) (node (lf 6912794691) (lf 918839882200645684) (lf 6912794691) (lf 6912794691)) (node (lf 128108474179749) (lf 747678908648046612) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1237015) (lf 3490135) (lf 999877188910317582) (lf 1237015)) (node (lf 8855301943827363070096) (lf 954876379760590926) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8707800064226900869260) (lf 7527136375461634375738) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958059) (lf 747682207182929946) (lf 1958059) (lf 1958059))) (node (node (lf 18144022454295) (lf 3383707) (lf 792716001010778134) (lf 18144022454295)) (node (lf 106115288719513) (lf 8412490003615593103390) (lf 106115288719513) (lf 106115288719513)) (node (lf 981901281160872082) (lf 8855365009061525962828) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 958547) (lf 1022420480512458788) (lf 958547) (lf 958547)))) (node (node (node (lf 139269) (lf 3326217) (lf 1130524465366270012) (lf 139269)) (node (lf 1384489) (lf 112155286732805) (lf 990896377800671264) (lf 1384489)) (node (lf 4362592305) (lf 8855274919476792344620) (lf 4362592305) (lf 4362592305)) (node (lf 16980353229) (lf 1130511268005314572) (lf 16980353229) (lf 16980353229))) (node (node (lf 13892722831) (lf 3506487) (lf 792710503452639244) (lf 13892722831)) (node (lf 8707655931444491223180) (lf 1135009369605242938) (lf 8191237178713918963774) (lf 8707655931444491223180)) (node (lf 7047028805) (lf 1026937269984591924) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 1130512368053829652) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5972893719) (lf 3318163) (lf 891790797451083790) (lf 5972893719)) (node (lf 64325255864357) (lf 981901273039798277) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912858300559) (lf 8486430117691059191866) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389500973) (lf 124804905238554) (lf 8389500973) (lf 8389500973))) (node (node (lf 52228882882575) (lf 774706006386376734) (lf 6936768487716607623190) (lf 52228882882575)) (node (lf 11584834534455804051482) (lf 8855256897381701435422) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1098999269653364932) (lf 9298113889528636407886) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056403) (lf 999889283874275364) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1187973) (lf 3277077) (lf 1130525565012131902) (lf 1187973)) (node (lf 12416524453) (lf 131950455947316) (lf 7231916400593078714404) (lf 12416524453)) (node (lf 869299194305118384) (lf 9298077842039919706156) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 778271) (lf 1022401787338113038) (lf 778271) (lf 778271))) (node (node (lf 11879456911) (lf 3547567) (lf 8191020979543525720078) (lf 11879456911)) (node (lf 16040583311) (lf 1026926277083037760) (lf 990899676335767620) (lf 16040583311)) (node (lf 13758980291) (lf 8486340043499488362550) (lf 13758980291) (lf 13758980291)) (node (lf 132506789404901) (lf 1022407285433204758) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10404369013426501148690) (lf 3260777) (lf 990873288056242196) (lf 10404369013426501148690)) (node (lf 11437260579666835947558) (lf 1026940570734198874) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 8781650092016033906830) (lf 9298194943326812946490) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 103360737280032) (lf 7584211023) (lf 7584211023))) (node (node (lf 8191210140077751713934) (lf 954849988058529797) (lf 8117423158830949711894) (lf 8191210140077751713934)) (node (lf 35738222026797) (lf 9298023791147809767454) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973385289) (lf 8855464095949909688410) (lf 5973385289) (lf 5973385289)) (node (lf 16980549861) (lf 91266109603878) (lf 16980549861) (lf 16980549861))))) (node (node (node (node (lf 1335431) (lf 8389500989) (lf 990888681689284656) (lf 1335431)) (node (lf 1351717) (lf 864785695381127212) (lf 990876586591125530) (lf 1351717)) (node (lf 35738356244535) (lf 9298185920734395400222) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 16845135960) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 10403045515) (lf 3309861) (lf 990900776317190214) (lf 10403045515)) (node (lf 24741897609229) (lf 1080963973643681797) (lf 6936804530807277813808) (lf 24741897609229)) (node (lf 117111747289283) (lf 1026920777309929524) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859779) (lf 124804099932174) (lf 1859779) (lf 1859779))) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 8117261024846317568014) (lf 7748434236364146507923)) (node (lf 12953460905) (lf 981896877879017548) (lf 12953460905) (lf 12953460905)) (node (lf 100344827939107644646129676) (lf 8412670160794827784246) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 811083) (lf 82470016581654) (lf 811083) (lf 811083))) (node (node (lf 14832328845) (lf 3539315) (lf 1044916484390453268) (lf 14832328845)) (node (lf 9076653869361651925158) (lf 1135033558256893957) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16174948553) (lf 8412697187890150195264) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074417) (lf 124809468690464) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1351813) (lf 3227907) (lf 882808887701962812) (lf 1351813)) (node (lf 10846928731713944436742) (lf 1080958477629521964) (lf 990888681219162144) (lf 10846928731713944436742)) (node (lf 12819325111) (lf 7600878308063751618604) (lf 12819325111) (lf 12819325111)) (node (lf 14832853197) (lf 1022408384273760268) (lf 14832853197) (lf 14832853197))) (node (node (lf 11611021453) (lf 3244337) (lf 1044957166320771166) (lf 11611021453)) (node (lf 103915460059277) (lf 954865381221548037) (lf 882806687940509752) (lf 103915460059277)) (node (lf 927851487757353094) (lf 1026926274868150324) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9003074085041039229092) (lf 1130500273425743892) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 84022336846697872777953286) (lf 3277145) (lf 6936723447322287325198) (lf 84022336846697872777953286)) (node (lf 3959873587) (lf 1026933971449659397) (lf 3959873587) (lf 3959873587)) (node (lf 1695823) (lf 8412580091001303466042) (lf 1695823) (lf 1695823)) (node (lf 2056363) (lf 828747000475746330) (lf 2056363) (lf 2056363))) (node (node (lf 18144022421519) (lf 3506559) (lf 882787994900365334) (lf 18144022421519)) (node (lf 12953526441) (lf 837756396002246686) (lf 12953526441) (lf 12953526441)) (node (lf 51133264076869) (lf 8855392030659290234956) (lf 51133264076869) (lf 51133264076869)) (node (lf 679987) (lf 1130507971080994852) (lf 679987) (lf 679987)))) (node (node (node (lf 204817) (lf 3260685) (lf 1130531062436134972) (lf 204817)) (node (lf 7046766631) (lf 116553870114821) (lf 990899676335603744) (lf 7046766631)) (node (lf 4362575929) (lf 7822284272944942678060) (lf 4362575929) (lf 4362575929)) (node (lf 14832804045) (lf 1022431474018287628) (lf 14832804045) (lf 14832804045))) (node (node (lf 1187857) (lf 3227961) (lf 8191093036038052151308) (lf 1187857)) (node (lf 11879669927) (lf 918839886025949248) (lf 8191246185913173721150) (lf 11879669927)) (node (lf 13490512069) (lf 1080983764853276724) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 124804502585364) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3825475609) (lf 3424613) (lf 999877188910776334) (lf 3825475609)) (node (lf 93091568025198314593337364) (lf 1026937269984591877) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131406606508239) (lf 8412670162993851039802) (lf 131406606508239) (lf 131406606508239)) (node (lf 16175177933) (lf 1044919782925426714) (lf 16175177933) (lf 16175177933))) (node (node (lf 105014032031887) (lf 819742002660163614) (lf 828744800714293270) (lf 105014032031887)) (node (lf 105016045559987) (lf 7600896314765679738910) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003002017000365523092) (lf 9298185947122674466894) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1728691) (lf 1130500274633703462) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1253521) (lf 3211543) (lf 1130517868833275972) (lf 1253521)) (node (lf 15637881001) (lf 138547525812276) (lf 7010591500505180471332) (lf 15637881001)) (node (lf 106115624272048) (lf 8412670155297269645356) (lf 106115624272048) (lf 106115624272048)) (node (lf 14966972575) (lf 738668410858405902) (lf 14966972575) (lf 14966972575))) (node (node (lf 14027202705) (lf 3293509) (lf 6789077437138304417806) (lf 14027202705)) (node (lf 1071961176731369614) (lf 1035933476337795136) (lf 8560289157077627813956) (lf 1071961176731369614)) (node (lf 14698537163) (lf 7822284278442500816950) (lf 14698537163) (lf 14698537163)) (node (lf 15638257833) (lf 1022413882503069718) (lf 15638257833) (lf 15638257833))) (node (node (lf 12550660251) (lf 3391851) (lf 7010501419716539875348) (lf 12550660251)) (node (lf 105015777091763) (lf 1035947770123173978) (lf 105015777091763) (lf 105015777091763)) (node (lf 44535523155985) (lf 8043699256020504772672) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175194343) (lf 138001460477984) (lf 16175194343) (lf 16175194343))) (node (node (lf 1297071879269629976) (lf 981871589111578654) (lf 8191237156723686408214) (lf 1297071879269629976)) (node (lf 68723570860077) (lf 8412634118803669221406) (lf 68723570860077) (lf 68723570860077)) (node (lf 52233044189259) (lf 9298239996915272777818) (lf 52233044189259) (lf 52233044189259)) (node (lf 2023607) (lf 1044959919260631078) (lf 2023607) (lf 2023607)))))))
set_option maxRecDepth 524288 in
private def p40638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39463e687c510163d240ce88171ae651bc5cb9073082a11bc23a83bf04763234728900b05463efa839cf4903420674a3c88171ae651bc5cc8b971b5652047bf8e5120e611b4805946928e6372c2899068a9031cfc3998817088e0eec1de838508360c743d787ad05fa1c2c07c808a9e93205c6b988151bf251e460f816f28de3d24a3f846f1b56106c18e8f3d08da3ccaa3fc7cd0f8a202aa3ec327011551ee2d0808aa8f31ccca3887ad0df6380437087af102e35cca3794790b22377aa3cc7790d2a20546fc866d28ea20caa3bcb99102a37e43eb87c50b2216642d08ddf1b964e2c33690290d0a408c2ed862f1be151c63e687c528e2205c6b9946f0e661eac37086fb1c021de434a868f0cca19fc4198ddf28eb26f4a249436a8e71f343e294718f52201aa37c41d085a108c6978dab077251b6192847e929b19a42d5860d129a256447789bf07b251ae38e8832a8d3166434854679b561d5c6314333866a0ccc045546585060ffc1ec5463863a51863c182fea8bf05540b185f2a8bb204c330931aa8b70f64a278612a8b3123c25f45e1874e0e7c08a8167028d17662ec87c90bc1515e24784870bad51560bf932b88224caaa29c34b06924f62a28c33f02de4cd4306944f91e223dc4a753b1902a4ec29d7c813275d24ce4d18932a61f16b498754218eee15f439294210a9551364ac891aa89723dc4785449932225b29d9c42d2765511e19f842b07a951169a189a8a887107c9d95441881a062c9f34913936e244a9ddc695277550fe12982fca87b03dc06e543b8e721f6c3145439827a0df2a1bc4b90d9550d63e583490bae127c01754338eba20a2a18c58b0ae150be27a8532a85b139c045542b89f216b43228628a7bb205c98a83ef262e0d241a593dca85313cc2d5860a910b2694442542783fa133ca12c8912847214c0355315902e1d0414b82992629237e4d088dea7f310349fc542192fe26b448a48e392ae238aa0fc3f3035d50762d585f29097212c458541b8ebe1eaaa0cc7830f5d505e4c18724a7eb1d8427f93f4a82b1e0c17d54138c8220ac3e48622a7b7205c3ef834906964f6c31549ab902e26ac3125411902e190c0c586270c4a1d044d5c7df07e1211e42389aaa7cf205c14993e6a81f0a4c3a1540d81b615caa05c4a70a654fe60bf93f8a7e74fcc49954098f961f7c2ed54058eda5012a03c28d0822501606182d8a80726dc4a254018ff2198441553ff8826205c99b537d8f024df29fec11502994fee3fc85daa76b205c1a193b4a7f3205c1a1844107d54fde2d785b1005d4fd63c08742a7e7268c4dd45018a0213f401746cf8d2a1b3a9f8c4f527994fbe139826d0d7d4fb64a2897d0c161eec39253eb909625f439253e990461c944d489b712f94f9e21a83eca7cb0c9423e53e3929a4c649a84849909225329f0c0c305b54f7e4d68946a7bb14149edc503005d4f6627d84f7005d4d069a08946a7af1b8c36653d5a77a26ea9e9c69f0d4200ba9e8c9b1121b264448653378cae4cda9e7c67f03e54f363b6937ca79716a4317860aa7931d943a153c782fe0fc29e2c0db0526110c17f53c385260bfa9e0c69b0ece4df29d3d3a713694efe20683e8a77b268c4b55327a64e1c929ddc4b90d9d4ee64b6899112694ede392894b1322260a9dac44107d14ece19f83d4a7631fe43238826a75f194c3fc88268a3b182c28e93ad928a26dc48453ab920625c29d4c945274f26dc4d453a5821a04d29d1c44f07614e861d9806b11c2214e4c38852a73f121c260539d8082027429380c4a73700fc1368211046d4e661c383c2a72f0564083812703fe4e564398179934e22320bbc179001205da9c9c0e903f5044e08981110fc14e46030805b012202ba988c80126214e3e270855b0b454e363cc8584a71700f40b4808aa7131b542719370a70f08441195385842208d29c1c053091a13d425f53818d361a7c255537fa6fa1d0c40a81948acb159424684bea6fb205c1468742a6f713d43a1536f85124dba9bcc03b059e14bc062537180a24dc29bbc05104e2022a9bac61f0e854dce144876d09f21d0a9b8c255005a130a9b7c78705f94db602984e301154dae23a82c7066d4da645e8899934e22629b0c05126c14d961369364a6cf1c0465f536580a2084412a536380a209c49b0c255002e022a481c9a512054d7e2cb808a8f734d6c30783d7128a1ee49aec84b1352208a9adc8e711de212c42489a9129a183430787b70e2a208a9acc8130ec61fdc41453579026196c20b87f110554d561df83c101154d4e1dc843908f54d462188832a69f13a4045534d8fce169c9a5d34b104626a442588e7132a0f5439087c0a6971c4c38b87c107aa4d264cc89a311d54d1e2d6863d2667205433d9332a68b1e242bb5343936e239a9a0c84713714c4e989862aa67f205c146840b07d94cb634987ed0ea64cb299ec8130ed610643f88828a6771a6c35e5339902a13e431453378ed220b299ac16f07b94cce27f8622a66326e4997c9ad11d14cb611386aea6570a341f6532990ca269448e5327935a25fa992c34306920952991c5a90c62182a990c48709be1fcc3fa84aca63f05bc1ec531d936e26d298dc7f9105d4c6642489bea62f18a43ef83eea62b18a4989c5b30b6a00ba988c69d0f0e094c36f530f8c8e188a986c4b90a954c2e03f8085066d) (ReplayFast.packedGroup 6 0x391420e873f0e66205c17f80f926aa3efa722c41d0fb21f3440b804f00a22b6c1d3842d15590c4639988e9195e1cfc18883c11c8a3a1e7fd93549c8b1ccc7224e51867a0cfc6514a6b86f226ec46ac9a311a90c46a3c873311d21ebc37d870d061e32bc7288e8726ce01c40a7816902ce0ef42c8904320ae095401688170d4608ec20d8ecd088e3dac260936914d6166434281e309560c429b4c817083635146348d93198a12e41fd90469d0f1ccc4748e449ca351e439988e90f5e1bec386830f0d4632bc39f8e5126ce03f474382d6a6cf1cfc399808b1ff74ddc7fd53638fda402e4d189990f813a1e11b801f28f523264d688c89ca31a8c40a87d70e7e1f14038814f02d2059c1de905704aa084401682d505ae067406181a90956177c1888e511b490c4640b900b05ea111c0da8e871f2a3dc473e8f9b1f0a3ccc7588311008a02542e184d5019617ec43490a5934224f2845c88b204726944324e8788da3afc80e902320223a1c2e184d501c617ec82fc1fd127a416e4d0888ea017402c2368f7ea0af1cfc399881705fa0bec22381eb01b6131482190b71e5617ac8524a6b94d63e82821c815205319a43398dda94d711b481448e9a8f21bec38686e1061e32bc3e687c50f52202c535816907820ef418e88171f7e1a8c11d88e91ed53efe7df8d45085a34227dfc423084e33ea474c81708363b3417588e89ed7205c20d8c911b5e35dc7b58ce891d31a4c39e8733102e410c4744ecd9efe3efc766903d08ca0d6466250438ef215cc2b88665096620cc9ea86ca9ed70fd47b548e98ef23d2441989bd137226444d6896d11d250dc6ad8d9318f6346c7f3c28307ee4eca7a4c6650d1d29ae38686fb0f9a1f1440587a90dc21a4c40a873d0e660c9ca39808b26da10741758ba30ae21de45358f489f73223c0fe4f6b844e3ee27b2c5f127721b2a7a4c83328ea2d52763c9a710b539466ce8d87093218bc8454a6b8cd219945c5808b0ce603dc2b98dda91370ffc1fe8a16861f32bc3ea87cd0e66205c3e2830f113629ac38087ad0f561af440486bf04f603fc020808b26ee007c02986db1e923b1c41b8ab3160639441fe8a54949b0fe45264ec78e661f543e686db00a6205c5d18adb16223b1c7284f4984f60cbc1194ec787ea29fa728d05f1fce1b248234a6b995e1ccca3f8a6b04f61c343d64caf8f9a1f14385880694d7226c7b58a6b1e920c94a474a6b9ed651fc44d830f0e7e1ccc40b87af0f5a1bec82b8ec714d603f416c8e511eca32ba728c3fd1ca129ae5358af715f6022a535ca6b26aa2b1c1fe8a6894d72b241fe8a6a9d8f1cfc399948d077216849b08ec71ff7013417e4ec7a0a61f5c3e293552716010476390430bba17145b04f6b91361ccc7b587af1ff6415e5cb8b9928f53fee224948c9ed720dc44d8b97173251f27a4cb9717320ccc6d54e5194d6339c5348cbf07fe022c1998c35017e0b6244dd4790e020c3c3998e510f5e1eac7a4947f0d1e1a44332862d063a20dc1de83c10df6205c9b38d3f1b4e526ca3387e907fa1de444d4f65880e314a7a4c7cd0f8a202c40b8d730e660c3c72887af07820ef46738dab07ea108c81e9471088d394604280870f9a205c3e28e511ae651fc1e08ce7100e36ac3d483f528ee11b47bd4e51902a205c41b947f078232fc6cf8d3f0b3216441fe8d811b1a18cc33690570d0a416a187c7cd0f8a0c3c4054e458b421eba6ddcb7916ee022a44dc823274e20ca187cf491ca21ccca3c827f0e161bec187889b0e6611bc23a83b90f5e16849b1489ba91a1ebc41b948e861f39147a4873f0e66205c3c5807900e2053c1e08167077a106c14d831d293a36ec187823d11363bcc7bf8f9529020bf40f585e91f41226e077846d062e224e461820512ae224a187cf4928f209fc37d8e4500e2053c1e083bd102e106c18e8dbb293a0a6c0b480790f164da4a4081b5061e205439f87331ed60bf423681eb01b6367c7fd866d1b190c3e12a939b05ea081c18788bf118626844ab889b11260c447b2846d04053d967588f65006a08aa188c0e501de39f2187c30f062211b40728e7ca6d31cfc39982fb1efe3b3412a939b01de00d41038fbf06224da41154fdf80d608ac44c884e9b77205c1e0841b077a059c0b4807100f23d24728873f0e661ebca4e8f01203a36ec805823d29020bf40f585e920513916a3c86fb0e1609fc7a48e510e7e1ccc40b806100ca52543d7949700f201c41e083bd08360a6ca4e8fdf047a096412d8faf20163dc416594811c8a06d417e81fd03be223479e89a710b64e427efc27f0e161beca4b816907e636ec1308fdf08da3d949cd8f6a9fbf0f0437d86e10752205c69f8da726ce1a543bc87e9067a0d743669449119936ee40a87d70e7e1f1475f901d1fbe4e6c16b81a90bb6408c2e18dbaa93b526c22b84591ee1526e40b8d3f085a340aa4bd48d08de525aa4cc0f905fd525ea4685a107724d8e39f873326c60beaa46c83715ee1684a465495902e11d4a49c31d0835524699788d2a91f2bdc193948d811620dc57d548b899e52262fd885380d6214c49f4dbb9bce18cc2cc8dbaa907520c428548789b205842fd94858b0e24f4a41c9a1123d51e63e687c5100d51ce39f873326ee022ca37c04d060541ce4d0889a9e931f543e68733102e1f1438087ad10121afc23a82c10835)) (q (ReplayFast.packedGroup 6 0x51e437d86e1061e1cf439987af0a6e0c4419283c68a8317741e6cac114562c645b28b5907fe0a0c3bc84f10c664fa21e5c7e50e9e00f401d803f00821a4c24c86350d4e395c7698fc512be268c4d78823054e0d6450b43c78fca1d3c01e80410d2620543eb88170f8a2bc45588aff15be1de427886330bba2ba424c85a90d4e256c4af89b7134625144be89af0c221c941e6882286230c9458641dfa8f20c3c65787cd0e661f1418881df0f5e2c6c2a081df195e51e439987af061e0c4458d8549078e1a8c1e58583063a205c189841b1ef5160e7c788170b061134a498f7a923b19fc3474583836a1c343c58f7f28fe247404581671de60bac0238e7d01ce03449948582923b037c07d80f70b0638dc73e891d011e01144d2886501990f2e2a483c70f8a1f3465794790e1a1ccc0ef87af061e0c4458d86a3102e3a3c74d8f7f0796202a74dc44d1ef6205ca494e8f995e1ccc3d78e8f01ee022c1758f7f0f9a205c3e2880b077a3a6c5ed8ea7886233b274dc42f085a2f2a747ccaf1f1e1e2c73e80e70b0624744d2886510fa023c04a8e371e66067c0ce8f9b10423dea43ec045019d21be3bc86ca8a9315241e387c50f9a32bca3c870d0e66077c3d7830f06222c6c37d86a310160c9c0458167029e4e2c4378ea7215a3b6c78e81051d1e038c74d82eb20d207040ff8047102e222c4d2887d027e17a42f5842d215e425c2b58d389d1f059c78e8047077a053c74790690382080c44589a510fa04fc2f58375212e4dc47fa4ea78116053c3c580f10b0624844c388910409160e2c2858309b213342698509213a421424384aa9d1f059c0a7881707960bac0da831d0406106c189888b1e163a3c4d2804710ca0342437c8170f16119422c8327063a022c0b3841b209a414c785903d01e2136402383cb05d616140da8e8f124a034447a886e9d432684428806a9cc3520c0354e5d92be268c4d743c78a920f1a4cbc1670115152618794790622077c58d87330f5e32bc3e687c50a830cd49aa880a878f32bc29f94790df60c3c18881df163613141e343cb888e0c9c1de808a878f14fc18794790622077c58d87330f5e1bec3868caf102a1f343e283c7101615242a1854107963e5473e8fa10d06079c2f58ef2927b269443e43cb8f9a1f1440585490a82150c26686a3102e03c449e833101ee12e41e5841b1d1d24f63e687c51016012c29f8815102e022c9c5814f02ce0ef449e89971e463a8485b8ee10d0604140f5906f08b2080c44589a510fa04fc25c842d1a81265e3e687c51016022c0b3814f2716417c2fd85b90bd63a9c34885c51e261964258493d902a205c0da8683088e3cac0e090768a9342b47c785490116059c2f58f1c8a930584267853f0d46205406f80fb01ee398474d8033011e15248578683036a07f4446888f134e268442d893d016217ec28485b9093212c483f43c7995e51e4386873303be1ebc187831116361f343e2880b0df61b84348862d102e0f1c1e59047213a1f943a78693102a1f5c3e290a11046069c4d889a91dae26444db8961128a1a9c24a85c50bba37a44bfc66d28510f2e41b8d4107fa33021e3d09d212e1f943a786930e7a1deca1b896712d225ac4db89ad1346256c4d4894712fe265c4dd86a90d4e125475f8823078e3c640b3808b066203ec29b8e5d1f161444153846518b50f1e40a88170bd217943e08f8b079611942798d3d078e20ca1e5c7250c160f2c79ec8371a793afe24a87d70e7a1f14316850f0b7e14cc2eb8d05906e35f258dc7330f5e1f943a786fb0dc21a4c3eb873d0f8a013402985711a0a0fcca3f84751d7e415c3bd84b9212e4274a1b8967136e256c4d486a710461254316850f0b7e14cc2eb8b1a9e0326b44cb87c09d7f20dc5724d05902e0c946828ebf106e2aca75fc3f907fe3ac618e8a229a0b013c0299053208e17ac78541df861e0c44a3c86fb0e1a1b84657873f0e661e2c3d485a11a0a39142dc87cd0f8a202c3f2874f0d461a4c3eb808b26aa4e2c0a78167077a17742ed84950c5a14a435384ab12be00b424389a304aa08dc4d781df10450c4e1118c4b07fa30aa111c3ff080e32920efc73f0e66205c17e82fb088e06d40ef8eb108c60c4c1118ef29d633dc475f8faf1e7a119401a8359272d0c4e23182231f2a17ac7c5422381de080c44788911342261c49e88c1062a0c4c03482230bf63f42743c1fd1b43416c4404d058f521c34682873f0e6639143e687c510161a8c045938b029e059c6d08599096136867588ef3020a00d47ca93691f0934163e687c510161ea43f286fb0e1a1b843518815102e16642588e8726ce022c9c5814f02ce0ef4780901d1b4235046cc8cc128e2341280ec7e5102a205c80e8d951afa34ec65d8cff0c660cf41fe842d0b564d2a80ec7790fca205440b901d093232dc67e8d7f1a6e51c619d83fd085a18c42d4934aa03b1f943a786930d4e4214789895b136e259c2f586caa02303bc1024f0188da407478090111d7e04149c8c03926d317147fd8129127621ce4d38872a6cf1cfc3998e44a0af20dc5814e878e7e1ccc1e08e86a08713bc28d4ffb89aa17ea7b5cec7109d3b3644782049c8b013402882fc86231f343e28311101523a618a83b311be22fa0bcc17910b50c4639988e90f5e51e43868caf0e7e0c4420e8e451d9a0ef4a4c808a9d9b) (q (ReplayFast.packedGroup 6 0x49fc8e883af020a4da49424f7b80f201ec1e1829303be4f1c795c7cb10153c8e03c807b03be033c78e8041061e2bdc58d8a1f044e3dc41e18a850e9e1fa403b801500da00fc03e8443028a2bfc791869d1f663bdc9b0836f1f512bfe4f3801500f201b40a28a850d2601dc00c803f00f601f43fe8aff26c2130c3bc813d0cee47348e993510d9226f41e686a89e473c7422189e703be033c020830f15ee2c6c50f82271ee201e403d83c3150a1d3c34987e91e562bfc3bc867726a226d44db895b1e461aa27b8c2930f0600fc1a1843f07d20fc40c581a115e23c647b88adf0e8618cc7ea4f7195e200ec0098019007e010478c850715be1644319928f252a144486e4f6b919a22de4c888b69e671f2c4044f2b8f061bec36d82e51cf93c8e370880e9e3b20dc0674f19807601042cc853c9e2713cc9914ef38f0216442ba4ee1a372449c0e592149db71bec3fe86bc9daf0adc3a14e9b8f0216443d74e7d8df61dfc3d649198b5619a4306462193222462067c041061e2e5c34980cf0dc21bec5d086210e761cc474d8a7b0fda2c6c1928a430ea6089c3bc86a912b626dc47389671cfa1b3411e82fa9d37188406786e100820c3c5cb81df161a2c6c5218ed7155229ec1138e9a9daf290c586873b0fba00fc53d822708023edc20d843f1f7a0fc4214817f14253b4e1a687e08c43033c37d8ba10dc201041878b970d261e0c58d8a430ea61884192877914f61fb411386a912b625844db899111ce259c46686cd047a39f423e847f05f60fcc1d483b905260d747288ad69cfb10e421a8aa915ae0a0c1fd93b28c4301041878b971636290c06786e1161a39f43108aa91d3629ea75fc7df0bb93a6e3a986930fda100419d83ab0d523a3e1ae894592c2264446646219cfa2c6c3c180cf0df62e84020830f172e01dc009806d0032077c31083050f5e25141a18293087e0fc43a182ff0aae03742cc81910a0d25165868a43007e2b5c1fb841b08da48c2310c7ff161a290c3a986e10d263a3c53d87ed08021aa44ad895f136e268c4a288b505560a0439182830e862b5c1a1843f07e21f840b6862102fe16945c48a130ce2184a747c7ff0ea61b8434987cb0fc620143548a7b12b6257c20089b71346259c45a82ab0e3a0a0c56b843f073e08f43664e7d9636290c020830f172e089c53d4e578fa6202a71bc03d0082216a58dc03b007e0c7414482d693a7257c4d188b492d70cec1d5837690cb1cdc3d7485b8caa176239ed3490f81033e06785418f8e1f3c403449784b23ffa1e3cf6b00d50a160358f6b016d033e1e38497019e150453d87f516de1f8c020830f172e1a4c3c185490f5a1eac5868305063a290c3a98401050a0aac45a89a312be219435744978e7a2e842a08a7b0fea2dbc020830f172e00f401f86e7044a461c94885c5252d033e24b80ce90a31e0c149843f06051f361dc8433073d125e2a087f516de01041878b97078e125c24c8b2f0f061cce2cc87aa892f00ec01f8041246603a486d43c794f601041878851172d033e3e68041061e2e5c2a0873d092e2e843998aa914f61fd45b787cb0f86274c018803f03be033c4b587830a921eb43d58b0d063a0f1c092806b109e269c42d8b1b1cae126491984591c6d395e01d8031002601b401f8b2f0162162ca1e90c29c6f00fc020913d05d64a0a58dc03d007600fc22283a71636076417181ab07e2106a1e3c03d00da006401f807d21ea0f1c2ae84c092d729ec428c22714860c744b540cf8f9a01041878b970a821cf424b8ba114f61fd45b789d300da006403e87830f5a1eac18e8a43044e2144067853f0982219401f804124ea4a44364928a995f0ee421d839e96cb0ee421d847e964f26dc47383d492d700ec01f87ad0e6e0b5a24bcba10fea2dbc0368019008201f4372849725f2136426792f525e6164426047cd8e7a2e842a08a7b0fea2dbc020830f172e00ec01f87830a921eb43d58b0d05ca0b9c18e8a43044e1f3458d896b01c6038486a496b94f61fd45b78041061e2e5c4e9885112d52c6e8918459227525ae020830f172e274c01f80cb08524a0c432c59909322cba428c03d007600c401f804110d221944d089a510a2216403581252196460424c80b08f9b00fc02086e5092e4a4239ec733155215043e182530d791cce2a0807b00f20d9c3e185490786203a35ec77f0db515062a08b530b071e042c887aa8a8319cc2a08b0d0a931e0c19287ac8a831e0c3be87ab0af2166459784ef0a82152c48d8959137e201c3ff8833084e2aa22a0c8070ffa12e45d043cb87721ffc40443c7807a00fc8c391830d9245ea187c69b061d0c464b589a3122d0c3e3f987010d79077e39f830f28f21b8437d81df007e00ec1888ba10ef20f1c40b8ad7102a2e2401e803b00821a4c3eb873d0f8a14dc597875109e217745b787eb0b52126431786a712b626dc4a2897d132a184439283d30f810c4641b81df007600fca3c830f0e7e0c441e3c7a905ae166401e80410df61a4c40a87d7102e1f141e3875107962e2456b8ba1148613c414187790e4a260c4c8894b0b2217745a98b6f0cda4f2a1e5c751007a01043708693102a1f5c40b87c50fca0f2c2a043cd932225821e3c03d00821a4c5938ab7165e289458f877905061d3c3f283ff0b22177458983cd0cda13cc318935d27d90c460ef803b0082) (ReplayFast.packedGroup 6 0x22064d0888090eb268443a48f79342241246cc8f711b1234647b88d0917723dc45d493792b224da496c9591259243e4ac890e92f32644a0b4485932212124afc991131d232e4d188ca9253268c49449559346257a47ac8f512a9240647a890092af23d44bd494391ea250a492c8f51249241e47a890692a3255c4bc48c392ae230a455c9571155227e4ab889e907b269c41e48fd934e254247cc9a711f923ce4d388f2910f269c443483b934a20ea451c9a511451f064cf87c0918b26743e048af93361f0242bc9950f811c964c2872490ab2604392448591f212121a0c8c506810a1e457828680d7215c035484f90aa01aa426c84f00d52116426806a80232114008484190820042421c843002120fe41f8010907b20f400851cd89321d443f5851f01520b6c10f86ae91e323c447b89c110651dce3b9869527ad46fe338842f02de0f5c3df83d90e461c744198947937226b44a386128d531a4c35446ad8d261ab2355c6930d551abe34986ae9fab014c7ea4fc5809a3f128c3c04d28791af634e86bc8ae7162c2b945478ebe151a8c1c76d280d3c663af8f1883bf204c0ef517b80a6516289ec817265544ee40b9454a25b0a24a315123902650ca87ac813263543764099400a1b71a6c9f750d5807a4e92865c053273d430e3c493c4a16f013c9fe50af90264cda2b2c0530ac942b61369384a14309cc9c4509d81fa4de212ac05104a9130e02984c2898f014c26344c180a6130225fc053097d131602984c4846b00fc11a4627902a189a312c8150c490fc640b83f08c5720543154623902a188a314c8150c51425e40a930e9057204c415421d8d420872249c69f09251b7e34e86de828f013c0a34149809e05220a6c04f0299052e027814a81bb013406e40c58076031209ac03d0269051602781448d7f1a6c35f46c38d361b0a36ec69d0db91b6e34e86da8db31a7436c4233807e08ca11dc03f047508de01f8236847300fc11c44ab808212aa254c041095112be02084ae895b010425644b1808212c21f4c81707d10fae40b83ea87db205c1f643ef902e0fba360c69b0d811b1634d86c4905f204c417482d902620b2414c8131051209e40988269feb01347fa5085902a50aa4bec03f12f90c3e3ad830e96371d8458d507f902a50ea837c041270141a60209320a0bf0ffc0b7935b263d20ee41d8010a0b702843a1448f89861a7c24787e0a0a71f8408f90478e76411a826c15d2721411e39c80a727a540f681e924308d248e281ec46b08da4a7a80ec1b3035e02640624fff8ef21b3248dc77d0a9a20cc98c891a9feb03e42ab8fc49fab154c24684c09fa315543414fc5814203727dbc2e105be0e7a76dc69d04a63b6a7d7c6730cee30327d0c7f30e02201a7cdc753044e0aaa7cac6a10e7608dc16b4f8f8d261a547004f7b88d648fa55dc46908da492a54ec1eb0d1d26661de899895331fcc4034a818fea202a408c7f50bb9203e40787c31021286e0b3880a93cf1f2c40345738f0213d42b949b58fea16b43f049998776022a4c1c4b91b5d25f6039801f046d25b6929912b0a8649524b0c04f00a20e9a473d12d237e072c90d4603a43e471c0e591348a8f1e042c587ae875f1fd440340cf8ffe0ef40a083a080db077c03d806d019e0ebc2a486fb1f363e3c0ef807b00da0ebc19287830f5e152437d8f9b0dc2033c020830f13321d5c7ca8603158e2a745c78283085a4ecc34a877911da23c44c888f712da260c4e0886f0e4a20cc2c885471681180e03b807b00f2152437d807d26c201b419287830f5e3e6c3708faf06020bec140874112c2180c5238f7b2765180e3f286930eae089c19e8a1b0d52279c216895f136e268c4738995135e0f6c3e0882302da180c2d2862d0c522a624b0c7e50d261d5c3c18a4b15962a047d082270ef20cec06d86a913ce2aec4b089b71322259c4be89b5119a21bc366872506ba151c1b588329f5f1f943ab85490df61b8419287830f5e107421e8fa10506286c4ec8a47288e3dee47389b713523dea7d0c7e50d261d5c5258acb13c22a0411387790b221aa455d895b0cf226dc4da93509f2b0ebc78ec3251f4128de98e895a94370a0c113833d164e279a4ccc1df00f601b41d783250a921bec7cd86e11636033c50b8a3714361fa434a833d0ef23e8450c842d1e3a26c44d789a91322268c4db896d133226d443787c10bda20ca78ec041061e28c43a78f1d10463e545154fa1877210e423f4f9b864a1e0c149843505f64c949df4caf8ffe32ba7bdc041061e29a43f2874f1ef6208c5308f958c5a3e127c7c03b007e0fcc7c7889b1496101c50d4f8f865e0b727c5c15b27413e1601e80410bb1212e42588e69eff1f244054f7b904618b431a8f1914b13dc6349895b118e1aa41ae86e107522022791c7e50e9e1a4c4ad88c713521abc1b185c710453c763f2874f104618b431a8f1914492bfe34e8eda875f0ebc78e8a50875f2c6c3c180cf00820c3c01e803b0fd23c7457b8a1f0e9e101c11383af08362ac419e828313ce26dc47383db02da06aa4f3c69312b622c435482ab0dc20c143d643af852601041878f1d15ee2c6c50f8227019e1d3c3f481df1ee23c8c1d787d3278e2bfa1d7cb1b03be3c740678a1f00820c3c57b82271ee22a1403c807b07863c8c01e8031002a01b401f8f7b028a279c218917f2506)))) (q (q (ReplayFast.packedGroup 6 0x348296dc779154a2a84419841d085e33e43c4939101ae4f0a09ccbd721e20f040a58d19098a1a0c09c92ada6ae34d209ccd3109722a8455293550ef20f043328695272204e431e86910af203e42cd8d130eaa13bc2a58917122a18849de9327137a1b3c1408833047a107417c413995422a941e0939119421fa469884b90ef24d5406f83bf0892199434a8a9f154634842d3932b08fa4ab496d880502714b6e403943d0d361c3a956c449153e2a8c4018139827210bc9cc4139a3e24b8495692db027209a418a84dd28a3230c427543d902a12e43bc86650d2a201c370943712d225bc9de8f01126e26ec19c85f510661f840e081cd0c3a4872995c41d086a20cc67c932b137550ee12f8ea0a7af194c9eb543585260fa2a19c3f32732508621788f1237d4e9611389b6a6bb1d949ae53a1909e230c18a50f197ae19dc87853798ea2487a942c62f250a3d9232bc5890cae1a32878cbd721e24e849d280851a62203c38793791a6a20dc683868f0d161624689942113724f7c989942aa84350845eb542b8c86349aa00c9b927db4f7c7b253a597ae4e846988d190ef61a54262880f097219d4370943712de4ef4a2689bb10661a3c9338579038a153a207c3f3081e4fb29d0c66521e202146988bd7101e1c3ca00867b1a4e4de469a88372742341c690942113724f7c98993a4a853194434854218ef220cc20e842f273211ea9e3d3a910454de63bc93c7109226fc9bc8832a7431de441b86310fce341ca098849136626fc419841d274211ec18c83f3188e505e3ab8822a8273d94689940b8b12501e32c8690a80334c48788085101e1c3c3f9880b0ef21f4c37086650d2a2f5c68c9437277a26ec419841d085e10a467c8d0727fb0a4c20683e88c8b16b432293ef894e175a9f6d1bf19f14fa62c484f50eca1944a0553c78fee1d8c7b853a3a62e05bc67c8413271b196c41553178b56184c48c84f10c5a344c962c769104d4ad604f9186a473027c06e51d18e5a209a8adc417105943c65eb86771a6247443bc8bd7271a349c8788d350fe24de43208833104e26f44dc872d079a4f7c84b9238a1e347449c68d27029634c43bc8aa5154220dc683939121e21e2427f93471a42169c3f393a3106626ec9c48929096615dc2b680f90b12022c68993170c6a34b4258849923fe17ac2e450f19a622f5c68c84c509724ad4962920704ce04e41d988e111820c5406f80c901d6456c878809701b94e3669891d10ef22f5c0a585ab271a4fa469a87f126f24f1a9f4c7890ef22a9455088371a0e4e449d0883313724e249ef84b32626344c9f0c58909ea15b29c6c5ab1a621de468c84c5097213cc903938d2712184c0e68832a7af1fe49b4539f882e42ba8e8c6651a622f5c8e88d350fe24e7c33d8d270ef24de49e5c5ab278f20cc4dc93df1ee21da468993c589e2182c309862d02de20ac9dfc41319f14e7e3328bd71a321dec25c9379271220ca9bcc42926f2341a8e8cd310cca1a545eb939f0cf6349c3bc88371a0e4e8c41989bb13724f7c42391d1262634849d2cd130ca2162434851d18b5618c43f3900b06724c8c48c871502da05bc4118cf907e647441f753a395422a949c893a1883a11fa9cfcd31154a2a845eb8d190ef612e441b8d07272219949c4939f10654e269c489bca73f107421784792733103467c539186460c7c045538d92964e26a24886f270f1b8440753858c8a4e062d68622a6f310742178cf9081e11ea9b5c33d07b94746144829323a2311a9b4c41710554d9e35385c9125a258a9b0c7650ff64d76253933aa6931da43258826a66f1d8c9d7532b867a402a7bfc4ff1efd4ca63aa84f1276e4c4a992c62112954c863b48828a6371da432e8826a473348431187d124714c663b48663104d4c5e384880ea62716ac319930f89e2182a94fc63f0c454a5e13e870ea52b1d8c3fb92918cb6209a945c5a9065b13cc3054329865a0ca404552858b9224a44a4527f822a051293ac6e10d4d494e13e87f30e1d48e63f88f7110121d143b187690dc234b468992338fd6487e24c86a6a4371d3c41151d187fe33e282fc8371a0d15be39a856e9fff121c2614f9582be4e827bfc6410c4504ee09c813b107621127b8c8270cae4ebc3208d131a42349c7b2c4f1279526de3f68f70936b0d2ca1a428580660a124d6c4ef2841269e141905e934b1a6c7ca49a38d2a3d924d0c42b28a117864b085e0933f2054989499d807e4e1a4cdc0f1290d265640a94129323099c9d1498f89b24e324c3c817262d101634a8ffe8447101411149858fa23dfa4c0c815136921be34a886e8f9b0d0c3e6497b82ce4e624bbc76d27c125d607d936a8d4f1a4c3534127806a049a365c6950d9508ae01b822a845b00dc1164229806e08a224dc0390935127601c849c816700cc05940b5806602d2057c033015d02c601980b0816f00cc05b413f808e04fa095c0350255032e02280ca819b011406640d1808a0342120c0490481090e0248242847f012411f42478092091a096c035025909160248244825300d409444bb809612ea366c6950d9922ce4d688b292bb26b44ae4857936e215a4b3c9b712cd21064c388409153261c454489d930e227242fc98710bd25664c389769183261c460486b930e21aa490c98712410d064d08340907f268441f4905934225d2453c9a1114d) (q (ReplayFast.packedGroup 6 0x34b431886930e9e51f48788cf92732344ca1992f0a73316ac8788cf90b1213d49e68c472732101c4198823083a26a4a018293123205b41f8547d8c621c6c99189491092402c4d9833d104633e41f993f3886a50d29dfc76d018614e29d1c7ef201549d69f985f2923f23dc48f5233881a4f9a103c0ab049e19945eb92751a6a19ec69393a3129e512c1038d210ca620ac1f991bf277d081e3fe8665274621244df894b079a4c6468982071a0e10a44198711100e103e37086f9246634b2103c6652746253ca25894b079a103ca1588291a5a081c3708806a8f31be4a3a5275954a2a8441b8d070ffa4bfc93a880b26aa164ca05c6550d2149d63fe867b1a4e199469087e7285634b43a7940b1a264c4c24c894b079a49d440353dd8b5a175a9a4c18b27b9093e68c877d0d0619945eb824f1a6a1fc49a48d1309de190441588270e8a1d8c3b58d2d188e1a4c20b8d07085220cc4de897905064efaa3ac7870db1518e10a8232849f34643be86830cca2a945508bd7106e341c12787e30fea1fcc6908ca11a5a169c34990f119f2190ca2ac18b081a4f7299fc92d1365185e27c863f031618a2127c8371a0e02ac3fe86831a321a745528aa125fe093c31e85ad1302201c40585d70bb60ce437086f907524d5424a81211a5a3284348874f0fca1a9c2bc859b12c62594689890f11a213bc28b882106bd093e05587fd25fe1a0c40c8d190efa199434e8aa515422f5ca318833083a10bc67c82930f0e093ca2a861710164d5419194990d21185e40a86190c2e4cfc3b78742a8ab1ff497f8aa5154218fca2a424f8f0e1ff437c88090db21b6c1df84bf0aca093c24393c104661b0aa31c6831a42169c3f380ab0ffa4bfc40a869d154a2a844dd8929285634b4349900b06721f8430a85b30b6a45ec256814d28c6344c24c86350b9247f42f592eea8c71ff497f945590161a442cd9354a8571ff49f6c6f9100d4f2e24384bea65724344955305926e231297fc6fd100d481e09981b29a6325e44d9828110460fcc1fe8cf9086a0fa2069c29501a60bfa2f2c4ab0bad0d3e0b483c2840f1fac97f40ab840e1794055858d069e1a1a2f2cbd71a3219d468c80ab010e052c103834f0bca34d4551c6410d1517960558d3109721dec1a7869517ae20dc683868f09c2481c98285e519421fa499592df0382499a343c6430d0d081e0558d27040e0d3c107c58d0d1d081e68c84f317ae19bc698877b069e02ac25c85ab040e34d43f893a3129625244248621126626fc2a885f503aa20ca103c77b0d2a19bc2d58a9f154620dc10794551a0e34843e98ca10fd243c4a198cf925e2344c2cb8206a6531d8c3fb8826a62f138c40352ff8e8a1da435384991a253dc63838a98869f34c43bc866501562f5c1a7867b1a4e3dc469a87f1274621244df883308524d5c6834f718cf6349c2c687790cca20dc6838f7125a718b43484f71a8661a543bc85ab19421fa48788cf925a6402c19c93991ee220ca978d3132652212414089bf07d2107441952db8eca128c99d52d3929224640b693e6869f34c43bc86650d2a2f5c68c8683069e34d43f886412692209c4158d130e4e1cbc3b584171a0e518c214880f10661b84a3a434f8d0602ac1a787f50c7a16b42eb928589ca1a421a7c8371a0e34c468c80ab0ef2199434a8bd71a42169c3f38ca1069e43c467c92d3100e1f4c94252d397ae34c434a86650ef2169c3f388371a0e32848788cf90f964a162068bd71a621a54332877921e233e441b8d07265650d2878c42f067a20cc875cf0113710d3e3f385a709721de434a86e10e0e50dc4d18d2d12d21d3c4ae88471e021aa4353834f0b7e208a7b8c41d28691b9e42488c48dcb1264942413b8fe2202a055c13b015512de2c482078ca21a1a09dc67717ad04e60b38144815704e48788d31154a2a7c5518aa117ae3dc49698d3510261fc496d8d2709fe4d1c7bf86412692265469087df0fa216cc2da8627104e344c24784a9029a1c9c3b1876b0ada15dc6969471188e164c04f8499082e031401792ff23fe4bc4683926121d6081c37386e5096e07e4055813aa5b74b4c69a87f10ef24b6c683842927954b6e5528aa107824d549eb92db0cae34844dc93ed1a254b4e5528aa1106e341c1e093550b264b6c346939928553dc66988779027243c45eb8d19098a12e49698d350fe24d5c683842910664b7c4de89bb1372111c310893327be3dc498b872d1a4e265432083e10c4d4c5e2d584f30aa217d40e59316a5a72f5c41b8d07078232840a59267240e070496f846f25a610d41fe8cf8a8ef4d54a39c5930d1d51c613f870ea78b0a341f741398cca43c46988bd70272341c3bc8837085234d441987f113724f7c7b887270e5e1da43b58d1328c619ec69385ab2789518e33287791a0e2f5c2148833137a51243108d19097213bc3678551047a031c17e930b28b309ec1e154558ef61a5425c85f9286e1b8454f8aa3041e201c3fa8d208bf313cc2d5896912de4f7ca2689370c2615440e585f4841f12e43bd84f30b561a543f393231296252431094491266402c2a8854b286e1b3c2f880c909b6097c10785f9287b213c455823ea8271f0c3e886550bb54ab617f83010522095209ccd3117ae43c43328aa515420f049aa81390cf6164c69392db255a4e664dc93df2626344c34886512826) (ReplayFast.packedGroup 6 0x55764518240aab703d4a8e487583a6544c094887510d155662c484beaaaf1adc256411b82361f82aaac1050251554e10a8236aaa31ad411b554f86ce090aaa6c38f07061f82aa5c22b2a93227c4305547a0e621740575545820e04a2aa1c06300d2023c12080b31d8e2292aa0c559097d54fe43f953d90e604a2a9dc4ab2a73130437b85a290f3227c43c55379146090aa9acec710cd54ce047887caa63025c07a80dcaa5f1f743e783a2aa5b09d411b552b84ee08d2a94c33b07560d72a93c7ff073d50b6020942caa4b1adc2585523998a31a41fd8d44aa4332d41fb8c38aa3f10041fa8c58aa3b025c062551b8cb24efaa8cc0db088d545e2d585a71bd95456085813ea47b0394071923caa270254066551181e2039c892550f806a00e401b9180840f0964103550da1363fe436490baaa17170c0945509870e052a7ffc84f12a21bd2614c4df1ffd0c4e104822885870b0c11a42238626088c1fc84031851207e321881ea9ef20dc6c253ed868653da40fc81f27da196c6ff53ed903e4fb4a83c8371b454fb632d840d036a4fb4a82c43329bd540e3c28742a257072c895550191960d7aa4ec425293953fe19d949ea95b1f9ca5654fd868610cc1f554178fce505aa65c751299553ee42f8876a9f30cf41fa83d6903f196c40f54f7887e53d614983f0a9df13c428f549d827a53aaa41c33907dd207e40f94ef290652746bc894f289646fc1fa8ceaa90706d4a4180ab29e70d0c21f94bea9e3094c1d35483a90653be41b881ea9db04540a354eb87560cec1bc54bf852652faa74c28d08220fa2a72c13d06f1207e32d881ea9c710bc6a154d386861f8240fc81f1b62534c6a1949d129e512c8df83fd1985534e32a881f1b6218b46cd86591b0a1d547b28d9b0fce21244d9882307e6534c1a18cc32942319c146843f07d1534e6cd81b5015643ac661481f8cb6207a90fc2270fda1aa240fc81f243e5272a5dc72307b952762d5862d0c1a182c0b784f12975487e0da85fd27da10cc1a1862d081a0fac0b6949c903f538c42489b3129e512c4a4894b079a06d42fe93ed0c5a1ffc1dc94cf1016203c2d587e30fe61b8432c881f1af233ac701833d0d26402a40fd4e502de534c40f83fd19b6332c90f8ce4a9cf46fc9a9c3f326a553966b18d511ae21d5490f54e3836a17f49fe93eca9c31f8c41153fd868610cc9fe458188161602a6fc3b908f504ee1dc813aa9a7208ca698755067a332aa6ec7171045536e14482d8a9b30a2417f54d781d202daa6ac16f07b5534e41187170eaa0f6c6a854d1844e0d72a51c7552945533e3fa83b9101553362d4860ca997126435753e3867e10ac9f154c987fa337aa63c5010e85236646c87c0a98b52549a554c386321202a60c71f0c1552863f48757294152fe1f881a107d152f604b802ea97719646a853ed81564fb46128dff290710c409e85ab2906252442488d5126626fc2fa935109661dc43bc8e0519d60ceca1c823d296f1ff436f54838b5618b430584f10cb2373a9f6c0ab2906305c31686550cb237ac6e187e70b4e1d5466f833b27da26bc41183f3296d4fb6a5c93ed0ffa37eaa5cc779293e26ec9a854838156195432c85ab2906304c60087e71eca2524a5c833b178d52e6a4f900b18421a4c60e942b8fe650aaa41c62d0b5652e42d594872976520ca5293131aa152ee3f487e719b552e6316840d2972182c2788dbf21d6332aa5cd4bb067652e2a5dccdb0fce10d4a528339286952e63f494a4a96f0ff42038d6b2966321aa5ac31908f94fb6a4f900b1bf61a4c9f68df6a9670c6421a847ca9630cec3f4949ea95f1df49a853ed8fe64fb2a56c7551045521e19f9486a9571d549e354a9827a12e42fa54a782ca05129f1c94f1092512c4df93350e3a4d424d0c16f1342183438e93e2a1d716a419d87ef294a182c38d871f21d64d42a52c9491092402c4df871926a1528e3ab8c74a943101c411549f8d2a402aa4ec5ab0c19526e27984f11b6d511e14183ff288d520e0b7833f29055266061876d05120c6416c5497829a42dc08b83eaa84b50940fd549587fa2f1aa47c33f2871523698285f2a90f0cec65954839342183439086e6a79b1d0416c53c5867e0f5a9ccc8d10f814bfe3fd84aaa5e3127c2eb520b88224f128afd20b037e457a166c2cd0e854a7e3b386c49cc31dac20c882e9a630fdc14183d897af1e243a14581851a0fa2207c4f90c9a18a2103ce610b0102ae5eb8677040e103c5eb80ab1a6251e4693509789f24a7a698d3990d3a20dc6838d311a321e149784d318fea348431887f31a5a1d3c3498ca10fc61f2c3be84f32516252c4248d30881f2f5c33b93cd1a6a4c6468980ab040e2f5c3fe92ff081e349c320882b104e1cb43b190971a5a12c4690849926ae104c683844708524b5a207d4830ffa4c64689840f1ec9520e69094818ca61a2a207c94b079a103c40353cd906e4f32a3ec5890c7e1a329e6cd07279a349c10394798c861a2aa3bc7fd28f14f3605587fd25fe081c5528aa1279a3464a3b880aa79b4f3469094338caa1a2a9e6c6312516252c1e687fd25fe2a9455088071016103c9aa8d130b361a3a207c6f9081e1d44696535d8df24d72127c48b0951081e0558bd7049e081c3c286650d3a19ec69392f127331fc469a52f18b561f8c3e588371a0e1fd43f98d211942))) (q (ReplayFast.packedGroup 6 0x132424396452d7f47a426e91eead7b023c03380632c07580c0fe45d3890e174ab5dc78109ea1d7c3a156b98eaa13c43198516a9230cfc1be949107a95ade391871d0c425124b5ac54b0f2a1b2ab59c18703064f4a2b9c75f09ea58cc2b956b189de145ab57c7f126315ab627084c086031d749d742f986021cdc17c56ab8df2558ab54c7f1105526463b18990ad4f1bec4074581868610cc2c0569d868610ccb4e56a5868650d2b51c69f0d3612b2ac1c7472b055a861929460ad3f1f2c1d0569d87720e82b4dc7d10f92201a7edc1051fb555560a89554ad33059c1c38144ad2f1d6c35f56958a5a0312b49d5ed0de1046e08e811aad23023c07080b0857b0af43a1568f841208faafed5fd016157be0f395ee85bb138416e568da84622440fe4563aa623fd42b1568b8ac203e406e56898d920912b43c0912cdd5a1644581fcad070a2416a56818b3a12aa16ec55d097d0b4e169872f05b959fe40187e0acfb1adc11b567b8ffa201ab3cc6d504a955062709540acef139c256567589c6130ab39c2332b9608daafdd5fb03f559c624384df095159be0768511016159b604880b0acd709fc04556698c9254fe2d686289fb70544a9f8fdaaccf09c41e15665811e038406656638e021d6c3d65661822e051a1ccc88d03f90e461c883990fc1597e4468204acbb04149ca437f87120dfc3f05603ac06222ab2dc5ad0c4955960259564acb3005400e808aacaf08541a656558026006c0455653808e06dca125651891212aab27cf0112d21b3ab26c7fd0985592e0ac9544ac93026c04e8742ac8f00d4102888d111e21cc75080070251591635b84aaaaaf139caab499d84da2672b21c1cb019559060e59512aa7b00d4a9e563f806a057426c953cac7b120c36484ba86631d84198551d8ff220aa297c52f2a39155e2ab85638ac61d0ab1dc7890ad958e624584aeac6f1d6c2c156358d02188ab19c2e305de1d0a292c1dd29d90ace07e8525013a0312154c2a90e2e0aca35ac6b5273558c602484d10d92213c45582429f8b00b401484ad010e04d2743c153021606dc743813e8ad315a47e2562f84fe09dc35f562d81de50929cac1fd272a04a2b15c4df0ad64f2a9a7c0ff269d174e27285290ba612a2b14c0950195589e20c8828ac4b25744b45623813e4f4ab08c73b2c2154be02780512a5d588606c80a6ac3f013c08a93d302fa0512b0ec423085e2f0274cc0e31d31584616d961105b1586e757815d1f25583e0a88fdb820a04fa24bd60f092e3f6a189c35906253b7e0b081591dbd586643b8128ac2f00fc01d82daac2b03a4b09c091015d584634d86a12a59583e132825f1f51583601c80371f85397e07480f11cbd582e3d49470abff03a404895feac13041c826560792f223b41ed485390a63feab02ccbb197e126465b5603a046032ab00c0e9012206dcaffc0af2bfb05e40fe55fb911624f409f55f98d361a8485a55f78096011c78b55f58e461842af9c69b0d4209e411b53678ea212649b355f19f0617147c955ef8ac254c2198c3310f5d41be34d869f095a4c6c83755ed92a2213aaf5c5292bd3139425555e7865609fc3d655d7807a575aaf2c9b9265e0f5aaf1c69b0d3a01d4039870ea8a3514418655e1a7360beaaefc7cf0f8e57762748806a62f1f3c3e39316a16b09dc11b50a38fda1a941ae5003a0063dd42348f6ea00711ac23690029e53428c85a85eb1e51576e18e87acabb309fc1e155d7821e02649e955d58d361a74ae9c087010a1c3aae8c94f28960f5aae7c41913231fdc41741898312061401748e3909e238c4c855cd8e4e1cbc17f55cb8ece4ceaae4c88f0405571e1388254a1ab059486a531b8ff24c6aae2c349052e0fa2ae1c6c504f24ceaae0c76d05b556fe07f847cab7b1e9c3d0874283ef013c02681f6ab7306449ed95b8ab7713e431f8626ab7306444cf83f0a7b71f7c9ed499f8e820a5c14c899eab6f16ac30955b5a6aa022c386880eab6709dc11d55b1805208daad7c7ff074152ae989863329551ece11395288f631ecc39387b08e671d7c39954378d2a50daad6c7f1224518563ef86150c3a4c541f855ab8676215aad4c1670295569e4b389a8a7b718ac28293da9d9b3a8476654d38ffe534a32ec65d21e9534e40b94d2ab4b13fc2b655a381d60c340578ec7117956861a183e887a71c841e98f00ab3f1bdc3bf87aaab3b25e44575529aa520cec9cc559b879a252aaccc6a70a2e565e4878962ab2b09e411d559389ce12c2946d28f0b864a32ac8c7d10b5e201cac7c4e7095556364de958b8c42152aac4c28307a9561e253830ea85f1624a17558589f2140c25555838dc61a9aac0c7d1101955fe0c59084aab31c34036808aaa0755642545383898612fc9c19502aafb052408bc119022e1f82a5bc78705f514f6a5b870e8a6b14f43968534aaf70d2414b83eeaaf3009401684ab018a1fec11795778ece1afa9bdc4ad09521d949bd5575914608faab9c6b10a5612aaa9ed53d109955c63d1879d0e8515d623282048adf15bc2ba555daaba225a24dc49b1202218aab7c13f001a08faab6c4e309894e1627c9384aad71f0c3e885daaad31c9c39a8538aacf240443d556589a23a82ab1c8010f0e094c36d55618e5a1d0416a43a58a4a14bc3a1424980a20594086808b049205121cec3a50fa60e72aafd449115d) (q (ReplayFast.packedGroup 6 0x1be4a3b86bf0d86137c2438765095152de12994b6a9e309f419b52c7900253c2960d7070c45463e963918f0b8a4b02b9ac5a90c215cce027804d03e95cc607f8336892312442db49ab93561d0431343e58fbe0f94314518785f6461c18150dba1b60952b97c0dd05f14dee27e937aae5b1dec25c85f90d9d5cae01385b6ae53064433e9727933e4f6c1f8564f8d2a12e4b2788c506ea24dc2fa57258cfe036c0f957238d8a570c119419386864fb40c985b30bc209340175721a56e46242e292b0ae3f0d0c22083f0a81b1e24a06571d8526110c1f8571b8ec21ebab8cc167028d33c6211842719e15c5e0868146ae2b030c0d857118f060c743b087ad05aa1b8410f9710ae270a44126821c8acb558c98884e322f6159431457118e9e1f94354570f8cfa5c36321970bae12062431286270b6a1414017425184a20872b84c5b30a06188ab83c7db0e854d7e2cd935eae0b0a3416a57038eba1dac64055a1851a5682b80c2890ec21d0ab7fd3112ac65bf627184beadf7162427a951aab83190c9a4537d8ec213fc9be552d8eda5704a9682d8932b20b43968994a8f7167ca3d56f9887a11f2b7bc33d07f65622b27c6952c9d591e0ac9646aca7054cb2955598e1655624dac7df136959760a9965cac63097cb18539582b24e52a81c4e12a0517e633785f8891f014c24749ad8e9626b228ec4f10a3947be26e91eead13097cb445643812a590a124c03d0491268633889a0a84319c4a1046e58fd61b924d2c72913494e5e01a9396addf0cfcb7756cf82ce5b3a8f2c4dd23c904b60ad812cac7b135cb1e431384b20c4ab00c1532c01579e3b095e6adeb056409454738cfe51ca40fc665103d4f8e33893e2a8fb19eca3e54b3881652caa67c7ff299d121634b8484931f03cc4c755cf8eca573aaa2c4e32a8959f613c967c8a5313a4294557389d255ca368c4e30da15b2627296c8aaa309e4aa8452f81ea14bab22c4e72c8959e61399678ac6b13fcb1a56118e525842b79c169026950de3bd9436ab3f1d6cacf553381c254ca161c275058548f6073923caa2303cca88550982ce5422a51c74929454d763f9935ca9331054a4c4f7f8cf63dfaa57c679295d1f363ff87cc92eb09ec4ba465d8ed219729e5c4df27953f562708fd483bf1cac0ef50cb89be432a856c03f21595bc63c480db06055bbe141842d07a95bb69ec945303060fbab75c8ef10921842ae7c6632b9d5ba618e94daadcf106441656e58cda183ab71d44f07b55b869a08832adbf1c043f983caadbb200436f56db8956009c06256d984ea08cab6bcf0111a60ddab6ac4d901e62112b69c959127d5b46270855909895b3e1c78148ad9b17442ea87e0ad971e24a9856c78f125b060ec9238ad7f011c0ab8ea0ad7b02240418783066d5a56104822aac9b1fcc35f55458daa1302a9dc0f90ac254e60f09238aa4b1e242b8550b89ce54929a7c10702ba542a8f7c26b23d3058c75051e78b7e3fea8f2c1630bf5478e39b87410aed019e03391e309aa47a2096c355025905e60bc8204a3ab1e2c2d1516788da0c5a868c46d04093c2e0dc962880cf019c8f284cf23d12306235820490eb081444888c10619217e393873705a91ac646088908a5314ac35884b080cf132424391e700ce16e4254852923d6217c8d4954522ce170c8f4485f8992018c8f3848700ce16e4254852d21a2024428480b110b2408c9a790cb0d8e217445396c1239e01a48f484dd23aa47ba033d6bf23ce121c264806710be434407e852d2a75019e03384c9090e479cab986d11e163c242a982910e85029607e969480cf132424391e72ae61b4405291a900a6010403380631e163c2442f90d101fa14b4b249671095600bca9c8103026214fc2ac855d22ce47b443a910090bf13248f380a523525b048e7806300d2024442f85090162217442c88a720464d3c86586c723ab1b548ea820904814d3e29f85590aba47b4b63910090bf02948d4809123ce019c031885f0a7e15642ae91ed2202074c0669023111607f48dd51d784fa4d3a42fc487099212ac8f3953901f246ec88081b92d7902968f3848700a601042648f0b1e12217c8b3810f23d213748f786d12ae65514b3885d123ae00bc051c0a501461d0a8ebc487099212acb3887fb23ce47a426e91ef2ae61b447858f092c9a1f8410d91d70e855516264848723ce3c2478591e909ba47bcab986d1021e014c02085232d95217eb5f954523ce121c029804109923c2c78486d110be55ccb65c74301465b16148802eac9b1324b265545a3ce13248ebc5532795217e264848723ce1b44b6290d12d82473c0208f0b1e1200a4b65850910be148c29587428da31b442ad84c090bf014c03380632a8a21dc42f9691016e440415182e323ad5b2e24384c91e163c24b3884ab0ff6593408d56c5a3ce5b0424380530082019c03184c91e163c2404c80fd0a5a0314b3884ab032e1d9c3fd916723761afca9c855b0ab215742a991ed22021d0c0e3828b272a040c01756c1ad82479eb6291e6ad83121cb6095572d7d5b06b6084c9090e5b247858f092d9a154c253858b2d7e09e4b65870ead9b5b0426490cb090e5b247858f090a46129cb5f96cb84f21b443a18213046d5b2629586b909555b1e0e980cc90fb408c43e56c589b247a2aa2d545025246a408180a3005d5b0e0168234ad83) (ReplayFast.packedGroup 6 0x618e19296f8b0c30c94240585f8eea1df4605585d82fa03640f940bb817605f40d844fb817613ec29c58578eca4f64c2b802eb0b710f4b92585982ca0522c2bc4a10a6561263c187aaaebf0074c2455f5867e05bcba1975f2be9080634b869904023e5ac2ac7610f59614ea2283d4b0a30ffca239445a88a208ac09c77f302560ee335983ab09f1f24c26c72d0c51103e0a690b7081d612e465835cae2b1934b8a584980e204d2c23c27b271561163389844ae8f1d64ba35845a94a1832af3c04f009a07b2a80d501135d51d699d967128e9217e13b885f2bcd605e20b98168403210410054c1935e26a480594032981080644881ff83fe017c10058438eb61522b27c77b2c9d506e2c5941ab083045c0a654dda65e211ca6e83d4a55b0be413992acb07f059c0a458138eb6604aafad5f507b960f611e96d687db0a4c209817f07d95a662779698b07710ac19f85a902de5d0c30998398e461c7c39e9334ae8710ac19f816f2e8560de3a98724b06b0cbc2a3583393a63e6ac18c33d06c560be18283a908fd60b60778eccb057089c90f9829928a0d8a51bca370d5d609e21796f6b04b0c94a0c5823885e608cb7b87190e79608e21786772fb226e4419575988265d62c10c76b1059607e805981d9292182ac0dc74105fd606634a87792b39605e3ae882cb02b4d0c4ad58138dee1eb2c08c2271e455fb61ff97ed282d603e20a832f08f9603619282f8b017036c0fa58098ece4e6ac03c73705b160162bc854cb0071d8416b5801849a0e7abe4c40d2f911b3e3bc86cea9fb062c20694fc91c7099c47157ff85120c64a5b53a9a7525eb2bfec74712f153569a194d4aff718d49a557f9a7360bf2bb7c3452edd5fdea9882fcafeb038c0fe571185125c42bf9c7410a061414b0b802eafdf13fcbf757f18eba209abf7c6810c4d5fb6a229464afd713942b657e98c46068431557598c9e20ac3e487cb0316193c1f787410c515c5e9a196f6a3b30594b8b5141a47647640df9140a39b24341e686930ea25d648e6578d88425e32bf3c66d25155f969ef94c0afb34cbcbec56c5a0fe5b1431457e3a6820cb2bf0c7532b3916762ce9376a81f1e0ca0740b3811e038405957018f065c022b9c5730a8d5f7e997970aafbb1f1c41457db83164c521f3c3e70e855f66bda8f00afaf05fc9f656c58b6616d4b628742ae9f1d7c2c5974eafab05b4bd65257a2a247dc0df9256afa7162c27a8536afa30a24a0257cf89ca12c28f6c16f23d95f3620996a4aebb16a4bae57cb808200fc36257c982fe0faabd7c1cf06f11b962d486e4881f16d420757838c8619f431287d10fbe5ebc22281f72f060e7abe3c28929b2461ca98821105ad5f1627c8538aa3713e4a8d55a188225682be1c12106bd5f0634a877b09e625e2bdfc59128195ef637b9562af771f3c1a184412e3e063c4b0818d27a55ee6134968caea714e4ba9853aaf671ce43f05761867e4d32b89c1810c8619f431287df2b765ebcb9981f12ec25c3c86a81ad035e0b2cb8997b2ae7b19fcb9e57b78b4e527a2b2d6ff0aca5c22bdac7210f7a0f52bd9c67d2e1e190c0c080292b765c940f981f101aa052434480870b455ec63338f1287cb0a4c1f883ed06920d2c1f287350a0a140c8c38051005d5ebe01d803d03595eb631894ccae6b18c4b9a55818f925602bd5c7c90c515ea624c96b08d671acc3b7573d8b125cf2bd3c44307d91b663fe86d8af4b110cb92578589325e12bd1c7652c995e864538242af3f0904bcec8a911215e6e02880530dbd5e66318866f25155d562d49754af2f1044ae05795807200cc290508ba11607f2afec09101d257f2bc9c03500721732bc8c3452e255e3e27f867b0c4d5e360b791ed289e53e2769c02b005a3b4abc5c92d119d5b1614a96c4af1315f4b58578789fe5032bc2c5cd29de048405481aa8f1b12643f5869309e218bc3a583cd121a25e49bc878d0a2d5e0e126970ea58f1114963563b89f258eabc0d449286d5dfe2e2926aaefb0354080577b8ea61a9abbcd59729dd5dde33e81eeaeeb060433e8624aee71a543bd8978a9df18bca775771805a1284b91576f868e00bab85c16d07b54b063c484ff0cf65c2c14892c0aedb1c8c1ec576b8f1213fc3a1576984a60e7ab1dc5890cf658eabb3c4452e495d9633e81812b755d8eb7191ecaec319f40c081f103e64354aad81acaebf23ac308871f20155d76ba191ecaeb71964b8a5759850225e2babc10f02695d0e4a4894f2016512c39083dca3db18bcba1518f82de516a2fcc4b90bf250da8c5d1ed2316463abaac4f30c215d1e31784f12e8d5caeb958194add700fc01d82d2a63f16a40b7862f09e25bac98f575189165d42ba9c59709595d4627384a8ae9f13d429c574da28a06fc8ed574b89de147aba4c0fb01895d1e9db9742ad331d644bc5133a38a075c89952bfa25246ec0eb9250a4df0454b4c44898912141a8f6d18f0b86171c95f518da26a471c0eb926ea297452c8f681c72201452e0e181bf2295462e8c585bf231945e632c80c3036543ce8b2917903ae43ca9edc29307d9267e4cf93db07dd5d1631286270fbe1d041f757438b5213c43085741928a0d92b9fc85712b55cf627a940c895f1224257573b8df25ce63fe86daa49f06cc07d901ca293452492781bf23d55a9621f96a4ae6f122425457078fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9ca5583f330c548e67ed8d610fce2b2c566867d106e20d46a08d7530ca353c3aa86350d1e16442cf85a11aae4d5440787a30e0263546b752298cfa1a2a8cbc3b90ffe202a872c141076e0e827edcfdb1a9e195441a94691ae93f6e7ed8d6920ef16b4bba4fdb9fb635bc3f2866929560fcc41b88351a82618c6ba5075b0d231527edc65515962b3441b88351a8235d418787010d22129440785a126a93686a018f6493971d744bac7f125211afe3fd86be92871d6c27a84a70b16197c299488184360d32429c33b0fde3c022fbc6e1243d15ce44088a72add07d604780ca806311b422c846508d6112495792bd259615cc0da803101be03ec07b90e522a607cc0478199232e0564b014031ae6606d413d803125c603c4973816109b207f444790a50bee465c429816703e9214e01a816103fa223c85283c306ce36842fd91f90b8a0e2c96b929b285a0124a1d92ec8bef06640f890d50b7217ea2c7c2c1133900c613d803112ea0cdc872828905360b2497380e9036a41dc83a81612bfe07f4914888d03323b1c8cb80af011e454c0ec855731c647e2018c27b0f4e1ea4973803102d2059c0fa919680635ccc0da80310b1e139496b85f7232e06640f883c321aa1b063ff83ae8bef058482685c52c1204147fd922923f24294b60888f2fea454a018d2ed09ba0584045938b008200fc018803b232e4b5c360928921ca171435289cb04ca03a442945738892116423692af08ca4b2c23592bd04f6639c83b90750bee465c0ac8fdb010e01fc0b391f925ce011c082904d25ae6384985963f0ae616e4aaa939510f606fc0db894322a648a42fd923905c6155c26c92e28ae71e0c83b907526f6638c2b996710bd64b7a9bdd07720ea06fc0db9153245248e4171937b2c6558fe3af875b0f4a1e9c25884ab25da4b8c2dc802d2c7e08d41329288b1c3116423692af08ca4b2c23592bd1fb6059cc7091f8b1cf03a4c7382c721c93f6e22c844908d64af423292cb08da3f6c95758e7a0ee41d406f80f101d2038c19b92e321ca454c17187a70ac53f6e13d85f707863f6c8728975058e06740d493ed083663963ae90698fe2209a7edc367232e09ec83481a125d663948fc8fdb25cd36860ac81fd1b42583a7edc10502b2170c8268fdb2aaa4b5c0df887b0082454c4a1804d01ee17ec264808ab1cb1ffc1c1838b0bc141a607487ff06ce465c9148e8723f20e2c94d8159006a09ec83b907525ce582496b81470052045c3f9880520d208dc97692df25120824b1845f782d2066491483c306ce068c87280e91d0e47648fc42ef8ffe0f0a0fad1f9029e06d40fa80db05de0b9c171929b0bee638c83b907501e203a497190e5074a556ac71c105272a171496b85eb27964b7a2fbc105008e00d416382c121ca4a24074825903fa4e5444785f71d41638614d82c721ca580491481a10d15637e20897a6ac430a4cb1058dd82fe5c72bedc5c531751ece20087b2905f20bc32797daaf4f0a4c0bf97a6b1b71d7cb8e87dd28a6503ac6cc18b2f1d612ea508407044e612c4d758898ec262225ebc29317ad620e31e9882b1af199ca5557ff820a54f2be9c4f112f1217e330899086570cac42f540f902e503a9b9c81526e55dc63b29770aed72054bb5564381ca590a322c7fb0c895dd63219774af9310e4bff54cb8fd6532abddc4372f915e1e3af97d2a6f31cecbdd521f8fd64de2340c6812f0d09461a28250a16b1d4c90f413b8ffe04ea4c3c215216920be327841303160fbc3e5882f130d530e20a94c2ad070c64b414e8f8ea6487c1138e8ea1eb198420c876b21e9635624c98250a9215e437096b12b2e4de2050c0a10911634e31a9760a96b1054a5a58d18c6218d46e157c7863a5f1ac67c65b030219f431258cd882a61c2b73c76b2dcd632e2d486312982208c38987152016252499158c98b5218c4afa44f78b3214e429a956909ee59dc39958c78f061ccac62c8d906f161463ab9850b17f021cc5f58178cb6605ac61c7632f95212e42583d4b183036c9a2482f8e5a20bac5fc07f0b4562f6a2583daa2b7196c8ad58bb8a2e62e62bc868eabeb10acafa58b7830207bac5ac3f506b962ce24384aaa9774cbc9ef94baab971fecae555db8ec21e0caed58b18f0215c2c57c74b18ed5a663be9698b15b205434e878726e51ac635881faa98f1e04a63565b8c92596ac55c7fb0bb552eea5d8612b1530844b3e58a782da4212c52c7350a75628e141874d12f162862c8989f8cfe1a32c4ecff522595006a008832afc7189c33697e2b02754c417e939b30264d92c4dc59130f162663389897a7c6183a4cac6411329625606d843d06321e24a6c589389ba3a82c48c325311f10f423f588d85121e0c18e82fa91df512c4e088ef109216ac33488330e36184ac39c59930e5622e09e8c0cb1130c7474d58878f060bf2c42c74105f961e63219878b10719f4b2d5881a652209c3ae8da8b0ff4ca4413875d19c9567e6d7959f1b5561f62c89878a8371e04a0d51d18d2a0902313c77d0cda20ca312c6250c4e1f248e8587b8efa19cc41958798cf61a32c32c63f30c961de14482fcb0eb1cb439a87acb0e71d7cc1242b5856a0b143a1586f85125bac3b08783304a152416a8e4530dd61c618c96f8b0df09e4a3d586d8b321ec2c35c77f0db961a61978480b0cf1964c32c5990d19) (q (ReplayFast.packedGroup 6 0x5a06020869b0d3e1394b408998b25319442555927a97e106ac92c1e5208d5f7639497dcb24700dc1318eccb2371a8434f991aa5231ca43e3929086bb0cf41fe835cb2433af42e2900eb23f1a6c34e991d8106020438744c18d3a1a7c260591b831241fac8cc1990262068c82359178f9e1f7417582e7073d645634d86a1058208d613a8234b2270e5417f484b85060cf4233845110963e6a7b5c33d0fda0a0c1138f9b1ed60d72c88c0092de9588e08a9622b21f1f3c3e3880a82571e0c095590d8e5e1cdc3d6590b81d25c7e0ac81fa85330a640c7971eb21313c42798d7ab20f05fcb8f4b07906e20d45835501aa02208ac82c70b0e1a022ac81d4370bed50c63c08053009a13d4a1852c58fe24b12c7bc7810e5a15543d558c1a81a63acc6058058df61b62095c761063a44b43d780c730090036095800d045925ae213896aae8b63dca0897450cee19cc6128de503225fbe32197eeae8b104c0c586650c825d12c80cb4f169a00baa08d41131ee062cc7e98ff8c865e3ac7ec6770ce6302ac7dc63f0b1214d2a08d8f70322199441b9411086e190cbc786731b2163de32198f6b1f30ea41b258f7b1ee19cc6ac58f7af1e19dc0c08be48a2b20dc6a1450d8a2a14344bc58f58ffe2602a53cae915da022a9c7c4e1271e168c2a98742a5ab0dbc12152d1821a529a89ec18b227923a613388e8a32b4b448ca85c525a93e2e4dc932f1376232c4de88b7079a1d4c141833d07f65bdc3f68227216a4ecc155835d2d820d8c21186af09ae09a47c5576daeda1ee2c79c81f0d2163c61d596d687db110c1f65761afea26f2a47c42d2ec1439621d90e4a64b10aca4748ef89e625fc992855087bb19a42d588ef29760f74c77c9b928d563b6b5889bcb1d7138426158e9867a1fa4c2958e78cee20cabd9c6e1286d18ae40a97b30c555ff61f996a8a7475bdc3ded33130f51eee2d493a28cdf19bc30747b58d265ff2290c7bb0f6a1ef49a545198a421c5428c58e3936263861e690b4b0df0ffcb7758378ea21f943198822adfb1a4c14198368e4b1a4c3a884ef0e491b6e36f86db091a5bf28eec27904690a5e1a4829707e1181e34a949f0c0e25e28a3d147037e4772c34d403263a183c38d8832a7771dec9dd586582fe48cab72c4f32dc9612e21b913aafeb0f34a655785813200bab5ac42f0cf220ca967c77b09721a5442a9327277a2454b5a5193a326171c96757798b5605bc30944c189c61302b74c7612dd114de29981a90a6d5da637087328c9b13e43af85990c995b861f983eaa5b320c496c56df8cee19a460756c1856203ac15556b1879a487ab35c5790d2158fe21e8476ac6f067c29952a785464a9aab7c66f25794736278877d2fce47344a5548d8cca4d4214fc723053d4b2e0b68283085e0f622b3c7410ace0c0a95ecf130c624f1a957c599280d4a6e2d484990c5e173283ac67f0add193632685329b4316443404d778efa13bc4bc89bd1065136e278862f0b521d4424c869328d23d94372894b12920f3448689791252487c28f85170ef2173413284db01da05743794d7589325de4a65473d867e1cf49d946878af21a1a6b7c6e3286d35a619f813d2919358607f85a29aaf19ac9894d4f8c864cca6a0c635243e39744114cf7af02252a658c5a92f0931563e587c32ed12f8e3d2874289ef1964061876d09ed2b363af940e959719a4b7089188bef55bc6bb92cb253635842d385f71ade2b2c316956f1aee36845f188371a821c04b6f963719ee355c21897e31ad117de6d08be30bee19e47a485911aad17deab78d77106e35043a78acb0c5a4a6c6b087e70bee208c83a83f318aa0cbc565956f1aee20dc6a0862d253635843f3848107520f041dc8cf7196261bc19d984b18a917deab78d770e9e2b3467b8d75106e3504565862d253635844d8890d255e61cc1928d4f0bee1ec283ad56f1aee2b2c31694a1196135d6ab78d7715964a6c6b08da117c6256ca01931d26a21c6c9918d698c8635a2566d56f1aee20dc6a0874f159618b494d8d610fce0ee4566880f0dc232c46ba8955135e208ca5083f320e935d6ab78d77106e3504565862d2536358485a921f18aa353c197863f0a8e35a49458d56959b2b2c316956f1aee1d3c94d8d610fce21244d9882307e6252c1e688371a820ee440784810dc20cbc65890b518a92b2e565956f25792b2e348956f1aee4a6c6b08acb159a59ac6ba963f0b3216842cf8d4f26aa18d440792af0dc21c044858d6f12aa487ab35d56f106a35da957d29b1ac215e42c885991aae353c95796b0ac7f55bc6bb87550eae1d3c6a78c551ade166419796038e021ec2ab7d3570cb6350441c98e51ae90a7e14f851e8de757b437954699eca566ca65537b8b32546a976c115013e065294dc655253635dc5658acd106e20d46a08d750fea1a442cf85a126aa56d44c292e78266176a971c7fb094e14d4ae1935ea5bf13a4b3552cb906a35d295ecd77106e350294dc301253635d27edc4ff318136867ed8da112e94abe24a8499061e35ba6d0cfdb0eba35d46d08d6125374f5c41c8d409b434a6c6b48fdb0ed2353c3b58c550ec635bc32d8cb1044e532c345895b0cca368294dd8cf1fb73f6c6bb508583024212944c5ad247318f43114fdb906e20d46a08d751fb661cc6a74fdba47235a43348fdb1ac220dc6a088351aea) (ReplayFast.packedGroup 6 0xd9c7b18fa520f6644c7b78f6904c25a3a817c17b32c921f611a902f10f9424e2f58f1aa11f1cec17f508982a25ffa436c8ab10d9420e2f58e64a0f71a6c34e907aa0fb133c8f4487d8d361a7c7c684e51caa12ac71a8509011e0384058887d10b141ee3d49296a0c70e2cca2504189a2229c02287db0f8e47bc2ed8f752bf23d8c13296bf1de24b441b3838b2d123da2817c2351da23e64807c5410d361a7c27399292ced3ca61ff88229e23169c2e64ed18c5a59aa72ac69b0d3e1394c95486b9e5221ac2f385e91e2d21ae84d85ef1e4115d6027811510d50916a9a80ae846b091476882350f8e1f6c2eb857521aa3c422bace550aea420a7c1c633181d3d3631786351831395611a869095d337146a9816f180515d62f58ae8846b3e0c11a8161210508d61228ed11f06069472a819b1e9a069c82082352c2a3b1c44680e90ae93fb602694bc91c304349e948a982aa0dbccb383b3115223827e1c15303f93a4e026995c95d341ec43fc69d0d3e63aa11ac29b054e0a947e18235201d21ae350869f00765e12122c24532e240ba264c09101d602ba122c03510fe21ac8078f8302b203bc122844932c63fb4264825b1d99224e3a89598898303bc868424590d6403c7c180ef02b209142368892848b21ac26082451d250c5604780ae848b3e0c435900f08da4a440ac84c1062a091443981210fb61cec39487c70d0a42242ef90830b8604a45748d9d15da040c41096b327a657e4820809905ae106a749cf83201e11b47498e55033e1a2a749c0ef20c657e47e18261061921aecbc831489830c541228ec71e9a130472a886b01d6418cb0944c190fe0c54afc8fc3099213041308265201e582c849487f809265ccca28fec89830c54260886bb2f2403a260cf8302b23d3401a80ef1d4221a42608f0b1d25130601a8f8302b203bc7a6803b062a04843ed87dd0d421a7c0268097005e047caf7908f037a11b4a124315806a13047f6804910d621fc807825b1f06056483e879932ee3a8445f846d0629418e34d86a105360a8ca958fc290ff3e0c43f8e932c1a3954047824509823fb4435804932ee3b1c01a815932d63f0c12c8ea1111e07f40e29063036a65bc0dc8f1124de3d32b06c87f1d2613047f6886b009265dc01a869b0d420b0c7e182592c1a06747a680951f0605640dc8ea110d2032ab06c6a10d360b0c7e184c11fda091444c887320820d64189829b32d20264b0659698e721ca4ba48533033e58367a68f83020e65b243fc24510e60134afc8fc31f06056443f803b012e4f4c081943d2082049e1ac8126a87b1ce439482c7035214ccaad487f806a13047f6886b2bf23f0c12c997700923e0c0ac8ea1111e39547e1825905d6418ca1e8431084e4e4a435d97d20f91306cbb907d098203cc073900f05ce3a4a260c4c1328a0e2c7888151070a418ccb980351d42508c45f888332ea65ec80744c1b28a0e14831838b1e221a6c350960d110621ac43f900f05ce3a4c0ea81f501a2395429f8543058641ec7e184c104ca424a43fc2612bf23f0a122c87f048a5836ca2838b070a0d9c78890632c1e07047c142459fda091478881512c1a00d402484c9109a65f4cb4907cb2fb03c47c15969848a3c44cbe84e132d2420acbec2451e221f3c3ee87d50d3a1f1c841848f32d317ac83d44c989921f3c3ee87d50d3a1f1c84184cf32d165decbe907c848b0914831997f201e09ec0b3997708e60f0acbfc24520c6059ccbb87310e760c1417e81e5029565f626c9082b2f703cc22b87990629091612287310e76107417d4245883a3fb4452888d0e761f7434e869f1062423ccbd84751f0641041f481592c1a65f4b059541048a424acbed07d01e215d2cbdc27b02ce65dc1e15979ac161502122d07b0d92091421685f6b2ef3fb4cbb815d210565decbb960d80c2096412d8fc3201e6454b06597786ce2294afc968f1f8565becb781bf1f0565d613d869d0d420954172838b05ce0d9c8318f111d260754b0759738092011c7f6838b1e215836820888d0aea3e0aa1ec0491f865834104943cb2e30ea4c87596f85d63a4acb6c159024d65ae11a829b015d65a6247907ab2cf09741b7823eb27b0c0cc9e82feb2cb05f49e959138e621cecc8999569d0b038c0778e84b28f00f4ca3596387726512cafd95f036e06e47394ebd9dfe043475e5961809a0144181593d8d3a1a841378254a8df64f402887310e76110ca37993d8fba64f2cafcef1039639eacaec03d0d421a7c04f810f005d656e19f99598506614a4dbd343136d53c6c8f94f0b2af1a74350995584e60952ca9c0e3329e032aca8d629329f408c44581fab2771cc439d84753275653604380890785652e13d87390fb61ca43e385390bb603ec9c550bb89a2133c85d594985460a12af5c69b0d3e57aaca3d91921a9651634e86a12b8d650e72a8e650b8a38a2c9ed93d2e39650613d9730abe357c4757593f88c611947b7593d831a063c9e94d418fd63502c90d921203564ee23782fab2733af4b048f3ab2631cec3ee9930ac171a6c34e84e92c1564de85a98152ded64d639487c7105206a441342358d361a8411a59339c9a4104288904a9a831d3c6a055a7ab4e50da776ce351ede0a8c7b14e779dda39dc0df8f30b2635acc1f7592f84c6099c7d6466f89e619bac96c26701de0c5ac95c52d0955))) (q (ReplayFast.packedGroup 6 0xdd4124412781e221d402186a1083e1a6c1618fcb0c6e0b9c7f98209009a00ec04b93d302061254a1e805f112e227443b81271e3621fc1244127a09600ec0a281271db121fe03083752ae921d620f85df0a81218e2ae86008c570cfc1ee46018d3a1a7cb5645df89d241ea2bac44b03fd107e07780f10fb61f747428f6f202e013404b803b27a6107c09b85752042067c0d2811e8aeb03bc02185750b7e406a2bacf6f1d0a0134316803b012e4f4c02184950fb61f1c2ba81310bbd15d60778f6f1d0a03c480b862d083e04dc026803b012e4f4c39887db0e761f742ba8601204e54ec0f58f3b023e0fc480482fb0e761a6c39481a3200e4e6c1e48fad05aa32ac6af8227189d18062f7887f202915d601d804d2a62646c2b096df204d107e026803b012e4f4c02184950f9e1f6c3ee87c71d7a3bfc09085752bde3cec3159027037a218cb25887110e6221444681ff10ea177c8108601181e05dc0a181e51a3a107c8044875835264fc8034863809a00ec04b93d31d7a048402184953241167644690d089f73b1c43999110161125e074964b29f659b2142c10703724e52124c2eb20cd08e674c90632bed08d6083953c8087010c8078234840f1374135948882fb09fca164145809e238205dc7ed3055010e0be823500821f6c34d869d0d3e1f1c05d84e72cee12ac2dc85db02661424af981451caa030473d84fb0e1e4db4027804d008601443c58eed0c6e08e48558fcf21363a7c7fc84cd006e150c10342399336424c84a414581761f6c34f82350d3659dc3e385db026204cc27384ab02fa1ce4394853920f6051411c901b02c20a1411a84e70e521a6c34f84ab0e7214e434e82490b3251c2142c4e720f6406c34e81491dfe30a42f59014849308d427387290d361a7c25587390a7241ec0be8f6f2cee04c428480410d4254bc017808d01623b1c4469003040908e605d823509ce1ca434d869f09561ce429c87db2cee1f1c2ed8131026608e40278149321e139c34d869d2d0251c211cc235008202ec273869b0d3e12ac3ed87c72cee176c09995f30e521ce429c8249028a05f483d8f6f0a121a747768c2904723f3c15180b710c2230c142903508ce0c32142c69b0d3a51c43c59166849341ec34d869d04ae64bc130825b0e1e3ecc2ce8fa8847308e41518ef70bd63f2211cd5f7050a02dc2678ec71e2e2234b00820503fa3d4423081bf1d2606647464145817608d427387290d361a7c25587390a721f6cb3b87c70bb604cc34e8e65028a38b46148f74828b08d4273907b1c8657cc71d826102fa05847b78863009e0514ca38e4d08c20a8443a414582fa058411a84e720f6390c7b7869d01f221f4a168e5b04fe012c2678e4901a7119c76640bb82fa08d402087db0f8e1a442728e552d46176c099813101a6013c05d8149028a037c07780e901163894721827b322d051611a80410d2239543ed87c709ca5a8c2ed81330262034c0a4836701761a7c350804f005e023434d84ab0a1205f434e814500ca058447a8e9f1cca57e41c5887d01623f3c7fc950d10ba0824bd04145846a010434887db0f8e1394b5185db026604c40698149009e051411c902f23b108e634f82350082013c34d84e5095614243ed87c72d46176c72a817d0f9e1cc439d87dd0d3a411c07c887d01163c8412b823904920e7c13d82fa84731a6c0da82392736218cb46804b1ea257f472d42398f9e1f741cf95f910c63a64b464145809e08d427296a3026204cc72a80410472587cc92814484731f3c3e38387101902ee11a869109ca5a8c3ed87c70bb604c434f86a10082034c027802f0d3612ac063994701764762069c2350d221394b5187db0f8e176c09881330d361a7c2558e5500821cec3508e73018e034c11c897d323254b2069c17d0d3a08d46148f211dda57dc72a8f9f046a3954431817d01c61a6c34f84e50956142402087310d3a1a84047969110ba2164750902304ae125c0288255005e022c06580ff01a606fcc9783851e0939ce34e82350d22139461496a30fb61f1c2ed813102663a5c7498e729d2f08d472a869d18523c847cf8e7302fa03a4019869d046a139461495f70d361a7c25585091caa0104350804d01f200bc045808d04ae3a5a7cfce651c5a3dd62f58e5a9edf03bc0748e429d2f3bb474b4f21a176426c26e90a89ddb05840a98f209d2f508c42688911d8e07f40588e2d036e38c2739ce9f1ce617ac74b4e99809601247f84e7b811201cc27d48f582c2057c81a4863806e00cc71d463781e23a6227dc0410fb61a6c394869f0f8e5a8c25585db09f604c49e9417d82fa08d473d8fa50a82395471a80330d361a7c27284ab0a125a8c2dc95eb1f3203e402687db0d3a1f1c83d8f6f01d63bb47c985db1d263cc4b09885d10c623d431b86011f3e15848658f89009657cc7b1826120fa3dd4820c27f27153bb634d86a1053647747764fa58a821a6c34f84e709561424b3b85b920de3e3402687cf0e621ca434e87c71f26202c26c94710f161ebc07b994b2ab214c40a78e350bf603b4a42487d8aba432a0bec23510fa1a7429f90cb1f12150c7c6869b0d3e139425585091caa38d4b48885d2d4657ac3ed87c70bb6395427296a32bd601047c9817d0bd63bc20bec1310266229c71a80e10066031c34d86a1009e64649e990472c2205f4b0f82392082) (q (ReplayFast.packedGroup 6 0x272c5958575172612643f8865b105629cc1f98413265a2b444ad833d0506108c5934a6185061cf226dc7eb09b528ae3f294aa827738dc09d807900ee01ec03e8a9516b22d843498b7716d22c6c5158b7d16de01b441b875f294e2c641928a611abe2b04216986f326e0a0c47686e12d321ec42c88b349abf10d460dc40d08f92df65bb89cb16d12dde03c807700f601f441a883916de4d5ca53413b80f201dc03d807d1c6e2ddc5b78b7d16d220e409d94a696fb38dc5bb89cb16dd2dde71b807900ee01ec03e8835106e2da478e94a696b301042ba830f16de20d45b44b5394f60fccb528ad707f60fd452186a516192d1e0208b97061e2e9a5a0c03f0082241c18786c50ece28f2563cac717262d0421a8325300a1bec17f855d0f612cee023908896271ff455bc6fb100d241e4838a3094b7120c50f464b8ed200ec02084f90c9614ea502c65b1409281e01d803f00824a0496490e308e64a9a502c03d0076105c0d949ff807a00fc020928d230127e621196f68c4716b431e867d0c4527ce33494aa93db104c2068b0c93c30a4c9f6834304a62004b7885e09317428c996497d8d264d8a152c2a524f9241e58d8b9291eb102c35241d383a6072c8e448e1a26e073c87d4889a43244ac8de4885aba2183243fd25f2efe45da31bc7f126d1130e20a86a488971d3c3ab8a30883f1d5ccac4245811e038412281f4858718dc225841f0586022c261887f0cd22d6243fc2c31c6e022a34fc69327d622c47cd44c381b6111400c86650d023f6c2bc84c32ac6094c37096f105f20a041448293060a1ea419b9347158229845158b69067a0fec3ba874d0f36616cbef898a8c6f112c161808b0cd218dc339869e8c9b296c3368a628adb196478c444b883e0b0c045844b0ada21fc334803b00825e1c339864d167521fe3348673163e3684589456d8586022c20f844b0ada111400c866510fe2c8c3348673163e2c4c7ed80db0986558c12986e12de20be4140828905260c1452c8a2510ea2ada43fc2c3011621fc334803b008219cc59d8b4d09f218fc29d8769106a2d4a43fd73d083d21d685a83fb306515b6161808b0896107c33286732d56006401f80410fe61b14396876531822c4a2b3c7650acd112e20f82c30116006433296552cb2112c2b6887509fe5aacc6048758aea005c00c80410ce62d4c41a830f320115b62b686690c6f19cc59d456d8cca5aac00c98c10e5a159e3f997ca8897107c22282c30116006402086650896130c2b6856701b619a45bb8b7d1de612643878b830dc64b622b6c6650586022c20f844b0032130c7ed85678586022c20f844b0032130c28484450076010433985a7168e2d0424c87eb0ace2d342d1870f0dc64bd487692f30a26179c9b345678ce62d0424c8b1b144e00fc0208a5b044e20c4941444b888a006433288012ac61e1c98882532dfe159c06d96f1281a0be414487a9066e32bc1dc8f2a883f0b0c04586652cb2107c33b88850f1213fc44489f9028e169c43a89ed0c6e281424c856d089627622b6ca050032010433284c3140e15b42c88a0d0e1e21fa225c69308962004ab182530dc2487c4ad885706720cf41d3843f13c118de3c486372d56281a31bc5751426006436384c30ada164431b488989fe199494448858ce627ca364c33d0fde18d43aa86c890ff1b8c97985ef240121d601d804131f5218e24c932c8d930ff4a2283d68d4b0c64b75469f966a18f47c24637906a28322bac7f73185120e20c82890ed6585a225c7ef13b1107e161808b0cd219dc4ff43c980a201343a0873506050b0e33282c3062611140fb86730cd2060459e43598eba190483443138cee19cc4fa42c380a6014402686650f124d1427f91e30606111433b8669140105d607c8174849309cc27186d50e1d07e626f98b2831b06341a5971c82eb13842ae85a2828b15749e54127835a06bc16880c481b306dc0a995fa80bf00ec350869f1fd9015600880551f263bc400885eb1f11015634e869f2cea1502008c0e901c6017c72f8e25002238b443190831cb50046074805f083e397c2ef8e6d01c638941738e3f10c6396c3648055009a588c008405580861a6c34e803f00aa2e3a008c05f01d2107c0718e2505ce38fc72f85df1cda218c72d86c90e761f7434e8e31002239341f785f707920bac72740558d4a38ea008c011007a051402f80e9083e038c71282e71c7e397c2ef8e6d10c6396c36480430d361a74c8a8e3b0d4a01540f28471183607e46d340559c621a6c34e8e4f0376036460d401181d2017c718841f01c638941738e3f1cbe177c73688631cb61b2402680430e761f7434d869d0356645471d86a500222e3c17593d31c9e0fc40dd85f71836050c2168d2a8023017c074841f01c638941738e3f1c7608240218e5f0bbe39b43528e29020e218c72d86c90906015401c869b0d3a02341758e4f037600444208c1b120e22240f3963d02ea199c734405f883e03c406f8043092a1a6c350803b058621d431b943d1f96013404b82e720963fcc09382491ea6017c0a282eb1db2419c1ac844b03764e5a124c6a10d360b0c7e58043092a1ce439495d71db20c4c14d96370189017e07888751e36107c0218637092a50f48258f53036e017c49e888b05d615d4833405f81e221d420f8637009a00ec04b93d302060b9c7f9805f027e) (ReplayFast.packedGroup 6 0xe4078815f109927660e381fc93ab00cc0708844936f157406e4997974a1dac51d43118d960c442a549078026475c3d4930a91eb1fd42ed489b81d259b2414c4ef0eee152a3c6d625286d1a961d4880e846b0fec141833d044e1fb43a989b1135e26a41e688b711964d0c99682ab2d820d741b183db09ae099c0ad82348d3f119c0dc93928c9b1ffc1a7417982f25852325c01326be4efa308c7872e762674b8345758eb61c04b26456d8026013c4cb45678fce18c49e3973489871b843cd4483838a07548db413b8b56184203ed6f7044e26da03dc7ed29a101e633280779eca201c4a586e12d6101b63a9869e80830cf4ace403f8f02164433d95a480771fc49c640198fe220a200bc77f300900563f3866d2579004e00b856d002a004c50f88351479004e00a8019080e005c2b68509002604ec03c807700f601f401f8b830ace16a43188693152a089ca5089af1352232c4be940313fe0cf45508ad105865f549f64019802e15b400a883514e5005e00a813b0032005c41a8041007a00ec203806d14e500ee09d80150032005c020803d07e6120c3528f65129200ec41a85a90aea285c225c33b12f901b609d80150032005c020803d07e6120c35283251136101c6af8a4a8083005409d8019002e00ec41a87e716562c6c5128a590676101cc65403b802e006400a813b106a00ec5458aa1148e00f458d8407143100ee00b8019002a120c09d803b007a3c74595403d8c621f9c3aa93c71ec900ee24183b9087200541f986a52d4a11e444d832515a1005e00a8013002e20d45c14019802a20d403d807900ee01f41618013027600543f3848300322e0c5958aa131a219c43368755141a2d34c4a985b147a2b040bf8ad0803301ec03c807700fa0b0c33280151032120c09d80410f062c6c187832500da112c39680170b5218c4338866d0076006454797bf13b900ee00a881900da1cb458d89d52f7e289a00cc72f027600543f384831582006419d94a1135e25f4a4f8ac7171d00665258013090610d4ae6864d01b6276200bc015163601041878013027601e403b807b00fa2c7c5168dbb0c6a126454a8a628027005441a8015090604ec01e803b0986510432181ad036605b40c083f3002629cc51e8ad1141a0cf4141842f07b61b249a198110acd004e241803d0076190c0d68181002a206403b8013002e006403d807d0f060c94036989b0e5e0374ae682fd097e10e4c0282548c0f126431a8a948b7b1fcc361457596821fcc48345678aea2e4c2b38b2a8aeb005440c8041061e01b43af8b22807f20d400ac483002a51043c68b89027616a4241801511ea1e345218a7b0aea2e5c11387ef086a112401e803f008227b4bd392332d4a4fcc509816d15520ce4c22843122fe171c94145758276120c00a878d14f61fbc224803f00821fcc36186f9174215d45c485a913da5e9cb5293f314262aa419c8671297115d62419441002b00543c68ad6802b00543c68aa90906130c521828314f60cf409d87ef16a60ee421c85750fe631545cb8ba108fe169ca4f8305116a3e6a2bad1970905005650f80150c0e15d452195ad147915d609d85750fd61a4c01e803f0506192c53d83fb044e1cf452885bd22f9192e09d803f00821fc441491230ed229cc59583fb044e12649404575968e15d43f891231725181e00a8a1f0906181c20b8b468c0f0fcc09d8a5b174e01b43af8b2f0932294200aca1f002a181c3a3874d1461005650f83670906005400b834d0c964d5c521464b867e10b4241813b007e010432583a90f1a29ec3f783fb2dee281c47688eb116e232c558835f172e16f43f986c30df2527c5d0478d940a120a325c2830eea1e2c216813b0c9615d43f8882910561da45428833137a26e499796f714d229643c6864f14c52a162ba807b00fa199454287fd0e1e203a542c7f110521ca4409813b0b72005400c87e1132a16da325c33f085a04ec01f804114f61fbc1fd96f711da23ac45b8ab1172e1fcc36186f92f6e2e82303c3f30eea10b450f833f027600fc020864b14620a0cb7788ed11d6512c4e088330cca296c5cb8a7b0fe61b0c36286f90fde1cb45d0949f0c0e1694bf48b8894b7105c2414a31948615d4518464b87e6296c542864b2d5e290a325c13b0fd61a4c21682832dde1cf447685a9116e2ac453d864b14c52ac614199370f2e3e6a542c42d14b2289414196ef326e1e5c47688b71f35296e1f984830276126420b8a51948629ecb7798152659287e261848293ff1fbc19d88570b7a0d8a241c483143e296c2418a1f13fe5abc56f49ff8906287c2ba8af7027612645868ab1150a2bc4528862d13fd2c3650f8b078fe20fcc9c64af18276120c50f857515ee126403c8077007e010403d807d05862944113928f28d2193c5784ab189062c1c55882830276287c2ba8af70fd61a4c2d3873c960f04ec2418a1f0aea2bdc24c803f0082294411384132501287e241813b00822c345838b1b061e01b450f8af70ebe2b7c31a8499152a2942560c42d07fe656a54ad4a11cba4cb2241c13b106e20e42418ba7168e2c6c0368a430ebe2cbc24c8a951712190c53d89ff844e27fa54ac83710722e9c036875f165e2c6c521813b168e1fac349807900ee01ec03e85a914f6089c2009469058654a45544483ad5e20e44e58a95090628f254ac13b1072)))) (q (q (ReplayFast.packedGroup 6 0xe43f686ae8b1700cc01c84f10b06147c48588cb12aa151c2fb8a6d067a04ec5cf8037006a1edc2d486af06c62d8c5c683f310bd160e09d8b9f0e8a1d443ac8b8d146a1fdcb13454782762e7c2a390f5051a104c0198039006a160c59280c30cc6573c86790e91f8a54b22c1c13b173e151c87a8b63082600cc01b8aa126b22e322a3c13b173e104c0198039146a29b42a38b630b521fbcbc9892b079a24349968b8d0fee4c8459284f10eb2147a2a3c13b173e00cc01c866128ba19744c88745164a2e34278851f2b2e4cb215cc5a92f2504ee09d8835173504ee15c85830b160ae4410854702762d144a198731649250e01980392e95151e2c585471215160e57e840314d90ae62c582b9140a160c0198037128628d415882830bee61cc592863328822dea502c8b50a8f25542a3494382762d144e687610b9a2e345c78963121e609401980390af216648218b248b9b0cbc2ba870104621ec472d83c1101d162e3a787570eaa2e3451a8b250e0261b41978583906e2bf215cc2b913620f342a3cb8f171a1d6c38088370a922bf215cc8230fd229b209dc033007220d45cd82b9164a1d5409d8b7b0c6613c428f890b12aa2e3c5c685338eb61c042c1413b82764d1c5b1413b85722c943aa813b006e00e401a87e71cca208c4d78929119617343df836314d90ae641a8b9b0b160ae45bd85330eae546c51a45338a8e2d8c3f38533007204ec01a8823135e24a4788454785724d1c5bd4533906a2e6c3c0803900860ae45bd88150b161d7c27a862d1cca5d3c2998b63185259242d685712c6a281478d42b9857228d43ab894316c604ec41a8b9b006600dc01c941b0a8e1b8418282a9116a2554355958717190ae627a813b106a2e6c3c08039008600cc01b854703be5aec15a82b9056e43624a1c13b106a2e6c3f386310b525e4c49489af17262e34380941a827720d45cd87810072010c78c8b7b02762d8c4a18a351e422c949f88f2a9e431f9c31885a92f2624ac486803300721d54a77494382762d8c3f38f1916f618c42d49793125622dc4868835173600e40218033006e1d5c1ff94ef0bee2c9440b85472d760c1414082ac82773c844a18b250eaa00cc79480391e322dec278851f1212500c41a8b9b02763cae2fb83fd14d92e3e01b8039152b1f94357413b8ec2273401c8043171e482c0b6813a928720d45cd858b09ea3ca401c89430cbe4efc5c68a35152a29b2794cf1916f618cc59296fb1e4328d42038a6c9ccb18b440a88351736273431a8b250ebe399278ccf211e3228d2790c835173600e4021937d0ec217dc1fc8afd065e3c6e41a8e9b17353c661f989cd07fe39742fb4f179e2e100c1fc8ca69e2f34dc1fe8cb6878f03ac12d83c709913c2e980851121dd004e009946e9e0b004cb594eff802664c2779c01332093b6600993489d7b004c9714e9f8026636a417c013105d3a6600994c69d2f004cc2b4e93802656e24cfc013133d3a3e009976e9d1b004cb6243e580260f92742c0132f2d39ee009970c8327004c0c94e7380265ca2736c013249d39a6009935e9ccb004c9604e5f80265c3a72ec0132b81396e009947a9cab004cb764e4f802651520c4c0130311392600991d69c6f004cada461580261852718c0132721269600989a49c5b004c80e4e298026414a194c0130651266600989989c4b004ca294dbb80264c52199c013066526d600989b48a03004c2804da180264f626bac01327ed2f5e00993d2974f004c9bb4ba180264db2017c013005d022e009808a972f004c9aa4b938fca486a5c7c0130fb20d2c1a4828d298d2e269dd8b83a7aa61ea5bec75718b52dde34987ed06763c025b7c7db0fa21f5c3e4984095af1d8456b457386ea15ca34fc15f0d3d05e6074817896d3039418644fb81d213ea06cc10b01b12b063ab8ac096c303a47e14b59809641f2454c25d1151212e1fb884a91df199c4774b5387fa63a25a6c7512f5123060af88c0968f1f9cab7429f8e2e0a7a5a0c7e725792cd63f398c881771d4c05d48298afa20a2597c81717ad21d6141887496570fec7b54b2788ce64b21aec7e906b92c8e3ab8f288db71cd436d4b1f8efa5ad20c7c18f2c412c6e3f5929a8bf31dec2fc4aa18ea235d2518caa12c7107260e48a30936f03e44db49e1887e278258cc2592d1d2c360718f0a83eb03840fa4af78c866362578c169101d2b7e3f598d495af1e0cbe34ad1867a62d2563c7ed1d1d2ac639697f295530604bc14aa18f925642547c4872a052a2e3a59788950b1ad453dc6d5091d29ce07e974905660cdc04d95bc94d3144444d45b1863258fa05ec013094e16c49fb93d9017a14ea14cc0130fea4de414c817f29a60a5c9fb4a63874e0e7c08c971894b7004c0c586152e4d296639187210b521eecc0e4a5183724432525c7270e5a15c2523c783304a0c943978e44948707140ea91c2947b13bc2bf80c90a9928c6026804f038a07048874a2d80a6013493491370a86499a513d09722f613843444a258b124f842b796cb2ad1287e7b2959b243d28662c5875f09ea14cc24a8043281d285e9b287fd0df6576c7d090ac8ae7096c2b94a1382be3e541d980032a6e236a506c16103f9281e00992de940b03dc06e84f52c650a1607182848763056c1aa83b093ff09c40b48219078648cc1a649ed84ee56c4b7949dd89a6) (q (ReplayFast.packedGroup 6 0x2dd433d8895086516063f38f21062e18c441a8b2112522e44c1a89af294228ba219ca030ffe0ee440587cb14ce2d7c01b80350b4e43c456287cd086616044ce83a123b2461244ac7ff0772202c3e5880f16ca4394724868e8d9f1994365c68f0b2220d45c8465d800604ec36786730972225454d877911862dd436589bb0cba248e3f48a668d97272441994af085a280c02c8ac48cbb1de401b803511964ef436586e1101e0ea432e8a669187225454d8a670fd20cec2d5949f2c9e26ecc3d46e78b521b9c78948958ce612e41dc87ff15022d7c3f38779101e1b8453386cb12d24f7c4648f130b162dd4a7e8ac48fef00dc01a9361101e0ea452b87e90cb91b3e41a86cf0106273a367c83502761fcc29f87f70dc21c1c38084c50d9e465c54f46cfa86e4ef44dd987b12de51344b493df0ce612e43bc80390d9e2e042d584f326265ec44d1854b1652266c5b384a724b51fde41a813b0ce61fcc1e59843153e29c43f4833b0fee2e042d5885fac9e0dca3fbc33b006e00d4367987b1376232c35283608d9f10c42168a0b00b22b3a1b9c5ab0ce612e4c3d8b892fc626ec40d8933293e0dcc2fa46af8406188e4ab889481071c04c214059886e39ca001c0830276000c02c8751171e258c48780330072188c27789431da2146a311c7e50ea22e3c4b1892d06d6243c2f6862315262a5c9a38a8c8c471f943a88b8f12c624b41b5813b121e17b44ad931d0d461abc59c8b330c7a16b43bc87f50bae188c94295848c474a24311866526a227c2357c7e50ea22e3c4b1892d06d6243c2f6895b263a1a5401980390d5e2d5c3bc86cf0a3215e434089f70ec719dc9a846cf938e18b499985a51c9e215c19f8abe8d5f1d445c78963121e17b44ad931d268e1de4357862d0d16199433f935113f91abe3a88b8f12c6243c2f68955135e256c98e87e5006600e428c88230af220d41f98b8130c61a3ca4689fc8bdb00cc01c84f10c66147a1b5c039006a0daa02cc0030fca1d445c78963125a2594468895b12ce00e401a805906d718d478840598ffe0ee454087e50ef20ee44078a5f0dc2162c3668abf047a1f32001d35700062a9c02c87ed14f101663a88039006e1abc4b288d106d6256c4b3931d101e1b842f68b6d0ef221bc2028059097220cc5a88669268e2e1a2f6c751007200dc357895b12ce2594468836b101e1b8443784050ef2258c496931d007200d402c88330bce17b42e5436b806e00d41d4865d14f1000e9ab803707721ffc5408b6d2996256c4b2896711a21de41dc93570872000c9c386cc810704ec9ab8083165a61cc5d287470a8e256c4b2896711a21dcc1b58aa70872000a1b5d873174a1b8c3a3854712b6259c437877312ca234498e83cd0ef21a5402c883314f21fb419d85ed115d016601b803506e20dac53c87ed06c1000e11e84490006016402d8037006a0d9c1dc823f2a4e29e445183390fda236c1d983608cbb0cec1b0463787820efc23cce690d210c5e31882b881071d3c5c78955135e256c98e813b010627143bc8317163a11e41f98b930c5a18dc419922913d610bc7278ab48c6f199434544798ef21d3c5c7895b263a20d4594832530c627ac33b8478862f1de43a78b8f12b64c7418b83f30c6e20d45944637864a618c4f5867108f34d444198a89083a0ee423c43178e9e2e3c4aa89af12b64c745c9862d0c6220d458b8b29299e0c943458d5f1512199455a842d1065020e3a78b8f12aa26bc4b288bb12b64d0c09d98730ec61b8c32e808317020c5c3fb8b92862f61cc31b4083b0e619744898967263a112409d80830c6e0c5a041d87312ce4c7409d84b30d9e08f4041947d1695020e31f853f30f6289c26284c7083a19f404180272e5d0c5e31f877900ae017402d8033006e58ec5a593bb30f612e4339823d083a0be406385510a9e1c8c2bc85870562248c51d88c30eda0c5cbe292a9059649e23b1d8730e9e2e3c4aa89af12ca22ec4ad934312ce20d443784b30cba18dc5c9876317021fde3188b672932533c51d8d5f153e5bbc5674763ac7650dc5a546378c6e526451d465d806600dc182831914760aa431bc40714e1162e01b803507fa60c22c1ca67167e0cf4b85978e8a8f00dc01c86e30d5504ee09d8b9f0a8e2dec32785830c6e2bf22c1ca6d0b1627342a38b7b02762e7c41785f70c9e0fd42c198211469162e4e6854716f604ec5cf882f0bee0fcc20c8a6d146a160e19e8033006e00d44fc88ed11d622dc46582a908d20d6a2a3c13b173e151c2c18b630c5e5abc59245838a8e18b409d8b9f2a3a29b42a3862d02762e7c2c187ed0b15160e1f9813b173e00dc01a858306c60cf420985f68b07151c316813b173e23341e685830b174ca45c6458382762e7c01c932d083228d22a3c13b173e00dc01c80350a8e17dc536833d0b062c942c58b8d0fda1d8c5b190f50cba28d41f9982926591d8e536858b171a1fb409d8b9f0b062c9433187690a8e17dc19e8037006a16a4bc9892f11a20d8c1f9882c8b1704ec5cf8583164a198c2a385f714da0cf401b803513220fcc2c584a716c616a43f797932f160d8a2c5c033007200d487481a32331160e2a385f714da0cf409d8b9f006600e427885830a3e242c4aa89291196162c3db8b8d0ec61fdc3f793af16c51fde09d8b9f006e00d4bc9836316c60fcca2e47b7806e) (ReplayFast.packedGroup 6 0x129c9b087652b0e570c2ec8707139e04cc04580c11d790dae07e85a2857313942d142ad855a1fd401f80030276195415c934727ba432c41a86550b5a23d4099977523b24d1c01b883713862b8c4f28b0509720c2477983af101e1ffc1e18a8304ee04f48e9436184ee0f0a184c5a10d210ae641b8aee855b04ec001803f061220dc4e18ae715de1f9c5278361155e2bdc72e8ae307e60ab415c8adc86c31f9c01c80350b16233c4968f10861304ec34a8821106e2b9c57787e70c6a2b742d382b9155e293c2c5833d27310ae6bb289e5138600dc01a8af70c2e2b8c5278a5b0ef612e433a841d106626ec46598f927110ab63aa894327a2208a107c7e70c620ae499f9416807f000c09d803f041e0ab499e8a1c855b25d43ae8839132d083e01980371396083c1568b0515ce1d3432990dd26520fcc57a843312ca22ec158828308262aba156cb071396083c1568759006600dc94a883916ce2e4486e830912ca22ec158828308262b3a184c039265a29c2156d6af006600dc58b8b29160e194c18482a9265222d459089550865083e4e596af041e0ab45948309160e5abc019803700720aa445a895507964a5459042ad806600dc01c8759055a18bca77890b122224a445d82b90fde00ec1f982a9061229c2156c03b006600dc1f982ad06c2532c4b288bb05520c245c089cf105e2b3a1b0c65b265220e45c842ad87e61d64019803705060ac445a88b1117225549a1890f29964a545ba8b910c820dac2c1420f93965abc3f88033006e270c5828add0e9a083c5778641265220ac57a83f32996259445d882f05620a0c557420f8e9a00cc01c862f29de242c49482b90fde293a02ec4272fc500fe0018b0b0276083c01f8b6d06c2290402e8b0b006e00d42998b950ea60ab455387ff150229e41d487ed0f6e1004ba042ad8a662e549a38b870b560ab44dc8b7714f10d865858361041d10ce3a3854686c320e4c448ba4807f2c2c01f89bd079a0d8402e43cb8fd6560a1b0c037007214cc3c08b950fd6532c3569769165900fe2d38b0b0d2a00dc01c8035055a2a9c3ff8839174a14cc5ca8a790fd60d8437086ad12b6258c4b38857125a21bc19e8f110b9612cc56a862d0bce00fc50c8b8728d22cb21b0c033006e14cca0d8807172a2cb43e48aa1096d0ab63bc8b0b084e1d8c41c883314222e9433485910d022e1a107cb0b02762d4410782ad07962a9c1b08b950dc62e945858361172a00e41e789bd2bb60f34520932d14f10d8625c877b06c22db49b08b2d09de19cc1e789bd121a18841b5854b174a15e43ad984886c30d841e7c42730f50d864dd88cb14f200dc01a83ab06761fbc1b043cb96a204ec58582ad041e1ffc54c8a790ffe00dc01a8b950dc61fb45d283af101e2db41d483cb318e2cb4a65896511a20d94226987a87972db45ca8037007226f41e694cb265a2cb427b8a4086d700cc01c84ef0e9615f428d42ad82762c2c5a8805d055a2e547d087ff154e50dc2138b82855b1e34156420f841e2e543708b5102761e3437082ad806e00e435586ad0e8e1d443f58ba5165a2db42cc9428841f1c0402ec8391749016e3bc84b90ce6268a02bc677027a49d43b1400382764d5c1b58003172a1de43f982ad0796203c55383a914f20cec219813b26ae0dac0018b95055a203c1e083bf0fe60f2c3bc89d11422083c1ad8b51097210f402b8b971c620354ae682f926ca593202bca11172a000402b805d00b600e496d8b2d079e1a3c348867d0c5a2e1c4bf88ef1296032c48688691516241437a43cf806600e427284e10d86439c99d9673004a42721adc67f28e61b2c347420f8fe60ab4407835b25b62cb41e78b510cfe083a1e7c779097219cc27783110afa610c5d242ad8ef21fcc01980370dc21c1c3808ba506b6202c4c287d30ffe2a9c1568a11079e2d44a1b89691166623c21e8305063211ec52083f305510f3e01980390cfe1a2c347862d0af2162459685190e96243c1e742ad8ef200cc01b8763137a22dca24943716a21974182831914821d3415482ad07e64fcc1418ad48cbb11fc240843507e62b54a1084b79a9e2e1a1adc77913a20ea41dc83c1172e29e4553833b06b62844219c431027a29ac3b1435b8676274401b803528e62d44a1b8969119238c41ad83f32df10f3e4c9879b060a623a1b5c00302761a5432e84330fe60f3c25b85330d0e20d48cb8b81153e4d1ca088b67067e1f9c2d38857124e51f41b58b288d9716345cb46878cd20f3a25bc4b70cd22ce225bc66528f10f3e09d80030cba10cc1e7883501062d2a1e7c13b000619742198533096e0f3c41a87e716523c8431a8b810cf61a1c494836a8d0f1d5448586872f290f3e3f3853302761de434a883528fa2e042d483170c62249c4949403263a215c4d793232f5a20cc19c871502da0f3c20e88232dc22b3a25bc13b000619742198533096e20d45b344b78a664d1c9f484b7106a2e0225bc5ab096e1d5498993ad0bd912dea6786951512295c3f4833b10ae231c41a87f70e022ca2219cb3f12461de4367869508662a6c3658b5f0f9a26e49ef934716ea12dc33f8a030b5652e419d8a66896f4d1c5ba9313096e2c82365c6950ef21b3c2198a9b0fce1f344dd8929062e2dd433d86ca8f9b20d49a88b91140616062c8891c88671ffc1dc8a8116be1f9c4e48a670b02))) (q (ReplayFast.packedGroup 6 0x6dc88141d383ae074c0db81bd221d075e0eb81d311c1075e88891a303ae4882007d04d0b8a0024007849a8a1f15e42878f0b25dd143e289850f21cd2866393872f05f92846122854c8ebf12d42a5449f893e00ba226c7fd089918ae0b7862a8e6716ac306471185121a6c3b3874289ef18c43f384f70e6621244d989bf10461c44c7347338ce213dc2d486310fce182c38a871b104619764d4931d31cd13de32e87e70ce2632c19c8835085e10c420e803d0c6216e40da8a19142226c44d483cd28064a2ca66816d09ee53d467644f78f064fb469b8d3f1a721d7c399865909ee50bc3708c4b092a5dea508c8231726284250cc631015636a46a193ed172605b49d4465d8fce19c4c658339106a10bc218841d007a16e40da85fd0d361fcc50c80ab1b0a350c3ff94d30eca4fb404f88170bc2046c248865d047a2cbcb968d9094331fcc2188671007a18c42d485750e02087caed8a190eae505c4d889a9116e500c3058723100e0aac3ff830530da33f250cd8c718b528463a288191b02519c6d48599063a5062505c213046515c63e587df0bad056e39c87310ae100360ad83550019281635b96c32c89280e02381bf08da58b24fec0ff0f5213a42d149f784220ba402884e70d6e42b415a8da12ca127c62d684ff247127ae3c3973a83a706e40e949e5a226484c0df91a493a71a4c19e973f109527461138f9b13a6532a312c6410c49273e2d394a8939b5adc96749c98cd23d92466d8e11199271e19e88572749086610c8254938b126403d49c3826e180c0db81bf223d26b699896ee9347191c9d8872d2a7d266e64c833f194d265e07b808a9327264c86680f12191264e07680e922e5264635b959493171254ac780431da525be02780510739259e259947692cb0144139808a8aef07e4bf584b080fb0cf41fd807c854f164c2c6808a854b1cb4393804d00a615da150c2a505420a9c87042a5854a437a488c3fb1221258e3f586a8928b31042168c4e80f701ec4a2932c92871cbc3939960925f1d4c9d2492ba7ae36fa488c33d326e5bdc37088ed11d6203c1e688cb0752262a468d1b3037e4482467ccef0676329a454ccad067633ca104c2091151230e1798ff50e85202624a85a50bad0166497880918a610d402c48099186202463148c391863234495880990122edc21e80589013233c40489cb19192026488883718c6233c0da8059101210e462148099466016420e88d118fe1fd432a86910b3e16844048e370b5a4b9a461c9cb118520c6321818b1b760fc202cc831191a016449788351e3a322a497c831191a24ae41b8c62924f140c282802e923b1eec4a4405980b2233e6458835191a20c6467935718c501664678c63188628ccc0b8c8d123a10b4418843118a62edc493987300b2618c63f8c71190a0fcc01e491d919e318ca368c43119e318c48e8c5314660efc1e08c351cb60cec49588cf18c6605c646892718fe1f9c519840d1cba32147a498ca9257233c63183f327c9249e519940b124716842cf8b97101e1ea423f491d9886233c6319817191a28cc48888d118fe195434883090b3e2e5c71b8a81026655aa468d817191a2344332986731a631c2488c3fd186923463f3833f3196321446889b910661c74388987330a618d463848d18fce0cfc99794dd2fb24f1431686350b4a05b499c8c70919f20dc41c8c8d1396322a464c5ab0be9034e13380d2918720e464548bb867a0fd41ea48b98fc2175c24a8042916b562c4a548b380fe0f0a212c425067616ac09e8f0111a653aa425c6e3216920be33d8e7a901319543fbc68b0d221f362c88682813f1e1c149843f04a64fb44f09187013e0c0a193c595064e035c52587ae8533110414c47b789aa12723c6c4450e82140412696f08f0b035c18d98768ebb30cc1ff8cac8deb0cf44be46d38dc208f420242ad855a2d9225ec25309791b3e3678d950c6635f2367c6310c6a35fa365c80118511ab622a95a28d570a8cb0a40d981d203622b9c4550ae65722343c52d0951161e3cc80f30b0d1a0634a84b91359144638d8719303d126eb37851109351836338860c8cbb20dc41a8dac8bdb1a6c3f987e08a8b1d9cb2640d18a8a03422e5c0e1211607d22c5c1f12a3207ba25ec7852dba12f406d844506060a541488e8f005e050c9634583852610d417f454790a626e228cc43508f512de3fe86f90fe62022226c7f1156d10ce3fe86fd075d0fae1dc83ea880310f423d43eb887611ea1e5c77910650cce31884f30ace5d5438b96e2862f592406242ada1ca0cca107c6d326c904ee3f6822710962cac56884552e2e231a01fc7010f55000e09d8695000600fc156883708662b741e58ae70fce18c42d48317124e24a4a01931d135e5ec442b8ae306725bec50e87790cd224641078b23106605b41f98aaf083a0faa1e5c837086604ec52787e90fea2b7434a8037006a16ac1e58af50802256c4b2896710ae234419d8a830ffe2a0440383a90dc20d94a1b840715c65bec50e43cb906a0f2a219c837027610cc4858909280611341f98a4f0fd20ff42038aaf143a0a3425b8a83276a355c4f244b7867616aca4f444d886624344d886330eaa208c3f48a4e88671d542f64401806e00e43a78a9485df0bbc40743cb8caa0f2c59489c5061e15d43808fa10612203c252941304ee4e2a1e5c6550fe6) (q (ReplayFast.packedGroup 6 0xb343888986993b416c8ca48a9993a22a278dc8350155075678d81d524ad41ee407880b0fe6564a231c76708c541be21693a2a0cf2e5c24050638ffe5a7282dd1930b7e170c8c8505389ba1344981504782ae058c8dc504382be054c8ef503d82a607ea29dc7d10bad127e3b68b4b280a14ec147828b093d086e10d87e0a06b1e24388502f8b5a23d2813c7fd0db54056055842d2029408662b840719654076129839ca02b10c45f240cd81c603325bac0fd16e9403e0aa91c499af1f9c3f287e919ad40261dc880ea00f08f49925003852610d4b504fed8f0631c27edc3ff080e32aa739c7571ce50ede217843119f5040605f8100876b0edc1da808a985b0ff41ff8c2c9f931a4c19e973f26593f0e02c849918b53ece8e392650bd649aa7d6c33d07ea5f627d2c42317c93e7e09a8e2c9f2b5fe4ab04f8999060fdc6b24f8597ce0fd45e44f838fea4f72788d32b1e213dd67798806986b30d49204f6f851600ba7b5c7f525e13d4e40a93f49ea303f418b4f4d89e6251c3134f498ffe3e82593c16d07b91ac659380ef0d613cae26884d725dd3ca63c192ad0f593c868d39115037e485278dcf1b038206fc8a84f1ba3ee07148864f199b3636a424c8d84806300c492c4f13832a074a785c04d00a615ba770c4ed0c150f8e1a583e31d313b5e41b8c149da710b46834ed1938611a42368ee095772aec952846b24813a9e41b8bec9d1b20dc6ca4e77885e3512199c33d0665035606a94d89acf20dc6cd4c9d867e0cf464e4cad9a9631446b3860719592ffe01e8bf917fe1d3c5a04e738e9e016203ec75300f908d64d8823531c139963be88f12ded39566b5842d1a4d38a66bc842d1a69368619e8b8e99e71f2cc934c5385c20bb43a14aafa31a314c90681bf22c123460eb912f2382072c90e41d783ae44740df91ae83af06e40db910683a7074c0eb88d103862aba59fce8f0741276607189d894c71f7c5314ad7804a2b5a4ffd14b257d18ae2148b3e816f03ac05b41d382da074a162c42d0c55039e3d282c481a3039c06843278f060c9a088c11113fd16c620a85b093ab01144ea43b184c60ec25b4c25b16d133b60ec92ec96cf1cc45b34a5f82b2297a502c27914091a1e272868699630964b4a4c8d84ee08ca2a2c7090a89322e3a88cb0990b170cbed4adf8ea22b7a0c9c43f03250c463bd831098ff1fa4a804c71902a3a32631c7411ca9120e8a0848321fa07048924c538386071c88644fb809613ea625d81b1d19310e07180ef228930d6925845b24a12a0e3938a8297fb2674a31839e859f08c4167434d81c603a4863421bacae0d3410d82d4924f249ca9f4bb7857e556a2a2c2310a892eae3a3874d00b12e9611195228d8b364c24dcd5b07ea334a231c22f0d89117e231845e839f126c0e74aa187c206b2535ca6b15412e7e3218b3888bf117c81e4b9b84f2554a35cca0b0d721d0a5cac61d2e5516de24585b697232f245d583ff177d2e3e3f398ca971b1f1c3ee87db1c512e1ecaf8e7694d703bc5354a8d8e4e6292444c88915192d7e1ff85f688bf119422f923695df11ac7664a5188da1b3e3678d9d1b0e18bc6d248e791ce2bbc0dc81b7220927964f28c151f062fea4f2cf4d17fa3d343188c02938727944e181b9036e43f24e1d125039646da301cb5f138629443014b838dfe022a5c0c45908d64a825bdccfd1b0e316c69b87e730a107568e381d522692dd604c80c489f7011c902439989f60e625b3c73b32792c5e3ee87db162d073e8e59273039e488a5b1c10d30b12d861fc8caa94db011c5364b5f938646c25a8c2c91dad265e13e899685b71ca439d82da96971cb49e642cd8e4e601a15dc2bb05992d161419606967f10bc7534b39acb259540ca42cf8ff655da15ec2cf05791d263a487471b552cce5d783fd17792cb60ac94249307260c6c94b29835a0b1c0d74b258e921d34c574b1d804a2c72591c381211e1f82590c1c1037e453a536c04b14d9126e24d81b7037a484224dd1b5038648ba0e8c49b03a12c760148194962f047c5eb4b05839a485a57ec99d2b964e6a577d11b037e46b2557c1c721f1290e8848a4323e522260778aae83a322240e8911103aa468a546caaf01e62a32573c1c316c12b8e0c3802e95bb226411646b3808e1aca137c05104de022a568c04522192b3e2d595f4958b5994a8990d28d67011487d42c5858a1aca4cbc04d132d2afeb2a80c48937074424d81c5038243e2550caa1224a038486b4ab5956a44c255bc589313d2ad6521925494af054c52b40f5809a03d40454aafa47a54448a14a5b89ca296a550c0e901c6431254fc83510722c422fccd931b5e17e46d24a9b854e19fc00d819494b703f452d4a978e921d345224a9581ae0402231c46320792a4e3c3979a82a305640a84295852a416c17e4a8d81ca44c2545c52d2c89137e02984df01152a260b3838b02912a0e39782fa816f0a8c05b457382a615ca536c045220d29ae07280eb2181299e0e381bf22d905460ae8151238915ce0e08572819b653c0664a5f82a605848b44a5bacaa029252bc1bf0b95293e0ed90b6948320d46a24a3b8ece28d63f9933a94670e1cc1f43a5874a0312517c15f3245289e19e83fb10ea60bc5634a1d89e2463a470d129242e072c8dd449ba35648640df911883a3126c0e881bb039a43ea24dc8890372) (ReplayFast.packedGroup 6 0x3d0a398d5f304fe1cc439487af2baa647c5d082390d2201e4269873b05aa2e3422499631c7e3aac44486592ab53aae4c980430072508c766893f1f2641b47fd4e3f9c7e010a5c6c7310e521ebcaea827f00f20f0c39d82d50d221f6c3e787d50f8e1964aad8b23171938fe473993920352c8e1c28b22971b1cc439d82fc96333bb47d449fb808600e4b4694231f263e6449f91e68e73134c0218f931f1a1ce475744d38086134c26a90aa934b3c140398071078525863e787dd1e0a0f844b049939dbe586a008c0430022264c7c98f8d0e73003c71a400b8092010c01c884d109e3b1c455823f1632002c7e5966f1c7514de0218e3f1ff23fcc0078eb880f31a440d3869103521a3c4fd865b0086125439c87290a6e06843ed88110f8e1f3c40589a508ea1cec3ee807922ce06d423a8043092a1f3c39d87d503d207ac0a88b8d00e25164c83841b053645a4ca1906d2bfe3d5c2e28eaaa2d32bb441b8b7293f71a440d4865b0c86010c24a87390e5214dc0d087db10221f1c3e7880b134a11d43478665100e0fcc39d87dd00f227ec8b3c3f1292527ee13f897b05d61f3c3ea8b87171a27ec50a8a01007a27ba03cc65b0c861f6c021849510221f3c3e38807101609fc3ee869b29e2578c90591671d9601e478c8837084635e28b3c7cf0faa25ec1758b8ca0db010c24a95f0934b1f1c3e7880b100e1cc439487af0d2209fc3478043092a1ce429b81a9134a459ccb1993a9d97010c8368ecb2c123d1a8b3c6550cb6190c3e787c7100e1a6c40595d500861cecaec841b320e01e478c881f106e309203cc7cf0d361f1c41c88351b5636746d280791b0d449e0df82029f533e4c0ab8ef09e5301240238efa97c70b2c64648e784c2096c7d441d783ae270c0e588e704ce161401c93a08f3f573479444cb8f3e2f8a0ebc8e709aa132c0eb92628b0b057c2c250ff9aea176a1c4c389088d0e5e223839730ed3c8640a9374923f1d6cb91458582aa058c8e241cb9e42161489381cb237116160dc81b721fd133626684bb123e1612582d16722d22c148dd5173a14659242445147a28e490a2f2d31b0bc945b6bd58826a22f46a40df9116a2d307040dd91a8a2cf49348f081b7244d426e3e187d1309a209a821c4cb09aa426a2f2c7f926521792807d0472086403c923492594164f2411d4587924a161a8b2d73101123582859c443052651825b4c8371bd9297e2969670917f35ac3368d5890cb096c5b48241114e22fa293c72f10c91226293848887cf205c1f3415194be0542851c2bf05a21d0a7add1a12612171497e4ee580863b947ad9609216505460a890a302ae45928b0c2a30455411e0b09046946b1be451a5101808e01148804b838dfa2e0a10dc1130435454e13c8232a2a316b42ed48b3810222ca158c2270ea60ac28a7d3a31a35437e0c890de923b24749455123a24664da110c06b109a255c41e82210ddd152621e8548807f1d6c01f511f867a447a8a5c7f30e0e4b6a51dc707094a28ea8a2c839190d450e33486731bb145063349140928f16ac4a351418ce6362a0fbc44303ed273625c89cca26f20e46c351319b0e20e46e7459b8ca261cc3fa91310d22166c2cb8b9708fe203c4c2831f27de1c3a898c7fd0ca218dc540512f9de61ec20fbc67d03ed23be333877b11dd1b663c386d885ff1e1c17f512b907235aa894c77521ed448e20e8a268987203c2bc84c2a2431b84c81511988464464c3d511f850662f288ed5e530f53c4624c8f111699446e41c8d94a23343644dc5115a74631f2889c8391af143de3349400a19f367441c8df490032c4441c8ba88497092c37f97388aef43dc6d244af895e15da25ec801152612f2477c4b90d2a16ac19688ef21c6252c06382812892433c1815111906e35fa887c8371a01443624c91098f061d8418e95db0f5e1b842bc8892a20f2bc40b55105906e34ea881c8371a6d43f641b8d88a1f712e49c450f98b4e0cec3f7964ea1971be48659476a1ef20e46ff50ef90723512876c7e70fd232ea874c8352a0d3a7e25f9476817b1db405e4acd8b4e1bd206ac78701a9004e0098443159a0f2474f50e7a6820f2a871c4f3276e25fa86fc013031a110ca07829721bd43864dd89b92fca1eea86fc5050a060f240174e9389ba52220fbc19103ee3a4a86cc5a71f59434e25c8310a1a30cf41ee42ad8ffe10ec1dc880b101e25bc3e5870b0559152619293bb286e08f43708a830a91423e3e7908ea19f08f49dd50cd8b4e557a865d3cb1475251e27989469f5b1fbc7d650c9867e402a863c783186b0c74b8d445d88ba30d27bdc4691ef5298634987eb14c143161a195aea1831cb439a87aaa1775304a5050adab9a5062854d8f73161117622e92bb08ce4aaa59fc96f167d428e52f815122e942761979854a12b04cc1e146158c2a18a25cac11d1729424e13b839ca11f1f1c3ee87db117141f62439644901b5cc4ca0827d10193e1683e8f8507f2100c5df47118e220a24af047058e0a1c0c045424f89ca093a845c4e52e6d2e467fa87a72c652cce5998b909e67139c4b24461873a1ffcad789651e651176230845d25494226402967e97370b4c3b38b9aa10706e40db9100a0fb2f045fb83fd17b52cce59983fb080e2f9a533ca6721ed416e1928d5e930f454c8fc81bf24b111de40b843506324fcc23b82d31696)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc213833b1e5316a428894009e431de487b4f19907235f2784c74b0eb2319a4d6c9ad07953c1619d94a49dff1994336868f0b222fe277dc6650cda1a3c2c88c049def1b845634ef182da520a776d6a50155273e4fe89ce9dcb04f46844edfa1f661ea76bc431130d3b3637d95da8fbb19cc3ee4ecb906e2faa461c2f711853b1650b98769d7b4e9ca574eb9874605ac4b24eb588e611d41f44eaf885a5f8a755c16f12993a66338866d1819002e0058f209cef002cab844cb8016132a492c00b1249395e005917287cf002c1f3421b8016086a726c00b2145390e00590888723002c1c84b9180162e4271fc00b1ea138ee0058f5287c7002c1f14c538016314a71ac00b2cc12d460058b508d73002c35c4e01801655f215ec00b05790aee00582ba874b002c1d2429580160a52461c00b118527de00589f6862f002c18b4a73801629ca597c00b165d0ad600582b499ef002caa64c8b801663d2625c00b271d2f5e0058e98979f002c9f84ba58016503a051c00b01452e360059372970f002cbb54b8180165c025b3c00b2d99155e00585569633002cb19411b8016046a2b1c00b0ac50dfe005837e962f002cade41178016045a582c00b27052a6e00594d29303002c4c041138016044a542c00b26fd1d0e00587428fc3002c3f04a6988520f2a533c3cb1bc5298e41a8be4948301e49dc943694572f3c19d8bc4934b1dd441c89a4942733fca578d88940720d460949fb906a37aa4f2c8391b49274e3ba87791c09273e239880e8e531cbc39b87aa8d371ca441a869a9357059c5d349a5a6a234224cbccf712fd264e8ec81d092c32fc45f78a2b17d1239e1fe8d4090d74e9ca5048118cd230623eec677180d1f6e1e69449080a33a470090b519211f562148e768f9f2e4c41b8d808f8f1fa43f28cbe8f5f299c879473b8e7644cc0e381c322151cee8af926c8e730e54c3b4731885210c46844729984a20dc5fa46e78f96395a356c42f085234ea350d0cf0d3b20dc41a8d9a8d3720e45fb464b9dae2fb230ad131106e20d46c2460182a6449a2efd0a90add16d630a89aa86371fb47e4411f8ca2047a087c7d1021d035618d80d488ef102c23b45af8b5e3daa2b9c46d17011506077857289131f445314381813a1222088c3810221092e3c3824a8a6f148c84544d38fd6322a20fd5cd18950f1e0248a1285b719ec54d42d782a6280a12cc033078d08e631791cc833f1fb44e941938fce1b9a0adc25b0d59050e2718a84827f1964325411f8eca3af2087c5b5032501e633a89ce801b098c006405f9aca37c45138c8280ab0ffc20f404399ba333424c8ce6803320dc4f440118ce619a459e400f83d25422005c7cf0f8e202c005801902d2003a005c9930016010c24a87cf0d361ca434e87c7100e577c2ef827f28e23a6c2d086010ada08e400880552be6017c22499631d56239c0ad99210285017e39d800b0f9e1f1c40385df0e5201e402f81b32be60b5c9488019083625844d2407980161f3c3e388072bbe1a6c34e94710bbe1ca42cc80190e762dd40ce95f305a9017e00587cf0d361ca434e87c700bd00663e787c71016002c00c81690f9e1f5434d87290d3a1f1c40395df0bbe09fca388e9b0b42396c300856d10d61a14847975e80331f3c3e3880b00161f3c34d87290d3a1f1c00c81ad00bf1a1440395df0bbe09fca388e9b0b4218042b6886a8033002c07e95f90fb6010c24a88110f9e1cec3ee869b0e521a743e388072bbe177c13f94710ada3a6c2cc811f0c02017c11c8b87326a004400c8685035207bc1f787af05aa2cca00ccb871dca41fc4f281ed033e38fc1c299568023410c021400b8f9e1f1c005880a801f043c3ea81350336423a005c00f0016066c348400b80f214dc0d886552fba003c3e787c7100e1cec3ee83ef2bf20b6c0b484d30d3a1a8486a813500aa2c64081800b2b8e57647948449002215040ad82050032222c239893d0e62265c98b8739027e07040db8f46827f04fc4fd825906ea3ef24fdcff10bd63fe239ccef704b23bea398cb8703da2cca2a0c043007221347668ec71f1a3cc4b438e3480233de47a18f09036e1502005c73b0fba0fbc16d83b900160e1400883a7974a088ca8f952080232c142a0400b86ce015439d87dd07de0b6c3e783a70016056c00884651749150602184951ef264cc72695fd1e85002e7948055008600e42a08b8705d6002c7b48fe5327e3b322a0c04300720154a1188832d1a04fc7784537801e0694348419f80aa2c645c389fa82b73d8c12c8f688287010c01c82051d9a223c8528ffb1f9e09647fc4019808600e41028ecd111a239c7638e43202e29a479d40119e863a1c784400f8a8201e40a1873909a600444c9868f0d2206ac32195f3033e1194394801909a6010c01c82db02b62e94cb1853700923b3412c8fcf1f963ad40078e3a833f134c0219051209639340078ec482b705fc77f804d00a6056c34141438a821a440cf86910e62050c1dc84730cb252d4aad8b66828701e43d787dd0e6203ec39d83ef0e52006434887db008612544088659148202e45c687db0086125440881429483088c5d28f8908ca41b20a1c27f00861f3c34d87290f8e2c5c5eb8a1b12f65564a2c8ecb02863e14214842f14823c625c6c88908ca41b48b44889956629541fe8b108f5f010c8288ec52c12) (ReplayFast.packedGroup 6 0x3662200d05b00bd0fa649185910b42167c4e7906686b70f2cbf189bb066b342ca7f8cc6863f11f423d833507823bcc40387cb0e520fa202fc4fd0c86196c200857700be37fc6b6831f13ca190c32d843b0ffe0ee4405900916ca52d467087f30dc20c1464488751bf10c7e321865b1ada279432d86431a5210b432c8dc50e961954670843d06b652d46ed8c8909de0a0cb7b891111da37e4bb986111bf9017e2bb840109fa195432c865b0c5a1dbc6e78df51af20c7c02f8db1084616a487b97e313a612f46f2405f863e196c32a84010aee196427e862d00bd0c7e32d865508021dbc6fa85a90cb2373c2bb8d7909fa18b469a8e292fc6379433f831f1b6233ac19f85a90b150c7e32d876f080218b42bb8e290caa37d42d497e31bca0c7c27e476f8aee100432a86590cb618b43b787db0d4218543a5883909e216a46a286691392252466287ef067a1bd452c98191b565aac6d747db8cb61dbc2008659226e259c20085770ede196c3ed49678cb619543b786a08b171fbc7d683ab2eba234c1bc816d026e162a45fd7e31b251f6e7df91288edf15dc200865b09fa195432c862d117e017e21d8895077240243ff8b65296a1994373880b0dc232bc7db87c50fe6315411e82e900be1dbc3ed87430b52252c770405f80be337245fc577080213f445f85a9087a190c32a86590cb618b41ad94b520522c944b38d151aa63abc6dc49678b5213c47b2894b1292259c6518cfb1a360cf44be89cd1a5e184469949679eca252c310890d09e21dd4a00842d1ab615f44e68b4d105217dc4b38d72917f195432d862d1a46359421685ab06b65f8c6eb45778802190c32d84fd30ca15dc27e98650802196c32a862d117e37d4a7985a91b6205fc69a805d2f4a379245fd4f309fa61940bf84010c86196c32a86590c5a1a842d497a708865c74c6f97a519e61f4c45f8d151b0e01746dc48bfa05220e440380771a1233146c98dab225243e437c8dae8803190c20090e9106a100432184fd117e35ac32a8deb0c5a326421d94b5077240243ff8cdf190e1b844058a270fe637da64ccd6b0fce349c5608ae3b19a321a45fc64330ca43a2200c4fd0caa196432d862d080222fc41a8ae31b7e354430a843b0cd2537c1f98da119952b8e57186a10fce20dc6a18cc307fa27ca571c43b0eaa16ac334930f0772537c3ff884910160fcc4d994e0917f53cc20047678fe61be43b394748803195432c862d080220d445f8d6720be53dc41b87e71a860cfc21686691e5122fe41a840109fa195432c862d02fe5e9cb8e98df2f4a0fcc37394a3293622ccca685a30d1e19942d5860b109226cc41187e70d39036e06d816d083a07ca200c64309fa19643169865106a100421e831f296a528c3f385a9117e2b8c68c8c4707fe0052571c42d15c522fe67c88bf18ae32cca4390ba95c71f9c2d4833f26965f8c1fe8cd088031954c328d211ac610b421e831f296a37546408cdb0cda399218fc43d0cfe51ccc2d980b0d1e06842c684012df20c7c2b6435b86b6616c0d084008d930fe42018cb28c1b1f9c7ab983b193113f632d86430c1a1b246ff89e50cb6190c30686c90cb2371432a8ded183213f46b68f43137a0f3457187ff0772402440586e10fe6487c6fc4ae3983235b47a189b9137634a42d38ae31bfa1a544298ce09e8710bc6ff8b358eea639a571cd29285633842258df88f73060c57146c98c1a190c874860d0c86195441a8deb0cb2370c31687b91ad61b243ff83b92012337c40586e107fa1fcc6a08df68d93305c6b5842f0fce1d54055833f30a2321ca6183a919be0ff43648b5329ba1c7446989b92f5e4d423dcc60d0c8620d460b862d103e1a3c2068cdf0f7226e442394a1134b52cc64347b9aa0a02ac60b94af1bb216342c98b970a31183632186550cb2196c3168f470c1a1ee430a869b0d421f544d28d791b625e3467549a58ce23d9442489bf0796269441c8daf2d56558c6d586e1143d1ee630686150c1a1a8434d8755106a20dc6a18f57198518363dc8b351aa62ba46e08c030b5226843068f431a292cd63dc8b351ec63da43ff83b920122f2440586e10fde1fcc4498c1e9ed319c47b2894f2896539c3ff83b9201232d440586e10fde1fcc4498d729ec713c46b28c1502de19c43078f43929e512ca734b3589e2280c59a8d79015630949f191ec966b13c45018775166a2f645f3842d1022500259ac3b72251280e6b28d23182a05bcc4c47b98f72280c41a8c011aa236fc0b7842f2fda31d4531c3b92985280e41a80ab1802354459a8dbe8f73298c3dc866926a600f23dcca030eaa13c433888351ac605bc21787b907fa3d0a531cf630b521f9c7b48a63106a02ac80a833f2989298e7b18a631ed31f9c2d48671106a3d94055948729493d8e50184f10ce220d40558d6302de625a7abc16f0fce0cf41fe88230ace26a439194d4912713c424c8a1f11261994c5c4f53a85617da7a3d4f309fa196432d861509fa196c7a386710d353d1e27e865b0caa18b43508f65109226fc7a38f531b6202ac7988cea9ea7269434d4f51907234227a3c65b0caa13f43508f650b521f9c41a80ab106e1a6c7828cc29e87336c41a8cdc89fb190c20693e727e6357c0c181870f961f4c3ef86e706920c7c191802f100e0f04724817d17421a3c24984fd0d053cee44681fe9e63)) (q (ReplayFast.packedGroup 6 0xd6c87b841d2276312418f88631a5d0d6e6848fbf19f60f2c4fc8d331d9a3122196c62d0cb61964321805f007a01541ad858109a605fc0ef85a90caa1e0c22197a731be33cc149971d052e0c7c58983390fa61b9cae38f8f100e22cc18182fb065a1e9458c866509da182c4a4900b0f761fac67344d38b523efc45f97e31b72334c8148f3086b7015401e805f0c86195432c865b19c237141ad8da507560cecbd398df07e6322418f89c51bf10d6e6d28d6d19c2160488c8dda80ab00f402f86430caa196432d862d00aa37b46e084f106b6416c501405586b6017c01e86430cb2196c2698bd91a5234543388f65129e512c02a905b19f50156651982700aa3122269c35b00be00f432d86590c5a134c82d85a90f9e01542d487290ace13f23e7cc031342354a2b3c0830acd1ca665a89a11791159e2d487ef0676159c33894a51ec9159e60f8be709320c6a27ecbbd13423162269c35b00be00f4321865b19c2416c60c8d6d09a6015464444d38862609c488944b1bf2270429994af1bb50d6e3e7805e84ab109c2188bec820305fcbd240558ec20cbc74d841530c61e0c14496e930260b5201ec4d30cb2017c02a803d020216040ef86430caa18b4aed90c717021c3437d868504aa1074513835b1a090956c2e988d0a0e00b412a44d38c5a1954321865900be015401e81011d1a1f9c0ef95db17021c0427684d3221a4442269c8371b3d0406197980f082a0fa424087b1153a0f040808ef286b713f4150c837228100f602a82a10fb621ac316865510ea017c2c086550cb2196c31687e70446106c1ad803d0e52005441b8b7c86b71f9c332866d0d1e1ca42cf84f10eaa52b41ad8567136226bc4d4816d121a24a49a184d300b23554b778d1690d71f6c15086430caa18b44354875906e34ec62f8cff21da2b02435ce8d1e7a1f9c8878837158231823edc05f00aa1f3ec319891087a0c940d483c112465df4897472998d6351c5608d0a8aef3f6c62783fd18610a8602a98df0aee017c02a82a102fe190c32d86550cb20c7c22197a72e3a0fcc67987d3100e1b8474688371afe35046cf431f861e0c7c272835a8aef0154c6f805f00aa0a8432d85770d0a1684196464b98ba181c6c6432d82fe0cb22bbc05f00aa0a842c086550cb218b4347831f0cca15dc41b990926465e9c42483f31366183601e87ce8aef05fc31697a72e3a0fcc66b8339106e0d266cb85ab1afa5304c1b432d88865e9cb8e81f119e61f4c50d8f74863f00fcb0196bd06b50a8621b840d2f76248c3e9831e80ab017c0ef86430caa196431682a1065a015422383490997100486343499d1a1f9c41b8bef1a0234f4c288c6080ab015420a83e9218d01564548783064a598c66b8349195a015426586e10f62203c491846f07d1015602a8ac1085e2f4a265cc6f00b2239c6194349981e34746ae985118f90cd62998682865b0a8402f81df0caa196432d862d065a1a3c2c88335088e10044e7860d1a0a13c42bb84470062192c1a48d3a880362745c0435b861e15d438084a9101e00b464643358b3e16842c8878312460c941f48b97083a598c66b83f3082a5a9c40786e1066a0d6c338866d1dfe224c604435b8b52335c2658bff06b617dc63998511a210cd64b38400865b017c15086550cb2196c31686650d0a431c19683350c1b1f9c394860d106e2dea394c22300790cd619a857799e21ab45f643358c5a341427890c7220a0d24753432d8f0600fc8638665064a60943d887450dc21c2c37d832d0b521f9c2bb841d215a11f423f955b07e62e5c4118015007a2a544d783351b6915de3f38665099615dc306cbcd17662b045ee45778fce16a430685f719de233ca5c44cb8fce00f4449940100b21de45af432d864a1ec437d870d0e161b84c1287450a4e1e0c01f90c703be100420e8945215a11fc17d8fdb19ae556c5cb823d0432208c54a8e43136226a42d29449280610141968dd2880310042788cd709960d245e88ac11769132e2fb8c4f195621ac1e5440197f635244d38c6c869305bc4d3860f27c63102150c05f0c86195432c840109961a3c2c8859f05421e0c1a4876108225ba418e97052a623b121a4ca1310e90a8602f84cb0d1e167c2d085910af2100432186550cb218b4509834916261bec00b8aff0f96576c50b94bf083a0b9473e84bf0e8a009c06287290cd216a441b99090fb64c8c01e894b054224347e18516869318b41a4841d0aee289e41b85a92fc6363c79087da8aef5b7c2bb434985261e0c0ef94bf0f961f4c1a4880732aa1ea43d18295230d284e3ad830f2e6e2e924e7c6710cda3b2a4b3c6711df5132e200805f0c86195432c868509961e0c863803f10eb3a343b7c8370b1735fc6308d9f0c0e32f2265c68500be132c58986fb15fe1f2c3d882e5297d132e20086430b161dbc26586828fb75f8c6bd44cb8fce16a4149866500be196431684cb083a20dc67e8be91b0613dc3bc94b907e63bc4565476f8c861a0c332858b1eca21244df800300be1a143c1803f08021e2c265841d106e20cc1e58b011b4e1c7426d458b80be1a1486384010caa18b42c58729906e2fb462f8a131372211ca508cba8b17017c33286550cb218b4265841d0aef13f468244cb85261e0c0ef94bf0f961f4c1a58349100e1404caa84cb05f513f641b85ab1b32439c987443b906e) (q (ReplayFast.packedGroup 6 0x127c2cb940a8d7749848aa81bf23fd17260af80ef01a5160e55a8b21148514ee3c48582852b0a5406e4535850610bc1fd8a1c8a671f0c29d44eb809250ea250c1532a2911e60b0989286e71aec27542cd85a60b345a5871086e313a44b2429d805a59f2117c4872a8108a618b875b2db5082e0da91d8827f082c012828d082255ec0bf82290eda04fc5428bcf230625dc108822f04ea030c32c829d22f204d40b48fc5010e14d42cc880f204e1c3a14ec65908220a344bb918304ea45e40998478827f10441468977041608bc016918304ea030c3b68735027e1964903975284171044061828d041654b2114c34b0306482a105c41118c64f040618659151a06c425087b8802b082c66192af0029082e2e48193906a331200ac7d7197617246628cb70c6a295410580151f4214cc2ba830f0fa21ffc3fe8cb9142e4f2cbba8c97198219cc65e83730d2a12e40c983712539082e3eb9605197e32dc2e48cc514aa0054c508cb90efa19cc3ee820b2f9e1a42105c6930fae32ec2e48cc50c6a1d5487681b525fa4bec92f867d03fe32f444698d721c651a444c820b04ca0a7411447dd8fae581465f8cbb0b92331465b86350dc2564c50f92fb0cfa32f23ebc5c9198a295432a87d70fa220d45408cc3255e0ebc1848fa114621c2c82085d88fb70fccbad47d7a0ee32f432a85c9198a1fd42eb8495106a1a443458cc30af216643328cb72d724eb498945c98b920c0466190f518561d343fc865b103243749d7932926361a2c34887d70e5e32fc65b86650cfe32943498cb905061a046bb8cc1083a10b43fe8c97101a52da2e4d8cf0cb663943f88cc30eea32ec65e85a90cb620647308c2b0e9a4c644159329196e58143eb8cbf09e218bc65287eb2dfa2124487892d1eca2c6c2e4866519091f5e2098cc48f9f1924727449f8cbe0ca424f47c58c6a52b2198c5a106611eee30183e122911e96a798d528edf1d543aeccd710451ca61e58df28dcb2de45bf8b5d31da0f2a35ecb9916e62e2c50f8b308d13071422a99528c9700f4345460d8ab25ab2304ca1b1c6915de2bb875d080e0ff462845779ada32241fd8ce08ae700f4344456983d615a208bc1170299159e30487b48a4f1bdc35e899d2d2d145e07180f10a9913f65b181ac89a705bc2d4867129751216c0b892a884b10949ab848519fa134c6be866109fa4ca46c044fda6ae32dc87a8c5b0076104c69b842d1221134e9ab8cfd0fe2169c32d803b265239841f984131b02316c5308d36890b10949ab8457090a272c6c24485a6ae34dc3ff87f1090a35f487a866118b632dc1fd833d26522a044038d8107523bda242d3571a6e1ffc2d393570fe2196c01d93291cc20fcc6c08bab18b632dc34987eb138d10962128457882600ea212c457084a20e44e58cca884b109441c8485267a134c47596f7139631d2269c65b265263946df8acd1b91121687a8661060231d499489111b9111a625986d8884b108c2138429084a115e32d883931ca3542212c4132f4e5f345e643f99fea2e921e1c1812fdd0e7e34a90cd286d08fe49885f483eb08fc43681f486b715cc1ad845308ae48da1adc573248a11a491d43498eee4faa196c7c50fae176a147c28f1edd08e629585230e8508d629382fc844719dc3348c168443005402f41238f960e7a076c6690fb90056076803d04421a3c2d0859f1332203c77994f304421a3c40787a90f461b9c2cf85a10b221ffc7d086430caa196431680151d1a1a3c40787a90ffe3e843348cd7157632ec69d833d07fa0d2200ac6e10c86196400a81231576117c0d38eb902821f72091cd9f1afe34f40918d40802b196432180150d1e15e432a862d0cd216a455d99090c16252c424890d136618341f98f170eaa08e428b83fd2c09005640c841b044639cc22f858b002a35ec3258cb884431ffc7d082210d0a195431694f3218e08d218fc40316c108d666b85771ce6208c41b8d9719762bac69d823518bd088632a87ff1f42335c34286430cb218b411094f3218e0c7a11ccd39047234fa18fc6651ce6088c41189a928064c8c41b8665321213dc33f896084431ffc7d086850c861964863876e82470ff41fc8cbc81db3c7401e4055948217da01ec03d0cb6195432180ed044230543168d2300aa367402f8cdd1bda048c6eb85331be2089634987ed0849048e0918dec8443015401e86550cb603b46ce8d230c86017c3168ded0b02375c091d51700b903b602a803d00be1e2c32186590cb618b418f832d17b22a9c6948aab1a2a19c439885a909e23d944a589491092243449489bf079634cc37d801715fe1ff440784b304e23e841e18d2f1946053c3a8849909b6287ca3486e5163653bc28b848501261374112812301da0882196c65b007a015418f805f0cb218b419684d30f160d6c2c885330d1e199427e8567180633346e587ef0d2610922b3d4011e621c7453e8a7909b6339a27ec5a91b0e33145fb8f650fde3c121adc4d31d320d6a269c42708622fda1adc5a9117e5f8c6dc8f3119a50cb601e86430cb6338401e865b0c8601546d2831f1832017c32a87ef06760cb42998df90d26545c46c949c865b196c321803d00aa0c7c6d28c191bb652bc4dd88d529390c7e02a803d00be190c32a86590cb618b41968d290b02346c3be866d2fce252c4a78849079a512c4df8d151946) (ReplayFast.packedGroup 6 0x105e038806f003a105c32d939f27ae177eb738f9e8793014c02683c92a49143e9ab8aac89f306d4038806f009a013c03980750d1a2e7c0e9445b8a1e116c2ef8053009a13e41e489430a9a2e9457284231579177e3d5845b00a601343278a4b0f023c2c332803f106e014c00b8893009a62c427f85df0dc21b923d5c45b0a1e014c02689cb0f55193e43a864e8f572d5427cc3c93161116e2878051009a13e452387ab13962ab43c190c705f20f244a18ba512de0c1456d83a9007e116a3d5c9cb162221443c190c70792250c5d287ab148a2b6c3708fe72f0223b2428c053002e2e8a40ecb1108462b6a2b7c9e90792250c5d2842313c513e6287856f0a9a014c00b90570ef61a5441b89e9255e579c57081810eaa2bcc31990e3050213e22b7c50f00a6013402780170a9a415c25c856f23e245340df896c8adf01440268837085e10c45598851150d0726026804f130e0724516450f8a1e15bc20e8837148e4abc570867330f626e49ef9313101a2bca35ec053002e2e8c34a92af16625a6440e450f80a6005c2b7841d00e201bc010807300ea272c5d1877b255e2cc427784b90ce661ec4de89b90c424f7c2a58783218e00fc55f84ab0a1e195432186628adf10742b786bd0c9f014c00b8b49079626e49ef864f16aa4abc58a9313101a2cf2327c30131ca193c59b46bd80a615bc02685df286262c4370870109fe272c442940b0d7922162b7804d00a6292c2ef86e10e0262c427f8017083a20dc44986e5910a502c3724893809a014ca188a4b304a2b82442d313109226fc1e5982520ad15be029804d0cca15bc43ac665062619a42578b3c90d712e4581466396622e2c7b28b728c9f198c3278b151eca2cf2406c6430d211dde00e801b009a013c50781d103aa207c0ca46c98302579a362c04d009e10dc0bf81ec8a9b0144026980c89f3014402687830605131e25c8ba2895f013402798b689371ff4549445d80a6013402788d088b729fc5228b2b1731108607e80c4872f1374bdc42319af233ac1fd8c9281bb1fbcbdb4043832608c40e583a707e6010c20e8447051210841cb87832dd20c7471d95310d8a0bf406e823d04a60fd45c48dae8843064c11881cb0086111c20e845b08423e1432183a7102a1dd422e84ff268e4ccc41790350b4a5e4410f849b07ea333466e8ce72ec2639a24dccc51b56639c37a89ba88bb064c3ba81cb0086111c20e845b1f0a1b1433c88391b0e639c4de8621105212cc988898288b7064c1d383f309f2010a210ca7f07ea22221cbcceb07ea36c2118c1931a8a32d41188042832720dc0c943738eee13bc2be854c8327064c1fe8373072e20d46a1439787e60e9c32181cb072e34e440a8b812dd20c743c195612a6261dca6c823d2736111cbde8b890bed0e5e20e880d22590dce0c983fd111220d44358d4280870e9c40a845b03963e141cb83f50842117466984ff0cf64d1cb7d8789206a12bc021837288bb0e9c0e5864307e614fc406912d08b90e5e1d3845b03963e141f987d5072e190c406912d1b62364c33c877d051261ec4de89bb1372188446a932f0936361c41484b313061e1c9888303200e342224dcd930c862034662951b315a21d42bc898302da152c391936a872f072c7c287d5074e205427f867b268e5bec3c490351b3a361c25783971b55117641c86c888b735140e58f8508520e9c56d8cb508ba39ec22d8ad72225116e40a84ff268e5bec3c490351aca354c2578d73072f12641b9c67725ad08c61fa840303963e142148adb074e0fcc40a8447051213e46a98231093613fc71d8b87268e20bc81a8d790e8a3594bc88d730eea1fbc24c821f146e639a118c3f3074e072c14484470c862b6c40a853f107235e43b08b81063a5ba43c181f108b60b5428285030c3e186c55880bf2a620e5cc3b939b04623a3cb7f84c7035e04bcb2c87e10e0a396c1b944f9902a13e43b68c532fa111761fa867b0806356c22e911290eb190c43a480d902a54c416692b50361117629f81cb074e0fcc144831d2dd254c4a30445b95b614fc73d81f185165ba43c1953108b9072e321922881bb064c3ee83f301ba060433981f081bb0e9c40680bf017214fc0c987dd07e603740e58e7b051611720e5c53f074e203405f80b901ba3e1440a819317020a2418e946130ee187c2238385072a072c22d89c290eb264c0d7445d8ec20c74c3b821105a907c6321867d1cbe620c0d7802921aa04d40f881ef02d20bac22e480d87e65ba41d347dd949a29fa0c9c3a714aa19bc65e8193101a1f72435c3a7101b38ec145882e8fbb32e40c9866f197a331465283a707e600547c2961d26f63c5c3aa87dd101a20764de987a901b15e42778679002a1df43c5881514a629544868621147a152c2a684b3018e2e0418e96e90f0610042819561015261dc223851b04220e141ca84950312075a3eec3a7218e064a3ebc6b50fc1064e0c986c886ff0dfc405466f8fae32e400a8f85194a05bc66288210cde21244df8b1e8faf329466283a7002a5bec7c28f170c661f5c65d91ed109226fc662866b0e22325c41a842f0796330c76d8cc08faf33141d396fb1e2e00547c28ca50cd6355c42489bf106a10bc1e587f519862c4c66046c999d61b2466147b9984e0ffc651471182de16ac19f842b159e2074442449f882a030c8bc81330262)))) (q (q (ReplayFast.packedGroup 6 0x5f8c57086312d5e2c42037c011009a013c0f781d3080627a200cc07900de0064572883716aa196c27c401980de004403c85910192196c00c40c980de14f403c859100eb20041f0883516110066026804f03de074c00c880080df01bc03c868500ea16442c4867f00e2200441b856e80e30084008807900e2007400d96e7026a10840d6407580f21a140378011009a013c5728683106e07b45aa841d26525b9c19b845a80df0044321978f15ca01d44fa845d107220dc5a789cb00dd01d6026804f2eed01ce33284af062501be029801708c9008603a807900de16642c883c90af201c4039883716aa2cc442884ef097219cc010831080eb01e403785990b2215e4038805300e62b9457084ef0ce6005c581802121a501be1e483e1079203b200fc289063a1e0c7224011858601e4008801f162201bc5798633046501be00880c905b62bb400f8b11058618b40b6807900de01440268075095e062c9c0938513e227a455987410e6a2b942d1842f163e26e499794651d620bf216dc011003e2c4416180790c6a08ce570859901d90326008801f16220b0c33280c901db2a7c58440c980f215e4038805300e616442cc801715ca2b84581863509de434c57680218dc20bbc1d7401f80220b0c316816d00f201c400e8073003e5b9c994833714aa288c57d82db15660fec349875315ca0cf43be8b4509de5abc570401f858618b429e4011858618b400f853d00f20fd4008817f031605b441b80ed142a2e2c5aa84290041004600f816d002212bc0648837142a207456d8b55163e26e499794f914fd032600f801100a6013415291e3170d00460b6807907ea0044119401f82da199400f867f030205fc06482338466108c41b8b8b00422d52119c83715b5032600f81e3128625d2010c94730f5007e16184030852104c0c5867b02da205430f84590c5a5b9c994861d004201d42f2845b095a007c0398233003a01c409a950f103217f433280c888b72af452e8a2912222d0a064c04f003a01c409a815108520b0c0b6987b13724cbc064849b098d0326c3d89bd289218843be80790af22e24a1b84b908b6153c2a584dd019213bc27589530c75131e2fb94f914dd116603c84590b320f82232c4c716a91166214807900de01d42d1883715b62d5458f89b9265e34c45c08a4488270b0c03c862d00e201bc039807516720cdc34183f58b220f8641c883717510cde038806f003a104cb7393ff21ba3e7a161c2c3066e0f841fa867d080720e441b8a0f139628521fac3e105860cdc0b683f5140219fc0bf8b3d1586108c3de850e87eb0f8419b807100de01cc03a83f5167220dc22b8a1487eb0f8403c82c30d0a05b433f81e302fe0fd44dc93df12310fd6029804f07ea2af47d9845930f50fd6029804f08464b948fb85eb25b90f8619b82c30cca05b403c857900a627a433f818102fe2b945798ab30efa5b942798acb129610b43108a870a964c44435433787c2062c0da804d009e0b0c30c81d500a6111c988861f102a01e4038801d00e60b6c1fa8fb3009a013c0ea846508da4524ba6806f00e60b846298b1705920cda1fac053009a013c5818ae51f6612e48ac81bf24090f860da82c300e201bc00e804d009e01cc03a8b3907ea07541f084030ade42bc86e85de8adf01e454f87cd1611100e026804f03aa1eec029804f08ca3eca1fac68500f10b0e026804f05862abc0cd804f009a2abc39d86770f5e19dc010804d009e01d432d86590caa45a425485c50d750b0e0378051009a01cc1fa89e90586107421384230ade277c4f182f92b420cda161c3f513d205b4038806f00a601cc03a84031402062c4f186430b06111c98882c314120f2c4dc932f29f2276a2c1c053009e4bac8fb85ef25b9100e1fa816d00f216ac56597e30eea27d42c88a0e87eb05b403c9733030205fc20e83f5158616ac56597e30eea2af42c88ad287eb5ccc0bf818102da1a2c32d841d07ea100c579453d89f201e2287caf329f22992201c83717150fd64a688890fba100c1fa8ada8807222420187dc89f301bc03a98e520d25abc15285a288b7014c026804f24c6480c0df91568343014c02881a088331a544e688ae879319540298051004201cc03a897506024cdc2f287270a7a5a6a0d0c6f730d501e622d807903410cce33e84ae8343068454f806f00e6196cb738337153e01440268a1912e906860378051009a01cc0d08ba9007625d420c87270e5e0cdc17e41a1906e2c2203cc45b00f20684199843d141d0cce20e84171752007400d801f00420cccc8086790efa502c5b5883313724f7cbcc880d17090cce20b8ba90666502c5b543339e1619ec5c2866514ee18c487581c988722a920d0c07908b6105c5d4940b16d629dc0d081c9169e3c2c33d8b850c621dda0e4c04d009e283c0e88679039263cc0b68a0f15a610bc1fe833d22390686029801d0036007c010804d0d8a41d4af386c915a664040b68b8507fa0cca03cc1a1082e502c41a8b730eea0134027849b174601e42c183c90d1901e620b841d086a10e427c8adb0a1e199419f9351137626e449984d3171619ec03c8b548d1b2d542be940716610fae56d90630a1d068620b864f0d8a502c34886590d1a5cccaf381a107d620d4372850f085a2b6a372c665106a1dd450a8b3116e619f4a008b8a8d1b10f4327c8351429) (q (ReplayFast.packedGroup 6 0x1ee141833d0932218c4e8807b12b6113cb8b4117822e183e968956a89eb13d459745958ce243aa193c5db1462176211ac3330b2a035c19390a10469021e8ec814d02962dbc2ed85d90056021c97f45ef8f865a7a2f2c7890f09177ea66860f09e215222e6c42929c516d62148fa484db09b4849459b8ffa1d9a2a4c2ad090a3c62287d8bf0d21127e1108690890b0ab441a93571b810ab62cd8d7d090a166c6be8dbf0a1e36f41568d4927fa34343bc854917f61d8c4de9449086a105c24f45498b3635f415698651a910ab66e0859b1afa36fc110850f1b7a16d45fd82ad314234346d9842d30f626f4a2485488b6b36fc2cd8d7d0b6a3c7468645b58a1e36f433b842f079626e499789bb11aa166c6be8dc1067e04f4a23837918da0ea4a61459b906e10946e0458583164fb2287cdbf0a1e35242268dc10df6341421a8325082e1ec2287c44d1b8220dc6be85851a1a10b428745858df64022287c44d1b821dfc37d909d18da0ffc1418aff047a3b6c12583251a1a1ec4a4881a1026e0f04883417b888a164433f9725281a05ec28745838b0a16642cd85831b29166e5b485858b0a272c6f54585a6ae446a2c1c5850b0634722ccc5991b2a4d5c6f6883520b637aa2ccc45716d116166f68f1d13f5160e6f68cd51aba0ff441a8deb044210b466a8b5716b61e0c0418de70b06303cb6f813d0b0a31f41418f8b326e52441e586e1047a5ce46f44585864a1e0c0ef8761213a30d45c08e9b1cfa1b842bc84ed1ba2434c6f4458399aa628421e8dd1301e4452220c441227515ce37d856f8ffa0eba24fc325304a1ec43698a8287d71ff41f58a808023004424f454f802215ca2a6c0110c9514f600887ce827f004409f43e980220fa2147c011051d143e008878c80bf004402f403d802200f2110c0110441140600890fe89f300445c144eb8022166a263c0110e0912be00885b4893700447f644658022611a22ec0111ee90ed600883b487c700441f1445b8022249a20fc011083d11660088830854f004415344178022248a209c0110b99100e008882e82fb00440be43f5802222521f5c0110c6d02f600880bc8533004414c43e18022241a1e4c011140d0cde008904086670044779432980223b6208fc011023d0c4e0088bd685df004474b42db8022267a161c01115610a960088c7084670044742410f8022043a0f7c0111cd1074e0088e5e8393004472e41a18022396a0c4c0111c9d03b6008818881930044724408b802238da03cc011285901d60088e3080e70044194407180222662037c0111c49014e0088dba80a300444da404f80221402026c0111ae900be008938a80430044017401f8022022a00ec011172d006e2c29047248d00662c48682802301e4029801d0022006c5d48adb0b22007c00c8b55148a0a0c35e4011803a004402686c5200601bc507401b803a006c010801100a20134027807100ea153417c81d1170a2b4c18c816d085e28fc4c394650cf6512c4e0807280eb01c400e80210022107421c807515a62a9409e833f09362e741e589bb13722354997837930de0ea4a618a3e80eb004421c841d00e201e4028804d0b22166400f83250f060bf4140990d0dc201cc4de89b928924cbc03a943701da032455c85f72d3206843498ac881db126c51c40c9883a01e42c8807313724cbc0088439304e511c5244075957a28a4a238a9080e700841e5987b09362d22038c01100f201cc2c8854d083a10f403887bd13e901ce00e801b141e0ccc5c24071803a004421e8439141e278c4ef801f30de275a00ec7750036014c41a8b8b0666285403989bb13722354997807100a6004400d8b8b28822b6c1998a15085e014402682f908722ab409e833f06f20ea4a61801c80e31dd441a805300362e2c1998a1500e626e4997801128822b6c18c801d948a609c53f401b80a600840088051009a007403a801b087a5ccc17c867f06322a5c41a807115b62d54522849b05064b3c5d1401b803a006c029864e80eb007400d805300221b14327401d80360044026801d0d8a400c507401d8b56014c010801100a2013400e843d2e66153417c95e70cfe2ea4569831902da2d3c51f84f30eae0ffc1418b4128b62dac21694cf1549007600d85ab00a601e450a8a0f0b22166400c89f513de18ccbf1401b8bfa004400e801b009a013c0da8075019201bc0ca8ad303a20b140e4406f836a0084008804d009e1034b52843500de3b5c55240c9836a004403c801d00360134027859120061a0c789407580a600840088775106a01c403989b927be56dc0b6816f24662b6a039c05309362e8c0108011009e0f2c3b1842f07d501c6029807909e613c45aa8589166101be008807900a20134a20843505261a0c2af830280a7105c00840218cd2199400880790ce619dc0108b3d0b220a945c2915b106a2e2a010c665002201e425780730b220a94507915b0c9d0066008841d0a990046008807900a2006429f806f0d0a00840da845d0d0612e40648b0300a6426c03887690db645b2029c053002e01d2064c019002201bc010845d097220dc076885100e9008603c806f003219cc0108011009a013c0648403106e19f40f6841d30f626e49ef80ed00ea166433140ed80f21a14b578070819301bc00c86730efa0084008804d009e2bb44f485a70cfa07b4579841d2802) (ReplayFast.packedGroup 6 0x59c1089551041e38020a6c037029a0a747da417d809606d4077800d0dca508c44885e716c6416476181e920761154b8f414d806e00cc7da8a8b1c95052e24386d12ae6052a000c25b000101a60da80b5200a3ddc077800d0dca386403484cf208a121c368957302963f8c36d88a32d09052eb3c86d5042e3f543a14115816a40147bb80ef0dca1a6434a8081010a095c08a81b5029a417413f837120563f8c233814a829b06d412b80ef0dca13740008fe304e240ac23386af08a500060da80ef0dca1a6434a80011d16079481d845502970904bce82028003012434c86950482228c453884510d200040654115810a00340a540b59eee413c05a800d16c63b0c372803d20aa170c08a85090a5a392c074849707323d040da90b6822b02d407d902b001a2d8c761803d20aa170c08a412d84c608b443c812c822b1b9434b86950d1608bc82284cf0bf6250449c89511206114c25d905d0a7e27f207dc27b071d03de22996d323c902d67bb904901e2003437286990d2e2d8c761803501ee3a2c02280b5020604547a08095037203ea05ac0f71d1601140068b631d8600d47bb9049209e136407880b520561b940a681b51f721b9470c91ef1d424174131825d1f6a27dc7f140f7801a2d8c7618f772092413c26c80f1016a40ac175903b02fa03dc0a6417d88a200d408a82e71e823f8c0dd804904ba2cb207dc83b2d0902d60b3827b016a05f426f905d208a03ec7bb414396c63b0a07dd04901e2059c34b869501f63a2c2a18795099903ee006814b001a03de0f3854e816b059c006832328b10036372800d1fc602d40b383872076050c81f827d04ae097c12d905d200a01e407b80fb1eee3a2c72581c50b9509f613e8ec3006a050c81f80b5001a3f8c024904f06ce1b9434c8695048622ac174827706aa40141c7904909b21d4c427438f89ca03fc2b64355816a0ba413b83670d321a540068fe30486228c445827d1d8600d40a1903f070e40ec024904f0dca5b5482484e50ada3ddc07e80f908aa392c74581c532150ba61b386990d2a00347f18243114a22640a1903f016a059c82786931f6a32c414d82e909b21374824905d019209fc8028a5b0546392a174c3670d321a540068fe304861a4c05a827d115a255c4558ec3006a050c81f816700921b9442780df02fa1bc482e427d828640fc05a838f070638645b390d4828702d40068fe3209e0d9c34c86970d2a1a4c26a827d1d860434b7985b90286127213ed04f09aa00347f183670d321a54161814391fe22ac12340b5801a3f8c82783670d321a54815825d0486229447c81431d8602d481f827389aa0b0a05ad02b001a3f8c12e83670d321a5412188a51132050c761822d1f6a413c456895708a641744398ec70dca139c4c886b72cfa0a6c01684ad2c8a16e428480c30252392c00480b4845b1a6434983550459050e827902b06ce1a6434a800d1fc6097412188ad12ae114c82e88a3111638640b28143207e43542e885d5072240ec7bb86e508a24044102900501be09f403c414386ce1a6434a800d1fc6090c45288f91146012482786e50d2e1a4c01c84d5108a12742df9055034a3ddc08cc0e91c9500368278e190d2e1a4c1c58393073640ac08c85b9001a05945b3903f09aa127447f88f912a22234229905d04e61ad471a8143036a41142f3905903ce3ddc74580e3141909ce827838b205604642dc86930d2e0e4c1cd8e19001a2d9c81f84d5093a23fc4a8845320ba23e44468165072a40ec3728fb504c63ddc228827301be1cec0fd427384e62e841b890452092012c4ee400d82320e5481d838b20560e6c1c9904f06ce3b0c00688dd12e6113c81f845320ba62a47da82e90761114e34a869304d61374378444f8232125442d400d9d8616e4815904f1c321a5c3498873113223e40068fb504224e6c3fd87e1009a113c3db903e889f3b0c82785cf20aa4d3c7a08099036504661ca903b071640ac82783670dca1a54349811920ba09ac26e86f112ae23941d982e988a23dda161c6970d26171424e4119872a40ec1c5902b07360e4c1b38e190d321a4c1618119200a113c17487e10d6a43547da8ec307620d5456e88dc85d30e6c1c98e190f92138c08c900505860e5481d838b2056413c1b386e50096133c229904901e60ba481f848b2aae3ed486a80371d860d544714453a09e133c02586e51eee03bc174903f2ea2122caab85090a5a3ed4ca48e4a82330b0c1ca903b071640ac1cd839306ce386434c869302321f8435a90d51f6a3b0c1aa822d1132237422983b082330e6c1c98e190f920464382849109c741142718a7a8ea703c47bb47059eee038c1738e8a8923413c267804b05860e2c81586e51c321a6434982e9207e27dc7da90d5006e3b0c426835515b90ba682784cf00961b9434b8693007201ac480849d0b8a435476142c3871640ac70c870504c6099c08c8fb5200a0844174899d056a0b0c248473b836a06eca768f408e0b386412e826b04c63f8c82e8fb507260e6c3eb46e59eee058482746db8d324742369c16d08b51b2641393290ed60162362c6e321a51af6b46816102a6507227ac76509e91aee02f86908d1b10bc7324663863a0a24c01434989e60d22009c17f0025146620685188c9f10344f393f28c972104b0c463b867a0ff479146378cd65de230cd8e32941))) (q (ReplayFast.packedGroup 6 0x3b02034c0e5008a03f4296819d1d52382c27286990d263acc01b826100d208ac14d80a52db638fc01386bf0da23ab476a81610372509a034ceb3006e14b407e889900d2121c76a84cf1d5a05844264069912e240c44c8eb3006e55aca048e0b09ca1a5c34a95e90ff61afc0348ed5099e12ec426853f029e131c15c4069891e1bdc62540258b72008e004852d0a6e1a1c0ce824f004e0294163933d082a068c0d48ebb1d5a3b8c3148a508013068c76740078002001c2dc80090a5a14dc3438a5f033a093c01380a505360b1c165933d082a06a431480230b861b3c7c8846d2031008e01a86990d2642c480f8fd3213e3e5c0ae84cf01de09840258fde801342042e18118800f00040039081006a1a6434b869502ba00240ce8f4b020e04a4438887311462234011802520f201a47f580490c96023404a8e91136e3e040da8a0d00c20902034c02520f213840ae8107025221dc4ac8e1d006a03f434c86972142424426e8453205a09c42b693711e1e1b5c0238f810c9601a40468095201a0e941718e9080d309a40778b3a804b041c0ae80350d321a5c02585eb0bce192c787908d012a57bc748402382ba06747a58107025221dc4ac8871114624f41b380251fd6008c816812d08a63f04848821122a5009634c8695048d008e1b3838b070a3c3c83081cd2c1d002634c86950d260a6c16382cb201a3f04130812d045640b444b889d114621dcaaa81291e1e040c0b38a890292553c7f54007800202a42bc871f0e261a54390852d033a050c0ae80970c5a001c29b868714be093c2a480270c52146c052858312124cf420a84110c664d0c0ec86ce800f057404b862d0a5a1394090832d000e2edcaad82d10ac6155c1b5907707022e02003c15d01fa067427286990d26001c052829b058e0b2c0be812d004600240948877113a08ac1308f39012a3a0a011c159006a1a6434b81dd0c96040c08281071e5e39d47758f3914661a247a2400782ba025c3168121065a14b401380250046023404e809b2bd21fec29695e902ba03f40ce84e5006a1a6434b81db033606ac5f1806903ba001c325804b008a3a52003c15d006a001c0838f2f1cea3d7c071820683bb00d434c869702b23cfc083864a83b714b4272803501fa1a6434b821f025a076c15c81590c9604140838f3f1dd628cc0b393cf028d05660248047008a39c474489ab1d01050e000852d033a050c052955b011a05620edce772d2d07666f98d6528864c44691414380020b2c163829b033a3f340a1889d10ee3e44b258f5482b3076401a86990d2e3a740ac8f9083b3041c7aa41ab806a1a6434b8f351cfe3d840838159808a0564325419b951605f679a8e7f050a3d820a6c4672021050e34c86930456098480c41198352421a04bc6990d2606740d48f591f2e041cb258877113a025c052829b058e0b2c80f8fd3022b09841154097806a1a6434b808d012e192c0228ea281e7393411440018002413a068c6970d2a134425d40b581fe1192034c0fd0a5a121c9e596c90ab6154c15e8316800302d4034903f00023c1c2f485eb20b208bc82240b5a09e3ddc82480011e0e03c405a8ec301e601a481f80011e0e034472581150bd6411408c85b90b8659c4298905482330004b2e8f06822b000478381b5037e3a2ca9885eb0ad64112068c0011e0e04540df80d0822b00047838105006a011c37286990d2e07f4445883b011e034608a8e8a816b412426c80011e0e02d40db81bf03823d04745903b03360bac82a9005032e392c01985130b0e034208ac069207e000478385eb2c56411205ad04900023c1c05a80f38bd2416205ac0f100d240fc0008f070bd64114b1593cb1d1614fc05a90231116283205ac0011e0e5904b3280b51e8101a682786930d2e01a426a849d0b7e41541398ec300023c1c0cd8f411eee00f41b381a502323a1a069c7970ddd01a6034904e81a3000478380470dca06fc0e08e8b20760bac80280ef00d6096c17a8fe280d33ddc480887b00023c1c0348ec3020a1714b7a40b5832e392a034c8f912761b947fd88fb0072000478380470d321a5c2df905503363d04085883b01220694725400d8122042c41d4001801a050c03480b51e82077482c81d91d16000481f904f09aa3ddc37282c311f222344ec40b5800240fc82784d51eee02d476185c50586559cb2540b5801a2d8a034cf77209e00349688ec3000240fc26a85c50586240443d964b216e3d02000c0b5200a1b947bb800111221302000c00d00d24b447618f77006a02d480286e5209e000482280d32b5240aa000c0012092413c49080b5200a4f2c29f898e80d302d48028001209203cc37281b500d207640ed81dd1eee3a2c81d905908aa653c0684069836a02d48028001209203cc3728f4100d241640f381e91eee3a2c81d845532a101a60008665001a153a000d04f09ca02d4802800d0dca3ddc077811500d200049688ec3029a059c815826708ce05f429680d3208a297c2dc812d2c8e3ed426e907d20b9034e077804b099e034a0bec4e5022a01a4000800d25a200f40d9414d801a4b4400f927f01fa06aa034c03500663b0c725816501fa007a000c00120ba137405a900504d206d47bb80ef02fa411424386e505ba3a2c022968c80033ddc05a9005001a386403480011fc6052c822814d02fa099c130902b1f6a) (q (ReplayFast.packedGroup 6 0x8ebcf820480371a6434a90191f9a3a7423382a310c900260028009004600a400d8e471cc6394c72c816308a613744ac893f0bf616e4547401b8056006c0d384dd0d16059407f869516c60d9c025907920623e1c272826b08d603a413783c71fdd012e07f869509c209bc00f822f04ae40b47c08feb08d603a41e3402ba102426424385d32a821a2a00dc033003642648188f151f0e1374823804701d200aa00dc03300963e047778f911ee6006c243804700fe038416e8e78809701a4025809d21023c7c70f806909c202940548e9c814b03a404781bf03fa222c44690231d8e5994058853f0a12358204ec0e90066027424380a51e06032c52b8e888197385c054c1750a56148c58c40a580fe011c02282dd1ce102768168f0f008e01fa025c0e90066012c03481b5014a027470f8f1f172206fc74e40a5836a385c7818b91037e3a2204ec07f008e3c3c2c893ca809703a403481fd0096222c447800d120a3c7c2298f0280ff1374015404b80d207f4447890503323cfc2298f548053008c0048e6b212240e401490a6801b011c01986990d2e0032014d0b91f46121c0b181991ebe00a4afe85092a8250ccb384029837a08bc85f4023801203fc0118e6b212242e481c803309ca058c025802901d23e8a025c26304ba3f642c78ffc8053133c02586990d2a213c2f588ab1e5a05945b1826f06ce090c7fe4023801203fc34c869500461394014807f1c8e398c135845312e2228c2f58e2b02ca2d8c1378367048638f203fc06901fe00cc074807f0096134401586990bd63c0c0b28b6304de0d9cb188fe080ff03a4019807f00d3057c0b09032805300a4719803300d23e440b18f7280d301a403fc0cb206501a6268804b1ee600ae13595ed08a500a671980e11f2239e42f585e71dde47640f38f9c804713440258e53205a4204019826b02c6114c4ab806b01d23e02004c0ff0d320664232847504f60d3c27284e121020d9c72990911e9641e40198f8101d2058474396311e1e0e2c7f540059d9e389c2728029000a59c42548ed50056002476080231dd201a40548eba80d300cc0758ead0d323b740b085eb1d4a059c54481491d6e0d9cb1840239d9e002476096711daa5f3c29b84e51c161a64349950b1d663ab407480691d76008c130822b113e218404e80a480d309fc23a87a913fa40d4b984009ace23b54025853700d23aec76e84cf02c6033477485292a1627f4759853f04c60024481807e819b058c267804b006609ac229895700d603a475640cb84d6012c34a8693019501a60348edc81971344b49408d88ce099c07586990d260a8c046822a816f0704101406984ce03acb388ed5009600cc34c8693099e058c426806b1132255c2298ee92a16008c1158eb2800b00a471380691d763ab428480051d8e223476e81610981001607585370066139470594d7016e5a44058829b1d6639bc00280f901963ba40668ec104ee56cc35c899d0ada3adc752854105ee3b22066c5c909a2051476a40cb84f21adcb61955680d300a429b80cb1daa389c75680e90a5614240348ec7111a02a44608ec080d3382cb488b191cdd00a601480691daa032e2c493ca80d300a47138ead0caa129c2958523019a01a40658ec080d303a428484e500d23ba405280ff01f23aec73796911dba3b1c0b0859c814b09fc2b680a4819b1424445885911365a447548e6f2a7603e4773938515ce3a94b6383e719d901a645180a91d7609a434c869500d23acc9cd82411d6d01a634c869300d1032eab583a9150101fe0198e0b13aa211473780eb16323aea034c2a3045641cc42e80b68053389c0148ebb00d227f49e58ee91daa012c26880331d5a03a403f8ec1015303ec052cedd0bd63a9203fc15f04d62bba034ce2700523aec705853f1d5a50cc2ac85550ac2157c76a8e6f16a2023c034844908ea11c47608ec902be0714066406987c23ba406888f710d254ca014c5b90066139470580eb00d23ba413480a5005201fc76a848727965b242c8855d0ab6154c6258e6f0576084c0228c8d1d823b740b18e928137023c0af8467038e033203fc26900fe168c29f8797013501fe268804b0d2a1a4c3c586ef12ae2564035893f029e068413b8ec123ca3b72014c069014a3ba413480eb006601fc07c85931d5a39bc022808f27963b5426880a90b9221744348ec1015e0a6c64680290196295c0da81471d4902a6756956502c23b72052cee904d203ac34c86931d660a8c115907310ba029404ec0f90139029634c86931d6608ac839885d1142255c44b89031dd21a540528ed509a20344377853f0f160ae2052c1f90ff65a5c0ba809d862a39ba04dc6950d26134406893ab0ddd01a632a80231d5a1a6434980691d660984115846d01d6023644c88bd061901a6b22848b11e90096ab58a8080470a6c1518a051d65002634b8695099e12ea003c001000e00940118009034601a40d48ee280d303f4296819d03463aa470584e50c5a01a4393872d05a214bc0798e6f06d614fc75681b901c6544c811888b141a3b72034c1a31c1601a404d8eba80d3068c76e81a31c16027473780fd0a5a025c0468068813b03f429680972ab6158c2ab82b920ee1e0c72b409b81fa14b404b84e5058e4e7471f8b170f120daa04bc737057e0c5a046c1a30a5a139407e82cb140a3ba4abc8c8d01ee) (ReplayFast.packedGroup 6 0x26c71e8f3301f2388c011902303322c3471740299146008e44590108037057c34c8695006603a400d80290046059406480b11fba09740359013045e40940cc8f39037a07f444588a3008902c60af84672022222c44688a31d8e026c0cc8f3702f21aac44d829b1f4e1424502409b84ce1b6a035c0490d321a54267884f11560116aa78b628047057c77c825d00463bf4233825d02be1a6434a979f2021008e07486990d26008c14d8045058208ac77a40458d321a54aae40238d321a541f08449004500a600d80e90066057cc548029008a01ac77e82e51e1a1144102888f16b202c478a406bb1523bd401486990d260a8c115907310ba58540cc8eea808b03a4019815f0d321a4c0b280c91e6603e40358199008a0a8c115907310ba585403fc3151ce9011674180451e7206e4506968d1116133c8119013158a121c29f954480d7059479980f9019262a47d58e7f00d6023c70880e90066057c34f8689111e3eec5ac839502963f1a014c26301b23bd40b280c88037006c131825d013662a47e6401b80363fdcc5480e90d321a4c78f8fcd02ca0324799901901f20a8c74e822b011e551a00dc6990d2a01fc2ea85d11e3e0594064901908ce06647aa8091003609e44c88079053603e44328e9c8037406470f801b1f9a00a4151815b20d501fe86a8f1e809701a403f80d3019a03a402581991e6e0384460409b84c6099c7d38fdd011b0b044c8404b80d2034c066804b02aa62a417280d9011a02dc0e181bf01c6119c04d901081c73ce4812953b1d0502de0aa98a905ca036404680e903fa026e446889903321a6434980fb1e710236074809c80d7066479a404bb15203340698137075201ac04680d9016e121c36a954510fa183429f809b0096385424180ff01c5026e7d58e7f01363f5a06cc26304ce3eaa05bc5eb2026012c7e3408da03202347e6406bb152034c066806b20d611441b680d903323d52035c0e9026e0ea403588971132003444685eb016e386c83280ff1e8902de0aa8451016d01ae0748103001a041c2f5806b01e60f8417388df0892223c05886011d29041e09b83a904c617ac7088f3501fe3f1a081c15511b6222c07982631f7611440e0939281e705542f5806b07c211241d9836706da386c0a59064819b01fc069815507523d9cc548f6104c63e440798f6d05ca3df41b6810311b6225c06641039c1e04dc0068f2f01fe17ac7c340ff890e1b440a5957301461b2c59f40f3b1523d8434c8693054608ac44b800d01ed034e731807f1c7a02c42f58e5881631b54614407f82aa02c4451888b00fe034c0a68e3281a702c445580d301e603da07dd1611e6903de0cc8f2e81e700cc02386990d2e0244085884281a702c4451888b08ce0554808407f80fe02c4451888b1c823db407488c080ff02c4452889904ba1a6434980d31cc63e4403f844907c20a6c160822b1f9901fe05888a31116055403f40d38162228c46d88a511320dbc12e8155019b01ac06983e080d71ea407f86990d260a6c16482b7058208ac70885eb1f8e121c62586d1047101a634c86931ca601a4816806b201a03240a781651e1e03347f5825d06de02c445288a31132236c06983e105360b041158fc081a711241d940cd8192059478790810f52163c2f5907904921fcc94f83e1232e4282058c25d016101ae0358f8081631a6434a92d480d701ac034902d019a222c44688a31d8e02c2066c15f029902c6034902d04ce03ac34c86950d56584c7e0829b133a09047f5406989d2066419b8f4b01be03e47c08e91037201a48118b0c815311bc4bd406991162834840402b907a219c58640098002001c002800900564034034908080d706647a540699f02424426e82691ca61a54349816103323d2c069909104d203ac019897112e6255c0068ec700d63c3c355804921aa3f0457e8fea805700040038009000a00ac0548e411cd609a4719816101de02c40348e2a816317a42f58e67045e3962054c0071cc500ae00080070012001435280a9005640cc86a85d50ba2387c066402b805643542ea85d10162388406640b1a1aa17442ea80b11c2a0332058d0d50ba21754058816101a102c686a85d10baa02c4068ce0f019b33dc5b140b184d203ac034402ba00240e47b980eb005501a626e86950d261bc4482888f041607f2015c06904d2137434a869308da00ac37840a9815200cc058819902d2033407180eb01a23cb47778eeb09ba09a40b095ff2d1a0a6c15180491dea267477c40d181d600cc023815701a23cbc1cb8f5e81a3055c02380eb00661a6434b8091001a042c445883d141a03447d140e39eda3ce477e80e9141a0386006888a819b03347b68f39036e3bf2066c03301d603340e784dd04d203840238157108a003479781c31eb903867778eeb037a3c9a066c1b509ca1a5434980cd1dde3bac70681b9037639c478680f90ac211bc1798ba705ee051436e8239052a11b46d3875b0b45033607580330d321a5c0238157019a02440db810b1f4620f4068c4dd04d22132066cf2f037e39d42f581451e9d02c6019900120723c0c8238f7301d609a426e8047108a5a3400681c3037e3cfc81b953b1d1102a680c8f1f1f2203ac0a981991eaa027600681b72d0901fe07482048097119c0af80e90d321a4c151822b1132597a015c623040900a60f2839125a1))))) (q (q (q (ReplayFast.packedGroup 6 0x106c0c58629218203fe15981ac81b305a4232975701b103ce2dc80c50c5a1a4434181df01e603ee2008233088d03ce95785b9018a18b434885a1101e1e8c4fe86830df655b407495930dce1e0cc7281df0f1638fc079845903160a4c20e88c3035a0bf453590d5047a03ec7688837181a2e2461140fb94da075c07bcbf70c6a2fa2079c44708361e7ca9c81b0818b1e0c31698e5255e19f436786910612167c05c880f13fa0ccc22f835b03d2110c0f5816b0346106c762866281731e0cc7281df018a00b413f827b04e2643417e81eb282900b61a780f3035e06b401680b914e6106caad90b281732e0405c8506805b06bc0d680910f06009c01695c7024e10843a1831d311a15a417e40f382fe07840f1879f225a106c73640c5b1ca092c00b86fb069e12fcaed8e2d004e031420d817f035903ae2a3935081d316e4071c701101e1e0c01f40e187820684348403f8aea09dc18781df2cc600fc29b8b17056a282a06cd8750c51034e348868f007a3c7404940d1885a26b2054c4e10e161ec2049c2210c8619540498583007a1a14321865b1b4a19646e2805f29e6431c6b68c8907ee3d24670807b1bf1024e069809300be160411080d10cb61a1401e862d0cca16ac987894f289653cc86380a917ce2ef421196f7179102a6332862d0b564c3c42489bf01a210a4c7383cb0e3a0344214868500be431c01e94f30126160411086430cb6195433283351db60e9c054931f0bed034e049805f0b02088406886430cb61964342803d180610a431694f3218e0e9c574894d1aa5024e06886430d0620dc02f865b0cb21a1401e86550c5a19940498db90b565f8c21187a4812718b427885ab0c16252c1e680931bae3d248638cd31bbe218c63d409389e218b4305884906ce1df4bf184231e92034c39280930502641c6b240d3a9e635ca049c4f10c162524494894b121a212434987eb0ea251a424c8b1b0e4a402c106851f0212024c14f835106820a1a068c65901a2034cc84805f0cb61a1401e862d0cca16ac30582213212361c6c9877d1092252ca7990c71a8a31a414196fd0eb25f04acf40d380be196c2c0822117ed034602f865b0cb21a1401e8665044216ac6c394f3218e351463485351989033641c970320d1032e3ba9420816f3b4c6a140b5ab265f3c3d840b3a55e088424f868b0af2164433280b319b2121405b8cce816702cc05a40b789de434a05acce31a823322059c3cb137a26e4a2488470f8a50dc66340b18d261fa419e85a710ae18ea057c6e10c3102a66f8872919ba2dc45b68d651f16320a052c5b30925027607e83c8813710bc2694097950241ea04ac7d907c50196233806481231cbc04b408f9032064a046c38d164501fe3f58f1080d716a4870406980e21182032c15f0d61012e40a841e808b312467d914f194500de0228819006e101c1fe8c3a808b312467d83fb194500de3dc8c9480670324407402b978e2f945dd8b2b183900a63e58ebe80471f0c091401b80362efc5d792af17ba181c0418be080370cbc3b092af08263a6c5ee8be117be18d456f400d8f16017a004c05f0d15001e3c18b190f5900160038001000a002427480690036003408681650192008c01b802b200238540cc83372d9e3ce486a80f916ce02447418383203206e4aec81610892654a011c00d0052391c7b9816500663a2407c807904f23ec40118094806700cc07586990d2a023c057885d20e6229c0228fb13152012c7f040458d321a4c08a403385360a8c4c88fb0805313a40cc833704fe037c07c8029015200cc7a28e2f1cea3d5404781610d1100ce86a85d10baa069c019806504c2096c0228455037607ec4459023161a39fcc548e80808b09fc05480451fd100ce86a85d10baa04340b2803307162d8a019c06b027257640da8415132201fc0198e3d00463e9a03fce23004639fa035c69906ce33dc7048e071c2606e40fa4045a1aa0434b67819902ca04441c588b92bb211bc70d40338d321a54120886d2c5100a686a85d10baa0342006c4e90d321a5c0148047001a00ac7b98199066e3cbc07c8e330122042c73c8033107e21a4b21402b9ee605a40648f6c801b00a4274802b006e00340229001011a3ec2022c19902d2032479c8fab008a0a6c4c840379c8202d4723400d806e011c27486990d2e03a4035819902d20cdc06480f91e72270c048800d021621044458883207a12842248367116501ae0a984e920021ea481980a51d12032c2f5903080571a6434980ef00d600dc130802b0546008c115907310ba01fc04ac1991e7d01fe2748199066e03e403f402b808e13a434c86971c8e066419b8e2f01f2042c7118095005501ae0358e071c8e38e435b967d042a27b44018b6680d703bc0a9819900d60a6c04e89911e6901ae0cc84e9008a3cfc79a806b066e1adcb3e88a501f200b47638e752b1e1424059406b8d321a5479a98a91e6e012e12d8240808b003442c9614805313a47818e2b033205a419b8eeb019203e47778efd1ce206e40118ef513220a6c12240238d321a4c13082a32a961aaa00dc0690096006c777816501923db40b286990d26099c7198f9101ee058c0118f61054608acaa484c8804713a434c869504f21adcb3e98a91322007c0168f67053603e4ac7804904b239e428495428037057c00d8e2b02ca032472084670052) (q (ReplayFast.packedGroup 6 0x54ec00181e72b51000e00d98752d3623d400181df255e054400b802f24d6471c082904d24be02d43ad8006805f006c957802f24124c2495b922b08da09a4077965300960292017c01b255e00bc8d8922d244a11b402384dd04d260b2017d609005e483c97e96710bd64c1a017c4dd005e476c95896710bd64aca017c26901de012c8fe846d2ca5005e8ce9177234246248b5916f09ba11b413480ef2ca5003ec86802701a616842cf8071007a5a6c47a8003001e00ba001c01b255e00d401c8003233259c400b400f81a616842cf80710a9a059c0078ba7282900be01e969b11ea006c9578151005e4c24907927122c64ae40df8c4308da080c44790a50bd64c1cb388f5b1ff64bf2017c03d003600bc134826504be49ec50b9298805f006c01e809102a2153406992af0f1600bc621804b00aa5b4436386f309ba029626b92f68123011c5684055807a310c0a884fb1e56508c448805529121304b904055a2ba482416b92b680971e2cb3880b509f61a8c8298ffe805f054493586b3247e44d426e80e529123eccb38887e804f05a406985a10b3e16441e480712d3600f42a6802701b21a0c0b480d30b42167c01392af07925a6c038803d01b2153404585910171009e95780d30b42167c038803d02d2068413b8575174e15341e48465321a5a6c3fa80270bad006e002940b005e006c002862d0b42167c3d484652d3623d2017c01b000a1fd431692af0d221a2c2d0859f005e0c9c0b4833708ba2e9cc868533004f12ac0138783282a0bf40f5968a805f1fd43ad8fa12c5e00bcab5401b800a18b4540880f2ad61c3400d81330341006ea05800580361bec407862d003600143488045802e2bfc0ef859f0b2212fc16f848d162d001600d862d000a4abc2a480450c66160c02a86fb002e1ec4c3a990d015216842c88071097e45ecb848629018a54eca30818b088d011600d8091000a012c2c1862d31ca005c25986fb2d364ccc6eb877d008a034a048d6a70035015607096a68097001431698e500361dfc37d92af0bfa19a402586cf064a03843488417090242742c8841d081a33746418dd71cca3592025c62d31ca00142d5801b0ffa3e846f88aff047a012c691842719ba1a4c3f6833b31e1012e76d801b81a6012c31698e5000a006c6f992af0a9215e42c88dd709de19cc9c390d2809718b4c728005003637cc96985911bae12e43bd8045a55e00142a484ef0c5a639433980e11b3a15e42d0859f0a9601c43108d23137a0f3a00dd2af000a152431985830096006c01fc67d0a99006e3168005255e1524319858325a601142cf85a10096077c00d969b0a9a0cdc30d861d1cee06bc04881ac8037012c02295a9000a4abc2a486330b0618b4c3e801b25a615e407080550b3e168426281df007e029438687a30f3a390c10c82950a9a02ccc428628816706140c5888100150296c3a86290316111c67892e925c217ac8fd403f8b3e16843168005255e1524319858301c263940ef89fd0f4e1e84232803f0a9a5f3c0528629165203fa052c1850316187c0058c5319e20c7c052828f08364b32022c62d000a4abc2a486330b0661f4969859f098a077c3c58783019e598c05a80b30892105c91494c3083a1a2c40787a3008a230c71f87410c3e0bf453581ad047a435453681d718222e2460240cfa55e27f440740b3800a4abc2a486330b0618b4c3e801b25a615e441b80559b123664277867321a5012e3ff862d000a4abc2a486330b0661f47d080d30b42167cbe78071098a203c2cf85a100e22aa43c18f1d0ffe63940ef92af13fa1e8c19986e70d1601143a0861f1fea012c17e8107025e0422022c7a30f0639dc05282a5052203b200dc62d0d2218b400292af0a9218cc2c1987d0b3e16842bc86e1101e5a6c03880e12eea43f421d84ef09721de441b8cff17da19cc12a958d31cd0016067862d064a038424080f30d161a442c88683101e1bec332847f083a0fcc78e98e50312105402a85c10b8616ec2df80050036011405989bb137243244298cb4816761ec533401b819e18b43488591064a16e40708481082a01542e183f30b7e00142dd85c101e61a2c3418189101e1bec370866508fe107407492af0c6a02cc78e81030036214cc77873c8207344476f8d0a80b71e0411a4055819e18b419280e1090203cc3458683101e1bec370866508fe10741f98f1d01d263949578189020618d402a85a71e3a042c688805b1a15042e2d387e70216006a02ac6930d2a371a00dcd4700aa006a085c73d1ad20a0c5d94103808a3e3c2d3810312ba214c666921f19cd040e49889b90be661ecc4540f3819e0c94316988f01c30efc07040cf81e6033c1dd83bd0342034a067c10301e61ffc31698e503be4abc40786e7012e1c3434885910342042c1d080cf23b21a0c22c8043193a100420d410b8c5a1a442c8810301e6042c22286828217203c386862d0d22068408192af0b2227f43d1879d0b4203cc3ff870b0dce16e4c7281df0cfa230c08390d5025e0e8c084c24d05e239dc28285030041041e75c87391c7e38b4550841a820718b434540f38c5a1a2c079859101a503ce07485b90c5a031407986830b726394957994d0962040c1f983290085040eca683090f0663940ef92af02060cdc64e869101f61e8c20d8e3f031606b2081c5b931ca5a6caed80d9193a) (ReplayFast.packedGroup 6 0x4a5441c8c87028e35aa05cc457267a196cc72802b01b64a546cf8cbd004a34f46308da3304e23b4b5780ed1afd015633c868c80570d649ab802b00aa031203dcc131776307403d8be480ab1904bc78113035a051484d814d267a0acc1b5916d09d22094403402b81b6044c05c9759252a053499e812d26ae190455186650cf600ac02a80c52f9e03fc41c8d3b1b12317c346802480ab4d5c062929501b619040a6933d025a4d5cbac80b902262a8c33d861d005604d4292881910265f3ca9d8b7502a245940408a6b10721fc48348025040a1c9c397888d11fa02240ea84830f2e0152044c115088d015631c80fb09d21c3c02a82fe8103022404085a28057109433280c52f9e05242da9069005603fc6b18def12225c0a015c14908da11ac015813b1ac6315c6b884992316089cad9994124ed04ee09d9703223231e209dc68d027637720a4c02518ce350c3468d90826b62fc35d4113822618940cc8994822702e4320814d102619ec2879757026a426c3f88112825b4d5c99e814d252a04b40128cb7185632fcbac8ca52c3a05241ac8cc282931904bac8ca505061a4c3ac87752ffa19dcc738d77137232e499792cb2f1d04b6bac864131ca4a54096883919c904b632098e5025a20e4659412d8d264a54320933d31ca5aa41f990690e8a02e40a68425029e04b4141883919b62f1c3f586770b4e1cf46bb8ca119a2100c7bf81492f21053e41c8c36829b1904962414b884623c4a7c4149ab665654ac041459056613c41640db87da051406d93570029036e0a298cf0cb64cf494a814b067a05249ab8d9f18c2362c14183fb314219fc6d186571afe03b447683d501b60f6a0a5d3571a7905269ab877d028a633c32d933d252a367c630828307f66394b578da31afe13bc0364145828a272c94a98cf267a45140a3c423107237dc4888cde828b272cc67912a828710a4338940082734cf462b412fa67a30ea096c42308522efa07fc0ff10fe49742e191708253169c08841278b22502a091cf1d0079047608e883513c904768748dfe823720d48774119aada13142cf87b0822b1ffc1bf41118fde43c2087c42f231d0436217810b82de4342084c27517f9041e27985ab083101b6349874d00da21543cb8955216904169a098e6820708f4b9640f78cd61c4440d80f681ff21fc2df85c722e903ee7ad80fb25f2171c8cf40fb8b8616fc8cd409b813626e207bc33f085616acc1c86370b565d0a079c4f30972199c45a95b681df03bc9b283b50e064e6a077c6f7273503b645b83cd0d260a0c1fd932d216a3e6c158878f0a16628a074c7f10ffe000c40540d981d234b44e580d917aa153433e8d250b5603a4696867f1a2e00f469788371a0603b468786332fc6107419280e108fd03b607492af1a59036607480d91a5903a641c8d03106a4d5c69740d980364abc687867701b234942d5930f109226fc0748d2f26ae11346818a691a5503a633b92af1a1e006c06c8d250b564c3c4a7944b106e340c19282211abe33d4070842f02de5194a61805881b30d6469781b501b203b4074816d00b233d421794652896626c4e08b1f1a2d03b60768403051638ec78d40ed906e340c78d84150ec20cbc240832b2d0607c411b40d981b22f540748cf50c865e3c68b842f30f626e499780ed082a06c4b8a81af2a62343c96886030c6a0a2418c8d1f2cd21cd47ca40ed80b2609c64f40e98c86062406cc8371a05033e01e8690818b1a44049868e814b574c3fe8a80804b03145fa80a50b7219541848003014600940998332818b1e2c34d80a526364cf45d880a5178219843fc80a917de16ac994803b08ae2fc41f9832717b604840cf833d01762fcc370856e815302a434d80a5017316b432390dd27f606644d140a9814a18f405280a917d61fd42d6881511ea4f7405c8b6719161ff430793cb17962fcc25c801b00064814961836f06da2e2205cc7d3014a02ce0018a8081534d1c052c0a917d22fb40528bf1093202cc5fb87e701ee2f043038bb101720a243c1876103be44242768742817302cc34d40b5821e2a6a052c0a501674a540548be917da2fc424c933d1762169c5e088630636256c5ed94032eb227245f740a9ad5e4abc34d40998cf613fc40a863f0eca56ec84b942f144a162429c9709013204742518b0505220bba052c69b0e02028e001880e804b00945f64091868a600202ad43f088d012e3c3943e808f1fc4bf89329323901166d18bf50b2a330a013c045004e3642022c8371072379201cc5151af100d66338837192500be17c96cb05f500b614482d90e560b32013c8351b25005eba28222801f05a4bab40078cee2042001c0d30b42167c038803d255e009c001870d0f3a1e8c37d98e50a9a00742c881df000e06b471f80170b221a0c0ef80fa800f034c2d0859f00e200f495780270006201438083270f3a1e8c401854d0b22077c051811b000e003c0ca8b950166390a007c18b0d05001e06992af0b42167c038803d00061c3437d859131ca153400e81df002d000e06985a10b3e01c42a6803d31ca00742c8802703be4abc001827b008a001c00780178cfa00b2007c0d30f4e00f495787a131ca15342d095db1c5a106c0c58fd107cd001e01380d30b42167c038803d00061e843d381df255e2ca471f81ac8007034c2d0859f00e2153401e8027001e))) (q (ReplayFast.packedGroup 6 0x203c40584e924a509e619e88ae84ef4acc8ed85eb256d09ce3e586e7100e22ccca68337007a06ba135c0f91186158429582b882b709ac6a8808319de056c78e910284e309ac00d8d508107056c41a80831aa20d9c2c880ce810709c46a6815b106a20dc6a880831a6d09c613885f71a8e1df40ad874f194e20d46a8801b04421e0c139876330f62f7420e922911de352a139c15b137a26e4a248847286e528437095db189909c61358d5104df1bec051426b906a056a00fd5cb059e62ac2528133003d09a61499907013d03de6e180f702e1099634884e9075d0986395873f05a904760d5833f03790016002811c800f00140034027800a009a01ac0050069097e0028ee484bb00147d74037800a00da12dc0050f71010e002804284b300143374231800a08c212bc0050aed0956002873084a30014408424f800a1f52124c00513a5091e00285f8848700143504241800a0eda11cc0050d3508de0028614846b0014599422f800a260a116c0050d9d08ae00287488453001459240e7800a039a10ec0052a2d08660028e50842f00147df4215800a40a2109c0051b5508460028b0a841f0014555420d800a31a2105c0051b0d081e0028b0e840700146994201800a34220fec00519f507ee0028d2883f300146ad41f5800a30320f8c00519a507ae0028bd883d3001465a41e7800a2b620f2c00515a9078e0028c1883c300146b641dd800a37f20edc00519d507660028c1483af00146d741d1800a346a0e7c00517cd07360028c22838f00146a241c5800a378a0e1c0051b2507060028c24837b001469a41bb800a380a0dcc0051bc906de0028db0835700146bc41a9800a376a0d1c0051bfd067e0028da4833b0014702419b800a106a0cac0051945064e0028bc8830b0014670417d800a30e20bcc00519d105d60028cc482e700146dc4171800a373a0b3c0051805058e0028dc482c3001468a415d800a33320adc0051aa505660028dcc82af001463b4155800a32220a9c00518f505460028bbc829f001462c414d800a32420a4c0051925051e0028df8828b001460f413b800a377a09cc0051b9504d60028ce6825f00146b9412d800a348a08dc0051be904560028d9c8227001466e410f800a320a07fc0051ac903ee0028dd681d30d84b33821c8043014c14b84af07e2140c282834b004100e6002811b0071036e002877d26a23d4469a40cd8772465c21c85ee817302e4066801b188d03360028835189102e60028c49017220d462340b9800a312405c80cd0efa30fc2c88779188a0c9437d87b0819b00146248837187a020c06c80cd0b3e168420b801d083a10f4c308bad07e619745c940cd800a312441b8c3d02461a4205cc8371879029e3f687b2814b2eec5f28bc7067a5622046c5a70fd64322044c64919160d1c1a2845a80f70cf421783d680ef1a543bc97d2808f0cf4bec403b802a0092015c35b0049001694a881326ae1fc4b5780050ca6437418093af064e1c9c396872f0ed65204348806d005600ec0cc84570262068c02395b300ee0ebc3ff8b630c9a020433f8561004a0e240e8407789d2200caec83c928e203e412880a700420134a2b808d0dbd011e00286532d5e4a543f8832726ae1a44180845721ba0664015948110262a0440789850ffa1ffc5b184e9008e168c33f8561004a02240e8403b82d20294578402b907201dc015803b09e2001432990dd07e64a543f8830100f61b2422b8d712902108c14186650b564e8c0878ddd0cfe307203dc077000a194cb5792950fe20c9c09093af0ed643741f9830100561a4c3f6807b017203343ff8533092a4cb422b895b19f216acad540cd844e1fb454083af07521b8446683648173115c62b407b80ee00ac211833d0b5619a44be88eb137651ac45d4077800a194c01d93af0ed61d1486e83f30fe20c0401584572902199441c8cb330fe30dc21182830d2616ac50e8d77178e19fc668406d87c26504407403bad5e1092002d6af084a4d5c015929509e2001401d84571976365c69d8b07267a272c62f8d9b05061dd4036403ba52a00ac9ab800509e21fc42d4862f00ee2bd457c8cbf267a196c01d89cb08ae1fbc784805931020fcc69f82830eea0cf4bb1816f02e605c4100959c80ef001422b84990ea200ac31784f10fe24d5c03d8025002a01dc33280b9121662ea05cc5a912aa24a4a658b1b06a225f203bc5a90fe23d9403b946912921ffc113844b0dea04ba03dc7eb0d2616a43388f6500ee51a44a488490ffa1ffc49489bf118a18ac58d83cb06a23302002c00500f600ac94a84290ce23d944a78849289626fc41c83cb08ae02e458391be81731fc42fb87fd089a01dc6b8407d82de02e2002c02b00f64a5422b8b0726ae1ab4b57807d02de02e431680051072033466d89111bdd01f622b89cb01b501ee32d807d01d201ea076c67f0d1503a641c802b252a0fb4834876b31ca1fc40748cb3186e61fc53a8a71050619a426d40e98b5227244a58949129e0f34a2580e910c61bd409c40e98d9227e46b8407bad520fcc834876b31ca4a5422b883900f62f1a06dc8391ac501f694a84570fe2036c07487ff0cb620e40668cdb1bde358c211807c81b72c1c01592951396196c41c80cd19b616ac6908def044e1a4c3f69528817319c48df944f0bbd00ae9ab865b0172115c99e98e50056) (q (ReplayFast.packedGroup 6 0x19ec9a898bf137a4ce44af800b0e8a0c94239830509861aea04dc0a7064a10d41188775014a19c40d381e9022610e412d821901364d420d3c3250462069c21c8036834f19c43ba832508e61074182833b26a226f44dc86bb12be4cbc2bc880f0dc21e6c38b874d266a053a0c6c5ab00ad02ce0c4818b103e0b6a053c325106a029c61b83ff086a4082053c40707fa10d462b40a581de10d423880a7000211cc20e830500520c6441a8bbb17ca2f1c052875705061fa419e88ed11d6512cc2988b713820abc7cd8c1d096e30843bc83cb0a1a25e480586650bfe30042d29097182d029e11a832f005220d4a4a8be4812b4fb4b52819929e61fd414a85da80ff06f4027d3ed035500ae23f802a802700f40bf84430026637cc328293102e033c027946103da0c8453984fc809f05fc22198df00265c7414b80cf0af20c24c32804f020207dcbd380952ab606b409080b3014e070c1058213045a01fc08a40b38fa61f2c099845c814305d410682270425013e02781f72f4e637c009817f2e3a110c14b80950fa60ce4c3280a1106e162c059859881430fcc0da80a1031a1fa441b89f31b01063641b803a81430fcc5c7878b014202cc15640a18fca27ca027c17f08860a5c332804f03ee6194150404f8526063440b83132186013c3d3940c812b1f4c3e584430f060a4c48f85270eb6436c86f8ba5012a028418140a7814e0654c6f80b902fe5c743e983390f965e9c1f981f70202006c7d081fb03a203644bf9403125d029e0bf971d0fa60ce43e597a707e6637c0d389b9263a4f7c0fb80a700363e844bf814702aa24bc0c241a7884e61ec053c42702fe5c743e998df088607dc0808153035207c401e85ab00363e8483880a70275008e3ff80230c120e720d2c4150291064e3ff9563203a315450d84f8832317dc0bc83fb0299059e0c8802082a3088c99998fc828b20dc1ff8c6681fb03bc11c40f58b4e5fea077c0f5003603bc012800300e60884049864304a22aea07ac0a30f52034a077c0a3000661842068f1d019e000ca36841d01de61841f980290e0239cc37d8123255e006c37085790b221a2c032866501ea03f4391828321a62ee207ec52116a635dc5e140f5977e2f8430c8bae80e73dec924846d2545016e19180d70a7500a602d841d005201cc23d946d08fe1aec13d87ff03d610b420681ce80e7016c01481cd07720efc1e08003032607040f580cf0a9a0a9c332806503ea43e40ec405b80e6402402d8029039a028c06781c10a9a16342cb866500ca059c1e589bd0c4212e4414407380b61c2c27486ba80b700a402d81eb1e3a4ff41dc91972012073c0c987f3028a4a5c4888151082a120202dc1930052073402d880f0dc2261403983cb137a5124a1b806513760cec06e81d901ea078c2d5897d028a1c04384805f11ea1a4409982a681eb016c19d8029039a203c4c28073079626ec06e81d90dc226f4a249437268e0192039c0071a9e097202dc367078200740c980f500ea1b8401481cd0ef201cc41982a504ba016c0e040738ef226f44dc9449265e50dc3668065047a035c2f2807281eb064c19d801d07820ea41b38029039a028c0e082a5137626e446a80dd265e0ddc0ec823d03ea179403a80d700e714ec0a896f7039d00a63fe8029100e40243fa81eb03b203d40e7842d0b4e01ca07ac0290ffa193a039c7fd0052201c3f981450d26064c80481eb0676203c1d487e308965b5c4dd823d054a2bfc0e0402983261ff437086fb0dfa1be40e081450e8e1fb401493fd03d60cec07a82a5137a26ec1e6897d216a1aa40a8821f00e62a040d2407388160f0400e807305a603f435d40f5832600a49fe81eb06761be40a286fd0dfe1b8420e8787034e0ea41e08075278603d423b847d02a20fcc56341a78a3200a637c81450326073c01483b9232e069c0a88911083a31520d3d7c90053064c0e7833d0df205143f686fb03821d1c37e86e10ffa07ac216891102a20a944de89bb079a232c4be86a90d4e169410f8495005206962d381d880531fd454083a9078201cc01482610bba0fccbe140298fea175c3f08029034e06945cd821a854b1dd441982a38cca1532140c18b004107d6032883504ba07d40b3857d09de1d2c3c58239299e07ac15183af101e1f4c3fe81cd0d02273414089bd30f6107421681cf1d6a306a151c239299e1fd4032816709de097437090d3039a1ff437c805f00121a0c40a85ad1f0606244c5427785060a1a0fac651106a1e2c03281930fea08e4a6783eb03d6073419d869503ea05143f68d6f12d2257478088092b0507d6328864502331a0c345406583ea20dc41a802518160c94957801b1e3a2fe41108bc514561d543f482a3180e0a942b987f52816021c051915102320fa4370870102423ecc13b83f3181231fc05d8064854b07d441a8c0b106e009411092af17f20c9460280e1101e1204370870107e6350460442a38bfa19a42d5930f0d06252485e900a853f20dca678024853b23848419116852b4fb421f96a50332061c244824d0a01096612c8cbc852319fc004428fa7da0952088c5a70cee0442046c69301190a2e51a93cb28ed0a1e21687bd27650a16234854a817b1fec2538463017a175a077c415065e12043b0832f1d360a243c195db30e25a0cb74833101de5fda13fcc170c66300213ec47f04f7) (ReplayFast.packedGroup 6 0x267460e804f13d61a54610402bb0ca00b4318862d0b72029cc6880a51ad600b43f38e5519be169c1fe8047137261ec55b8dd8802f005cc3285b90056029e21e9712805700ac052c3b90dce2d941dc87ff21ca00cc35d402b805a00ac66f8d271ad602661fe948e805700b4334802b194233e403fc33d07fa2e3a015c669005a521c5c783f330e200ba00bc02b081a072460b85a9078a00b43f393fd01562f1c19d80170a222e3c035840710662eec20e94b4805700b45f28bc707fa00ac03f80aa80572f945e3833d005a0ff43ff83b9269a1074a5a802b1776042402f407fa91e00b203dc40d0165017e01687e907fa169c03a803f0b720a6c19e8c1d00be26bc06e86111841017e016803f0fd20ff42d38075183a0cf43e2805f18020264bd180650dc21be41cf8c2080eb0cf4c11405f805a1d5c1fe87e9104618c401f833d182e63446fb98272f4623ac37c80dd1bf5013e2d3883705061d5c19e83fd0fd2215c39e88b1118e5b04155836306ba0494474403f844e02c2018c031094e19442ec4031a296129c3fd86510a66202c9b0833702d2030408f402fa0420ff41ff8c36805b00bc01681a3006206040e040318cee00c40d1802d809e06ac017816d005a06dc21183dd067a076a018c02f0302070402781ab006205b401681b7007e06f40ed804300f6052c47582492d56353c0dd85a50de9013e017804f0316068a027c03f037a00c401681b7009e070404f80950492046c0a181710b121aea027c17f005d00c6017816d005a06dc01f81bd037200c4339804f034616ac7a684292fae0702027c031031600ba018c1b9005e05b401681b7035600c402781a30cce13ccadb8849137e1df42118832809f06040174031838206ac0dc802d036e19d4017816d0efa052c0ed402f805e00c4334867703460f0c0e04031805e63fc01f81bd034600c4222804f034500c6017807f005a06dc027867f0061013e0e0803f037a013c08681da805f01fc01f81bd03721df433980a7038220cc4de89bb13721884499932f00be06ac03a8445014a154406381ed005e04dc46481a280ff00b40db803f084601fa053c05f03561df4339802d036e10a441989b9265e4f7c01f81bd014a18dc0d181db21b2022408d40a5805a06dc39188bb03b501d601f81bd096612e4988819c80bf00fc9f681bc805f19f402f402d807e06f421c80750382076c05381ab085e0294016819d2f92558c0a486e1326e5aac0dd402d838210bc33b81db079626e49979827029206941448319005e00b2052c0750382029c0d5842f014a00fc0de823d04a609340ce8b89080606e2053d441014b01d40e081db007e06f40d1810d27fa06aa03ac03f037a10e43ff83b900ea12f404dc27d0d7501d601f81bd03b601d43f794cf023501d60ed81b90ce61df401f81bd27f206ac1dc85b102920a0c19e8075034616ac279809103765aac0ce949f0972245c2a585790d75024634997e080eb00fc0de804d8ffe10e41dc809103a500fe03a81a30cd200fc02681c102fe0404221971d30ca06e40ed83390fa606dc3be83cf09e60eac21389bd1376188446a896b06f208f409b81ed018e154425984b9033a02363c386de80eb00fc02681f7038100fe03a817106ce06ac216811d009a070404681db007e046c32a9077281615340d1867f0b560f740dc816d30f64e8c4dd8149034a25f40d881bb14760daa01fc09b085a00fc0dc83c330b62c9c0d1403f885a0d9c3be9401007e068a046c1c101360d9c0d5811d036e02340ed409b8cd219cc0d183c3037102360e0842d011a61ec14881b8811b070421689bd137626e431088d5265e43644b588bb29f2046c11e871d0e4605b4c418655034616ac4be81bb13d60674a05868b0af219fc98681b880eb01340e081ab085a02944dd89bd28920d9c08e80750376026ca15811b033a03740ed4075937606ac03a808d02350296c3d973d037101d603a89b881374d749b0819d0dc250dc9f481b880eb42140d185ab16ee076a02dc6f928ee5cec86593cb133a16f2026c1db00ea046c02d804c80eb0cec2188677027a169c3f794b9033a1e1c03a823d2872234c46a885313761c6441940758ffa27ac36f81bb09662ddc11f405b867610c409e9347037252bc4de89bb289223541bc83a915021ff440797b3033901360d182c5035610c433b813d036a0d9c03a8435081a48ccae293f3292e061c02687d323f2207c34188f504ca016c5408337075d01d60db81db0b5610c433b813d293a089446b88d5037624dc4dd85f5079612cca3b819c80cf0f04005943500ea1a443e587d32bb9017e0c081f2800f088400340378b3e502a005c43d013611c400581b3064a017a005c09b064a11c4005805f0361002e8ec8037014a11c417589ff00ce029c13a8473063210d417682e12db22c7440a861f00162494073880e80cf11cc01b80a508e24764175914704c6440404d844902ca0d340af8205145e223c03388df037e0ecc1b782e5227d05962398037014a11c48ec82eb228e46ec238844905ca082491a40a7a46244e40df91ce81370bac01b8325014a11c423986bb00be00cc04d816b032e0a7204dc47102ca06bc21c8a4e806f0c6423980371502502ca098133006500de0538325086a08c43ba80a508e6026c12b864305da0b8421c86bb0d1600dc01989850cca)))) (q (q (ReplayFast.packedGroup 6 0x619402280050cda633421e8005005a00bc61b87e9295613ac63a4045802e633464040418a7e00142fe8683001100860228021005a1d5c14d800509e61df4042804d0336000441b80390b5600ec14187e9008101360228005004200b411c883700761fa432a817f31ae5c74062823700de01442b8852d031d0086010802c808b011400286670b5600b40268bc70fd2101cc6b829f180202ac32883eb0676217c610404db0ca0a6c002802d005e013413b8cb3087a1fa427598d701050136a678005005a328421e87e909d6635c6894045805a005c60998651ac60a0c1ff8287014a3482010c837080e00ea002c021008a001403f807b0109008603f81b5008a001440a804d06ce1fd431e9347022e40bc7c1808d01320084a9f81c900a6596c39a83df13021ff420881310266116c074841d036a502c036826b05fa3b4411e8027171236b204cc00503160112046c00500fe01ec022407f800a0114015807f004a005c29e8c1280ff011400b808d30ca366a022c045000a01341b38017005a405403f8c1317ca16b431e9347205e0cfc0a8985f00ca048441989bd1376512446580990752026c5e34099802e304c540880f0ffa1b84a1b8c2080ff001402683670166013409e809906ce011480a807f009a005c0168d631baa0cfca5789bb137223549978379288e0ea4a618c8081371fa41fe835e80ff0114026813d06ce405403f8d59295e26f44dd944911aa521c1bc83a91502203c3fe912080ff0114c7e804d027a0d9c80a802d067e026c03f83a906f233441fe808e80ff026c04c804d005a2a043fe807f0ec626e49979447298631e204dc04d067e04f404c8367008a405401694af137a26ec4dc944911aa4cbc1bc944707522a0440787fd0dc2002ca1b8415191d02660268367008a40540028815002e111c121823900721fd431e93471f06045c01393cb067e00b409e91f523e247dc78685e31036402c4dd8b1e811b41dc0024045800a41dc042800520ee029a002c02d011a305c0028045299235aa022c02d106e368c0228cde800b02646b5808d182e0134002842730ca368a002c0050132023460b8d6b086e11240bf840d244e49340bb88871e7502660468c17009a0d9c04c80050a9a19fc66f8dd927462b8a04cc3c5009a0d9c72a408d99be01340468d6b067e10c433b813d002e160c01683fd000a023c1bc83a915021ff46fd80d12986321a047c8d311aa4cbc4dd946b27650236016808d011e1fa466f408f800a0ea402684310cee005c2c1813d036a0d9c540880f0dce1ff43708dfb0d2a0f2c4de89b9289221bc2028369052610d478083f10bc642dc8fa408d809a10c433b813d000a02346fd83cb137623541bc833b19bd023600b8583005a1ff40468a810782127c1df82a6811b1ff402684310cee04f46ec94af13762354499837906f61efc11e85f509660232026c04d1a4e023c00b94cf0b05023e002804d813241dc04c804d005a02ac41b80a90c7a4d1c6c8808f0686322a047c02d1a8617346458339068e0d1404786d3223902660268085802e1a74016404d809a013c055407f8efa1de46f0407584760214292826c809f2054011404d802e013483b8d20808b101cc258c86807f169cad54017805a005c0da807f008a02ac0278837007e43a2027c017036a0114055813d0862169c03f802d0fce013c31898d119be0cec03a8d6b081a002c41083a90002631203ac02d07fa01d4a4c8c86809f013c00b81b5008a01fc01687e719be1aec2a686830b12164c2c6801d00160fcc4f98cca809f005c0da8045015604f403f802d0b2a02646b5804f081a088400595a923d5013e00b81b5008a02ac2ca807f005a02646b584071349011602285a7002e01fc01687e7009e18c41dc800b07e6026c2178eaa813700b43f3801700fe169c022804f0772002c1f989f3082a4ff462b815b0eae2d1c6ac8589093d013e0168cdf27fa35ac1fe8075009d011603f802d21d200b41b38017036a20dc27b8cc307e60434022407f80fe190c0c58021083a08cc00b807b15ee06d42dc802d106e009c66185a730f610fc4dd80ab2962112c6d686111b5101fe40a8017036a01fc04d80230071026e00b807f102a06d4058802387721ffc21c802304a6026a058c0170b4e00b43f380b1006a051403a802d106e330a058c0170b4e10bc01687e70056010c661833d008e03d44dc8d8531ce1dc45c6407f802e06d480a80ab005a1f9c0588447007220dc19f85a70cee52e46d680c11b0a01fcc5688eb30de00d2060c08f31a502c600b81b5202a02c42d380ab005a1f9c06089bb196653fc22585f7285635c2060c1b5015652bc6ac80b38cf61532058c017036a02ac01687e7016223aca2589c10b4e639c38c90c88163005c0da80ab0162234c4dc833f027a639c1bc871d07524ecc1f9800a8163005c0da80ab067e190c01687e70b4e02c4bec90b725a2507a058c33f0fce169c09e97d91e022084792407f836a02ac207813d1e1a432202fc0711015003e007800a809f298c64340459dda350a01fc6310089002e240800b08f5005e00b823900560a446c8802d0ce6072c6d1803f007201fc661403f8b5200b431897e72fc6212420e89b32276319ca508cc2805720dc0164017805a005c31686310c6a00ac60b8c0103122f940168bc729322eec02f803f043e) (q (ReplayFast.packedGroup 6 0x6605889b90156017441b85ab0066023403e802500321ccc305816d0e364fb49a88cfc8163026c0468847010902ae055809b011a01f4012801900ba062c0b2883727da02146bd8ebd19f902ae046911100b900ce0468032813701f402880190133010c208881701325584b52828d022e02c408f408d80ce0062042c05100ba20dc65b8c5b0036528203ec0190026014641a805c8033006403e805d106a0424019c05d106e1994a3c86691afd006603e815b00ba00cc012842f010a05bc41b883500a2006c0858019134e61a46c083f318b6256c046408582b600cc012842f00fa017441a883700a235fc00d810b02ca36046bd987b0fca1d3c4dc884702be208a028c05d106a042403e403380fa01740e58051106e00cc6bf405180fa0174028883501e9014603e805d00a220dc0198d7a80a301f402e8051106a0212028c07d088a00cc03e805d106a20dc08580510036360c6c0874f11dd01f602e883502a2056c00d807d024602240b380e1185a10749a685491502203c059956b026602aa03ec05d106a006c03e883702a2056c67e8d7b085a61ec4dc815f196e1fa4a6e408982460384a61407d80ba20d403ac041019d01760ae807d004a19dc03a815b085e026c3ba883313724cbc02e8161021a5bdc0b1815714c6082c0a590d90111026e02e8161013602140ac409b80ba058408581390212082c03a815b00fa009421786770ef20f2c4dd815d021a052c5668163011305b4044854880fb01740b081cb02c616ac03a815b00660574105833d08460494bb38173026e5f8a019c3f50772042433f8b6501ee03cc019407580ba0584beb805d02c2050c0ae807d00ba05849fe820b004a10a433b8157026e042c09c822729e610fc9f692eb00ea4a1a03ec05d02c24ff4068405d86ce01f4213805d0cee026c41989bb11aa52740ae409b8eea1de4095815880bb0d9c03e8449004a0174068803d0135017601281cb02c616ac1b3807d089205cc09b805c824b05b40bf83dd02b501f60b0820b02d201f43ba815d06760a8c41989bb13722354997806702b65bdc0ab8415298661c41d494e5004901f610581610246038400d94c30016055c1f9840d02e2056c0b98127013604940b1807d004905a60b4842d02b505c61f9840d04ee056a033c43500cd05a620e8067881a11f49fe803d081a019c28c416781c2047203cc643008a40bc7c180b3026601e20b2c67b30f20024020415f906e0ff4013415182b60cf44cd414982ea03740eb4145838615f41054117809a045c073414388225a9209bc0d1003503f641c80ef8896084a05ec65f0179013ea6d82d330122862014c06511850096012883501dd009602780290049013e22480fc806f1e2c02740238f16008a002c0370009004e009800481df03bc00241318fee0012095c26f0009036e3c580da824f626c00240818f160202004c78b0011048e0918004824b049c002401b80360012070c0e10009047ec4380048007000c002411da8da0012069c0d30009028e051800482371f34002411787f20012071c0e30009042e7a4800482133c7400240f78f161aea07ac17b000903ce3c598be81d3132c00240e7a18e0012068c78b046d030624d8004816f1e2c1b540b386120012058ca17000902ae1998004815304ac00240a7b1220012052d2af0009026ec50800481332e04002408f83420012046d7110009022e0458004810b3b6c00240839cfa001203fc1df000901ee37b800480df1c04002406d8df60012032c7a30009014e3ce800480a31e0c002404d8ec20012022c70d0009010e18e80048083164400240398b42001201ac3f30392010a00cc16f003100c63368f4c805b059c1f2402b885a023a013c04304b1008632883ea80275f5c0094019a6b60f6438b976c802f1fd41934005804e00640108005002e4ff40158d63085e042c66d402b804e533c00c4027803200840da80170486025401688371986008400280390b9a042a00cc021036a02ac00280170032009c1628d62804f00b40138019002e336c206800b07820efc0158c81080e00c415681ef280d00c6016801719b61fa44f98004805752cc013c085003300840da80ab08620014338802d0caa00ac00c80271b0a16ac09e8d571292212449989bf0fea17d41e584b31b5a51dc3fe824b064e425454040278caa00840da8019010e02ac00285fd005a1534a0586830b26163401a8561003a002c54094130332180c31980f704e1006601081b5000a17f406780190a9900860268021004e0104c328030808300c401080050bfa005c0168041008a01346ea914319a21fa41fe94ab1b6e10f4275404d852200c2022c0310042005c6ac8d630cfe533c2a6404180620a440108026806308e40188be527fa00c45f2802100ca00d6067840d0b26163400e800a8063005c60980050bfa00b41e2829f0156405419f8031180209fc11185ab262621244df8833178e1fa4288403180420194017c589019d00860178017048600bc0108655001219943fa940b0af2010401885af2a8200d409f8039000a13cc29f802d0efa20dc6d485ab0d261d3c3f280451b5a12e4079854b122a0f4c99340458ffa5bfc3c3880b016e341c36f83a9067e60f2020c021005e0024332940b0af20014279802d046e1d54319877d0b564c4c28e894b0c422842017c0210082) (ReplayFast.packedGroup 6 0x80c3c3856f00b61b8489180d8804313c42fe807d042a1dd441989bd13724f7c997802100ae0a0cb7b807702f1015e0a689cd02a500862d58001281619543fa87fd08660084a15880b016e475400c801701f213c45b1861302da0212027c9bb137a1dd41fd80590ace25f2008c415009d003e06184150c5a00448bc800f03610156000840d07e61dd4a10818d03f9012eb7b97b50252043a024c10900e900ae02481e7041e00ac9924007804a004c00080a30006034c09886e100da0f84020811b0442001c55d8246808f05d465e87c713e5004e00080130132000641c8000803f1954076400998ba02bc6c64001906a00040cf81650012007c34986950426075c016c7650515007e0048001033e00d40ba81cb004a05940e1809b0eea007c0e3824f067a044488e98a70229007eabf818b0c2e04549f685a501d60802004c001033e072c01281650386026c3ba8019028a13bc00481d7045e1b1434082132d6e1fcc4de98e701b602d412740098002067c0b281cb004a070c00c81750c861dd43fe87870012083402a81c70316072401680b107be016cc738981042602844de97f502290026000819f02ca072c01281c300321e1c3fe803502ea190c04d8775046602ac0e398e7067a26f44dd911d0c4223540b688290aca12cc10090070dbd000600080250b56026c3ba8175021a071c004813f003213c400f87d30fbe0d0c100825526a244a44dd81150caa15c40778655027e1fcc2a285db069e025a00fd20b29d205b420e81052b6d0026000802502ea04340e388170bfa026c3ba820d0012007c3ff8343008e639c20e80b1030617844f0809529e608f44ce81d70096084c3f985ed09ea18242db822d218a1b0c0ea83bd0e0e035c034404b909658943b94047803e00040ba8025021a071c04f89b927be26f41e6801f013600040ba8009041a009408681c71096084c04a8115139213d400c401f841a05d400080250b56026c3ba8211040e080412a825f00ae4d4419d89bd137622dca2488d5126603f41bc85f507520eb4a2f84cf096e075c0a4949f022a52241ab8353011a0c2c00c80ad05510026012810d038e16ac3ba81c30012080412a825f06764d444dd88d5126603f4a1c85f5047a27ac1174009804a1ffc9f68269068610fc2f0810303ad00062d5809b000208343a6801f022a502c0ba80090af219fc0e1808109e6434c0eb856f0df2084c34987ed216a256cad5834904020a0c14c81c6803f007c0e397d70002007c0e381750fde05fc2dc820d0e9a026c100833b008e107405981c327b6637408383f30f961f4c0eb861104261a4c01f892e808f00042d5809b0eea20cca0089bb0032196455b80d0803f0004106809b0eea0f1400f8217008d007e000820d01361dd400f8047906626e499796f702e9007e000820d05061d3404d8775083a007c0e1973d2e4a12f400c816d03ae1a54ba3401f8b561dd427992cf03ae5aac10986930f6a1fac13c8174800316ac04d8775003e071c00087150e9608ac3c8879300325bec05e81c3022a05d402390d3042e01840eb4001853606d4025800100be1ffc031811528160ebc54084e9077a01c406480bf01f2435c122912480c7017c00f81c701361dd403e81c309e6018c4a589bd2b6e20cc1e88061259e075a031c05f003e071c2d5809b0eea13cc4e681d700c2011c0ba4061883a0352023c7ef1066500401889b9003205b43ed804680bf012c00f81c70b56026c3ba8201042e0cfc41989bd137604044af821300be0454a0080192df6432c0a4405f8eea502c00485790cfe02043cd401f888210440bf828d01e60fba000c04b053606d42d5809b0eea07fc446888f11e6241407280df00c2018c07880f5106626f44dc895f0f361b8400f81c708121104208817f051a000410083ef02ea214c3e983af0229007e37089bb00be080419f810104261bc43f986c7100e05243e8800d003e0452080c9b916ee05d202fc05f0d82084c0ba8acd022903d606f841d2276071c10b805f042616ac04d8775001219fc0ba81c30dea13cc48b851680bf1ffc3f98f7100bd03960728101083a44ec10b810b01ea0356ab180d50dfa01c40c940f58136075c03e81c309e603d4869410b8dc21bacab181d68203012c04d8775106626f44af80f50f361b8437586ed03ae084c3fe8a9881cb039407ac579018903960da81ff111e012c04d87750422081cc6f81c701ea20cc10b81010f3626344c4893312261af4072807d038504063ff81b50b56026c10882070dc2558c1d781d702ea045434a86e9067a1fbc98286bc81eb16ac4de89bb12be24cc3cd86bd08f213442f840f38fa609ca072c4f30ebd012e3cb8799060a0a6c2d5809b0eea0844103807d038613cc86981d731be0a240e380f31066246c4de89bb018e188446a893326de012c2a5823d040212d419f837704ce0394a2f945081e71074a5b821681a305d410080fd06761fcc8a597711d3e0522059c101042d027e04f81d681630a3c12740ab883a44f4127409b8cca19a4a3c819e81031fd4370808126c2084c371967b03ad020637083af2816203ca0987ff01024252046d36126ba1b849f481d7045e21ba027c319009d02160d8846f03d901f633f800880bb13bc27881a880a301bc05140338caa028c03c81308033014400d809b011a006442489b30109))) (q (ReplayFast.packedGroup 6 0x4cca0940118002001c0918001000e002403381e9021202240708075032a05f400581f107e609da003c001000e031405280410006028c0088021002627f40498215157500460008041014a006c00180a313fa01ca003c001014a00040048007002a00ec0ba8019006632ec87689f30f8a32f44238165137232e458f8ca50002002400a803b02ea006c01980e30ede011c4d481650b0a4c7465c94af192d001e0048015006a001c01340098002028c00080090006029403f8109008a048c08e8089001600440298065011e38fc00e8029003e05ac52781ac803f000401980250246006c86a81990c05007600080a680230004069400980020044004801d0006006c0528021042a007c03980931575008600080a50036000c3218073003f27f4069401d80120044009c0010006006c052822100e627f43484009800201bc000801d0026004437095950006006c052806d04420064ab6801f001213bc0108a21097219cc18892c324ca4a4c2bd857f145d0086ad394a08013000400d801d00260044004401f98ca18646d3401d8002008400881c30efa004c10686e10ce6007c0cf86430502107441989bd079a512485a9437003a084a00fc01103860004370801e80430004009820d0022070c37081c72746093c01281cb033e007e00d806d132e075a009c011003e070c009819f0cda13cc3708001009a039c021857921a6020c0eb40138002004400f81c30efa004c0e3833d009a1b8440a81cb0c8600d4012825d085e20cc88e89bd02da512406080e9286e140c22396ff03ad007e000801300221b843f4801f1a720294037815f003236344f98d411b1601e46c4401f8002007c4d4931d136218843be867330f61074052801909de02a200fc0010fd21b8400d80a500da00643aa8823006a0ff469e89970bed005e0528018801b003400c40118022005a00ec07b03ad005e0008041018900460008048801f0004028400d814a0006000801f001a03dc00e83c1077e07bc00c83a9004a008c00794790cca10bc41a8165102a005c59a89b9265e609c4dd88d5137a188419e94e5017207441b98829018e12cc25c82030022027436c401d803e0094011800f001a51e4332842f106a059459a89b9265e609c4de944900021dd400594c3101e0fcc01586e1009650dc54087fd0299003e41a800d02ca008c00f8025085e00040f8987b137626e446a932f001e002ca6183f302fa5bbc01b8194801f00041d483b9043253940ca400d906a003c00081850046007c012842f0eea003407b98e70232164c2c689b9003a4cbca61982702a9007e0118001001e072c010801f299e20d40c281a903f610b49d198cd02a90086010800f039620d42c18185005a008c03e8835001e07ec21685830fde0cf410e80190e9606a410a805d30f64e8c20c89bb02aa0774566859b028d00b60e58023001e1dd4b9e8835030a06a410a833d004207ec2168833274626ec0aa8acd01ba1db40a3828b03b9008e41a800100ce0004007877503d2078440a81cb02ca00940fc8017048207f4c73813d067626f44dd83cd289223541be94e5047a0ea4a61880f029e1b84a1b90b50bee27ac097401780460002007c001106a00bc00b83b90ffe003ca6780ff101651fc3f9802c801f003c0128001002e0ee400583f3019500ae0f8982702a5005e017800f004a20d412086710bfa1dd4000803d0232639c2a680cf137a26ec4dc80170af2164c2c6895f12664f7c00c801d0e963d94005880f29860fcc02a86e1005650843cd81e503fa03fc0a7830b060e16ac09e80870bea403ca45402f80ce0002016c5a9000220d400780250ce21dd40f4812f0d2603ac01181fc802f00bc341400f802e01f42fe800130ca20d410a800f005a07e40f48057123a0cec01081fc805b003c41a80170b5200b427997e72fc62524216803100420652018c5b90fde0cf406e805900021dd401098cd0c22016c05c402d801e17f403e8835042a005c3ba81f1067a01ac419842d00420742007c835002e0004c3285a900fa18bc00c800f005a1c7c279860503f207c40a987ef067a0fec88f87c0805b000400b862f0032003c03e88350b7261942d48775005a07e40f881530fde0cf43a682830122606409d8611038900b600080170c5e006400785fd00fa20d410a986500621fbc3f581e902fa04d43a68283005a4b3c0bc40318002005c3178019001e17f403e8835042a16a401f80310c4e00844dc932f137626f400080170c5e0064007807d106a61942d4877500be0f4c10c83d50f6a527c0c8802d009e04d202fc9b903d2015c42981fc807f0004c32877500be07a40a7874d004207f487c85f7005a04bc3498b77044e00fc48a895b12c61b843ca828480bf10b402f80210171017e3ba874d05064b3c02c802d0042016e14182190122036202cc0210405015e34986951ea604ba00bc835002e008600083b9311e203c06680f70282032200bc001319a019c03e8017025a03ec07f811320de043a00bc5ab000217f403e8215319a10f4033940b09d6006411484f1004207f40fc814f002e17dc25c89cd105224d44de89170bea4ef49dd83750c4d005e000806703fa07a419d86550f0e10cc2b7805b23aa1b8400b812f2b7e04841f980ba80430004c66843d09d608a400c85fd00fa0854010842d032a074405c82830d02) (q (ReplayFast.packedGroup 2 0x143ae801080070fcc001800b000d000620e8007002a00040b340158002048c00340138002006a006c00d0eaa0042004c001002e001c00080490012004c0028cce8027002400080070022000c005840d1952530c61787e70c6a2b040848c9a8007000400140058002001c002865501c2502c54080390116) (ReplayFast.packedGroup 0 0x24c744d4800280030024000987a8007003c009800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40638 : (runProg 6 (evenMask 217) (s40638,get4 s40638 0) p40638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [48, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 18] [48] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [48] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h43 h63 h64 h78 h80 h87 h90 h108 h112 h124
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u107 := (R u43 Z2189 43)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40638 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z3040 121),Z6449,(R u1 Z4 1)⟩,⟨(R (R Z782 u14 14) u48 48),Z4092,Z7270,(R (R Z782 u14 14) u48 48)⟩,⟨Z1511,Z4998,Z1511,Z1511⟩,⟨Z2299,Z5855,Z2299,Z2299⟩⟩,⟨⟨(R u68 Z169 68),Z3425,(R Z6609 u108 108),(R u68 Z169 68)⟩,⟨Z1023,Z4314,Z7523,Z1023⟩,⟨(R (R Z1658 u80 80) u128 128),Z5153,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2442,Z6049,Z2442,Z2442⟩⟩,⟨⟨(R Z384 u80 80),Z3641,Z6907,(R Z384 u80 80)⟩,⟨(R u87 Z1180 87),Z4451,Z7819,(R u87 Z1180 87)⟩,⟨(R u117 Z1913 117),Z5435,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u124 Z2703 124),Z6188,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u78 Z629 78),Z3805,Z7087,(R u78 Z629 78)⟩,⟨Z1369,Z4633,Z1369,Z1369⟩,⟨Z2053,Z5592,Z2053,Z2053⟩,⟨(R u117 Z2835 117),(R Z6317 u80 80),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3174 64),Z6478,(R u65 Z27 65)⟩,⟨Z873,Z4139,(R Z7304 u80 80),Z873⟩,⟨Z1556,Z5047,Z1556,Z1556⟩,⟨Z2339,Z5946,Z2339,Z2339⟩⟩,⟨⟨(R u65 Z214 65),Z3496,Z6640,(R u65 Z214 65)⟩,⟨Z1087,Z4354,Z7634,Z1087⟩,⟨Z1744,(R Z5323 u90 90),Z1744,Z1744⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6084 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z440,Z3692,Z6929,Z440⟩,⟨(R u87 Z1215 87),Z4489,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1950,Z5469,Z1950,Z1950⟩,⟨(R u53 Z2732 53),(R Z6214 u108 108),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u78 Z688 78),Z3854,Z7168,(R u78 Z688 78)⟩,⟨Z1390,Z4702,Z1390,Z1390⟩,⟨(R u112 Z2076 112),Z5627,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2895,(R Z6340 u80 80),Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3323,Z6538,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z940 u23 23),Z4181,(R Z7431 u80 80),(R Z940 u23 23)⟩,⟨Z1591,Z5092,Z1591,Z1591⟩,⟨(R u112 Z2377 112),Z5981,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R u78 Z269 78),Z3548,(R Z6716 u80 80),(R u78 Z269 78)⟩,⟨Z1113,Z4382,Z7708,Z1113⟩,⟨Z1814,(R Z5347 u90 90),Z1814,Z1814⟩,⟨Z2609,Z6125,Z2609,Z2609⟩⟩,⟨⟨Z525,Z3730,Z6973,Z525⟩,⟨Z1256,Z4530,Z1256,Z1256⟩,⟨Z1982,Z5516,Z1982,Z1982⟩,⟨(R u117 Z2751 117),Z6253,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z711,Z3886,(R Z7195 u80 80),Z711⟩,⟨(R u124 Z1439 124),(R Z4939 u90 90),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z2148,Z5670,Z2148,Z2148⟩,⟨(R (R (R u57 Z2929 57) u59 59) u61 61),Z6369,(R (R (R u57 Z2929 57) u59 59) u61 61),(R (R (R u57 Z2929 57) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3378,Z6569,(R u4 Z153 4)⟩,⟨(R u4 Z982 4),(R Z4274 u90 90),(R Z7465 u80 80),(R u4 Z982 4)⟩,⟨Z1620,Z5119,Z1620,Z1620⟩,⟨(R u78 Z2393 78),Z6008,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u4 Z335 4),Z3585,Z6826,(R u4 Z335 4)⟩,⟨(R u87 Z1157 87),Z4424,Z7780,(R u87 Z1157 87)⟩,⟨(R u68 Z1851 68),(R Z5395 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,(R Z6152 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z564 4),Z3780,Z7031,(R u4 Z564 4)⟩,⟨Z1312,Z4566,Z1312,Z1312⟩,⟨Z2012,Z5546,Z2012,Z2012⟩,⟨(R u117 Z2783 117),(R Z6293 u80 80),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z746,Z4066,Z7248,Z746⟩,⟨Z1476,Z4973,Z1476,Z1476⟩,⟨(R Z2188 u108 108),Z5743,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u121 Z2945 121),Z6405,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u124 Z3100 124) u128 128),Z6458,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),Z4104,(R Z7283 u108 108),(R u1 Z814 1)⟩,⟨(R Z1524 u14 14),Z5006,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2313,Z5878,Z2313,Z2313⟩⟩,⟨⟨(R u68 Z173 68),Z3446,Z6614,(R u68 Z173 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4321,Z7536,(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u65 Z1692 65),Z5170,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R (R Z2502 u80 80) u108 108) 112),Z6057,(R u112 (R (R Z2502 u80 80) u108 108) 112),(R u112 (R (R Z2502 u80 80) u108 108) 112)⟩⟩,⟨⟨(R u1 Z395 1),Z3671,Z6911,(R u1 Z395 1)⟩,⟨Z1197,Z4456,(R Z7844 u108 108),Z1197⟩,⟨Z1924,Z5441,Z1924,Z1924⟩,⟨(R u124 Z2707 124),Z6194,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u78 Z634 78),Z3826,Z7114,(R u78 Z634 78)⟩,⟨Z1374,Z4642,Z1374,Z1374⟩,⟨(R u112 Z2058 112),Z5598,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6322 u80 80),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3206 u128 128),Z6484,(R u65 Z31 65)⟩,⟨Z885,Z4148,Z7367,Z885⟩,⟨(R u63 Z1563 63),(R Z5074 u90 90),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2346,Z5958,Z2346,Z2346⟩⟩,⟨⟨Z228,Z3503,Z6646,Z228⟩,⟨Z1097,Z4362,Z7645,Z1097⟩,⟨Z1760,(R Z5329 u90 90),Z1760,Z1760⟩,⟨Z2582,Z6105,Z2582,Z2582⟩⟩,⟨⟨(R Z462 u14 14),Z3710,(R Z6936 u80 80),(R Z462 u14 14)⟩,⟨Z1219,Z4497,Z1219,Z1219⟩,⟨Z1961,Z5486,Z1961,Z1961⟩,⟨(R u117 Z2738 117),Z6222,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z698 78),Z3873,Z7178,(R u78 Z698 78)⟩,⟨Z1394,Z4716,Z1394,Z1394⟩,⟨(R u57 Z2089 57),Z5639,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2904,Z6350,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3337,Z6545,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z948 87),(R Z4256 u90 90),(R Z7440 u80 80),(R u87 Z948 87)⟩,⟨Z1606,Z5100,Z1606,Z1606⟩,⟨(R u78 Z2381 78),Z5986,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨Z290,Z3564,(R Z6733 u80 80),Z290⟩,⟨Z1117,Z4400,Z7733,Z1117⟩,⟨Z1818,(R Z5358 u90 90),Z1818,Z1818⟩,⟨Z2623,Z6133,Z2623,Z2623⟩⟩,⟨⟨(R Z543 u107 107),Z3737,Z6997,(R Z543 u107 107)⟩,⟨(R u121 Z1279 121),Z4536,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1995,Z5522,Z1995,Z1995⟩,⟨(R u53 Z2755 53),Z6260,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z715,Z3950,(R Z7199 u80 80),Z715⟩,⟨Z1450,(R Z4950 u90 90),Z1450,Z1450⟩,⟨Z2157,Z5694,Z2157,Z2157⟩,⟨(R u121 Z2933 121),Z6374,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3385,Z6580,(R u4 Z157 4)⟩,⟨(R u4 Z989 4),(R Z4290 u90 90),(R Z7476 u80 80),(R u4 Z989 4)⟩,⟨(R u64 Z1624 64),Z5125,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z6018,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩⟩,⟨⟨(R u4 Z345 4),Z3591,Z6859,(R u4 Z345 4)⟩,⟨(R u87 Z1162 87),Z4430,(R Z7789 u108 108),(R u87 Z1162 87)⟩,⟨(R u68 Z1863 68),(R Z5410 u90 90),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2672,Z6161,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z586 68),Z3786,(R Z7048 u108 108),(R u68 Z586 68)⟩,⟨Z1343,Z4574,Z1343,Z1343⟩,⟨Z2018,Z5561,Z2018,Z2018⟩,⟨(R u117 Z2787 117),(R Z6298 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z750,Z4072,(R Z7252 u108 108),Z750⟩,⟨Z1495,Z4979,Z1495,Z1495⟩,⟨(R u43 Z2196 43),Z5763,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u57 Z2953 57),Z6413,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6464,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),Z4113,Z7290,(R u65 Z840 65)⟩,⟨(R u78 Z1534 78),Z5016,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2320 u61 61),Z5898,(R Z2320 u61 61),(R Z2320 u61 61)⟩⟩,⟨⟨(R u1 Z180 1),Z3472,Z6621,(R u1 Z180 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4328,Z7544,(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u65 Z1703 65),Z5185,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),Z6069,(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2506 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z3679,(R Z6917 u80 80),(R u65 Z421 65)⟩,⟨(R Z1205 u23 23),Z4464,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z1937,Z5449,Z1937,Z1937⟩,⟨(R u53 Z2721 53),Z6202,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z641,Z3830,Z7129,Z641⟩,⟨Z1379,Z4677,Z1379,Z1379⟩,⟨(R u112 Z2064 112),Z5604,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u64 Z2870 64),(R (R Z6329 u80 80) u108 108),(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R u63 Z3221 63) 64),Z6505,Z35⟩,⟨Z903,Z4166,(R Z7401 u80 80),Z903⟩,⟨(R u63 Z1572 63),(R Z5078 u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2354,Z5966,Z2354,Z2354⟩⟩,⟨⟨(R Z250 u14 14),Z3527,(R Z6673 u108 108),(R Z250 u14 14)⟩,⟨Z1101,Z4370,Z7663,Z1101⟩,⟨Z1764,(R Z5335 u90 90),Z1764,Z1764⟩,⟨Z2598,(R Z6112 u80 80),Z2598,Z2598⟩⟩,⟨⟨(R u78 Z473 78),Z3718,(R Z6940 u80 80),(R u78 Z473 78)⟩,⟨Z1224,Z4508,Z1224,Z1224⟩,⟨Z1968,Z5499,Z1968,Z1968⟩,⟨(R u117 Z2742 117),(R Z6234 u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z3877,Z7184,(R (R u78 Z702 78) u80 80)⟩,⟨Z1415,Z4908,Z1415,Z1415⟩,⟨(R u121 Z2119 121),Z5648,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2910 u128 128),Z6357,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3353,(R Z6550 u108 108),(R u68 (R u65 Z117 65) 68)⟩,⟨Z958,(R Z4262 u90 90),(R Z7450 u80 80),Z958⟩,⟨Z1612,Z5107,Z1612,Z1612⟩,⟨(R u112 Z2385 112),Z5996,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R Z306 u23 23),Z3570,Z6754,(R Z306 u23 23)⟩,⟨Z1122,Z4406,Z7744,Z1122⟩,⟨(R u4 Z1828 4),(R Z5369 u90 90),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2645,Z6138,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z548 4),Z3743,Z7005,(R u4 Z548 4)⟩,⟨Z1296,Z4545,Z1296,Z1296⟩,⟨Z2003,Z5528,Z2003,Z2003⟩,⟨(R u53 Z2759 53),Z6266,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z719,Z3966,Z7206,Z719⟩,⟨Z1461,Z4956,Z1461,Z1461⟩,⟨Z2171,Z5709,Z2171,Z2171⟩,⟨(R u121 Z2937 121),(R Z6384 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3412,Z6585,(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),(R Z4297 u90 90),(R Z7484 u80 80),(R u68 Z1004 68)⟩,⟨Z1634,Z5132,Z1634,Z1634⟩,⟨(R u63 Z2417 63),Z6033,(R u63 Z2417 63),(R u63 Z2417 63)⟩⟩,⟨⟨(R u4 Z352 4),Z3596,Z6866,(R u4 Z352 4)⟩,⟨(R u87 Z1166 87),Z4438,Z7800,(R u87 Z1166 87)⟩,⟨(R u53 Z1879 53),Z5421,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2690 u60 60),(R Z6174 u80 80),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z618,Z3793,(R Z7074 u80 80),Z618⟩,⟨Z1352,Z4583,Z1352,Z1352⟩,⟨Z2026,Z5573,Z2026,Z2026⟩,⟨Z2806,(R Z6304 u80 80),Z2806,Z2806⟩⟩,⟨⟨(R Z754 u80 80),Z4077,Z7258,(R Z754 u80 80)⟩,⟨Z1499,Z4985,Z1499,Z1499⟩,⟨(R (R u43 Z2210 43) u59 59),Z5777,(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6422,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3158,(R Z6473 u108 108),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4130,(R Z7298 u80 80),(R u65 Z851 65)⟩,⟨(R u78 Z1546 78),Z5034,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2325,Z5914,Z2325,Z2325⟩⟩,⟨⟨(R u65 Z206 65),Z3489,(R Z6633 u108 108),(R u65 Z206 65)⟩,⟨(R u117 Z1069 117),Z4338,Z7574,(R u117 Z1069 117)⟩,⟨Z1729,(R Z5315 u90 90),Z1729,Z1729⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6078,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z428 65),Z3684,Z6923,(R u65 Z428 65)⟩,⟨(R u87 Z1210 87),Z4474,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z1946,Z5460,Z1946,Z1946⟩,⟨(R u53 Z2726 53),Z6208,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z684 78),Z3837,Z7148,(R u78 Z684 78)⟩,⟨Z1386,Z4688,Z1386,Z1386⟩,⟨(R u112 Z2070 112),Z5612,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u64 Z2879 64),(R Z6334 u80 80),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 (R u63 Z3273 63) 64),Z6525,(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z915 u90 90),Z4172,(R Z7424 u80 80),(R Z915 u90 90)⟩,⟨(R u87 Z1584 87),(R Z5086 u90 90),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R (R Z2371 u14 14) u48 48),Z5973,(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩⟩,⟨⟨(R u78 Z262 78),Z3533,(R Z6681 u108 108),(R u78 Z262 78)⟩,⟨Z1105,Z4376,Z7683,Z1105⟩,⟨(R u43 Z1782 43),(R Z5341 u90 90),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2605,Z6118,Z2605,Z2605⟩⟩,⟨⟨(R u43 Z500 43),Z3725,Z6949,(R u43 Z500 43)⟩,⟨Z1235,Z4521,Z1235,Z1235⟩,⟨Z1974,Z5510,Z1974,Z1974⟩,⟨(R u117 Z2747 117),Z6245,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z707,Z3882,(R Z7191 u80 80),Z707⟩,⟨(R u124 Z1427 124),Z4916,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2136,Z5661,Z2136,Z2136⟩,⟨(R u57 Z2918 57),Z6364,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3372,Z6557,(R u4 Z149 4)⟩,⟨(R u4 Z973 4),(R Z4266 u90 90),(R Z7458 u80 80),(R u4 Z973 4)⟩,⟨(R u64 Z1616 64),Z5113,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6001,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨(R u87 Z321 87),Z3579,Z6796,(R u87 Z321 87)⟩,⟨Z1126,Z4415,Z7774,Z1126⟩,⟨(R u4 Z1836 4),(R Z5377 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2660,Z6146,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z557 4),Z3763,Z7018,(R u4 Z557 4)⟩,⟨Z1305,Z4558,Z1305,Z1305⟩,⟨Z2008,Z5538,Z2008,Z2008⟩,⟨(R u53 Z2763 53),Z6277,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z742,(R Z4058 u90 90),Z7229,Z742⟩,⟨(R Z1471 u61 61),Z4964,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2184 u108 108),Z5728,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u121 Z2941 121),Z6393,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3418,Z6601,(R u68 Z165 68)⟩,⟨(R u68 Z1012 68),(R Z4305 u90 90),Z7505,(R u68 Z1012 68)⟩,⟨(R Z1654 u128 128),Z5144,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u63 Z2421 63),(R Z6041 u80 80),(R u63 Z2421 63),(R u63 Z2421 63)⟩⟩,⟨⟨(R u68 Z367 68),Z3627,Z6901,(R u68 Z367 68)⟩,⟨(R u87 Z1176 87),Z4447,(R Z7810 u108 108),(R u87 Z1176 87)⟩,⟨(R u117 Z1905 117),Z5427,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u124 Z2694 124),Z6181,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z623 u14 14),Z3799,(R Z7079 u80 80),(R Z623 u14 14)⟩,⟨(R Z1364 u59 59),Z4628,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2030,Z5582,Z2030,Z2030⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z6310 u80 80),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨Z766,Z4082,Z7262,Z766⟩,⟨Z1504,Z4991,Z1504,Z1504⟩,⟨(R u43 Z2246 43),Z5826,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u121 Z2978 121),(R Z6430 u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u124 Z3087 124),Z6450,(R u1 Z6 1)⟩,⟨(R Z783 u48 48),Z4097,(R Z7273 u108 108),(R Z783 u48 48)⟩,⟨Z1513,Z5000,Z1513,Z1513⟩,⟨Z2302,Z5858,Z2302,Z2302⟩⟩,⟨⟨(R u68 Z170 68),Z3427,(R Z6610 u108 108),(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),Z4317,Z7531,(R u53 Z1032 53)⟩,⟨(R u1 Z1663 1),Z5155,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6053,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨Z387,Z3642,Z6908,Z387⟩,⟨(R u87 Z1181 87),Z4452,(R Z7823 u108 108),(R u87 Z1181 87)⟩,⟨(R u117 Z1914 117),Z5437,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2704,Z6189,Z2704,Z2704⟩⟩,⟨⟨(R u78 Z631 78),Z3806,Z7088,(R u78 Z631 78)⟩,⟨Z1370,Z4634,Z1370,Z1370⟩,⟨(R Z2054 u48 48),Z5593,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6318 u80 80),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3183 u61 61),Z6480,(R u65 Z28 65)⟩,⟨Z877,Z4140,(R Z7305 u80 80),Z877⟩,⟨(R u63 Z1557 63),Z5049,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2342,Z5953,Z2342,Z2342⟩⟩,⟨⟨(R u65 Z218 65),Z3498,Z6642,(R u65 Z218 65)⟩,⟨Z1088,Z4355,Z7639,Z1088⟩,⟨Z1750,(R Z5325 u90 90),Z1750,Z1750⟩,⟨Z2560,Z6085,Z2560,Z2560⟩⟩,⟨⟨Z450,Z3694,(R Z6932 u80 80),Z450⟩,⟨(R u87 Z1216 87),Z4490,(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1951,Z5471,Z1951,Z1951⟩,⟨(R u53 Z2735 53),(R Z6216 u108 108),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z695 78),Z3861,(R Z7173 u80 80),(R u78 Z695 78)⟩,⟨Z1391,Z4704,Z1391,Z1391⟩,⟨Z2079,Z5628,Z2079,Z2079⟩,⟨Z2897,(R Z6341 u80 80),Z2897,Z2897⟩⟩⟩,⟨⟨⟨Z88,Z3325,Z6540,Z88⟩,⟨Z941,Z4182,(R Z7434 u80 80),Z941⟩,⟨(R u87 Z1593 87),Z5096,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5982,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u78 Z274 78),Z3550,Z6717,(R u78 Z274 78)⟩,⟨Z1114,Z4392,Z7714,Z1114⟩,⟨(R Z1815 u107 107),(R Z5348 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2610,Z6129,Z2610,Z2610⟩⟩,⟨⟨Z531,Z3732,Z6976,Z531⟩,⟨(R u121 Z1274 121),Z4532,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1984,Z5517,Z1984,Z1984⟩,⟨(R u117 Z2752 117),Z6254,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z712,Z3922,(R Z7196 u80 80),Z712⟩,⟨(R Z1441 u90 90),(R Z4940 u90 90),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨Z2149,Z5683,Z2149,Z2149⟩,⟨(R u121 Z2930 121),Z6370,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3380,Z6570,(R u4 Z154 4)⟩,⟨(R u4 Z984 4),(R Z4282 u90 90),(R (R Z7469 u80 80) u108 108),(R u4 Z984 4)⟩,⟨(R u64 Z1621 64),Z5121,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u78 Z2394 78),(R Z6009 u108 108),(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u4 Z339 4),Z3586,Z6840,(R u4 Z339 4)⟩,⟨(R u87 Z1158 87),Z4425,Z7784,(R u87 Z1158 87)⟩,⟨(R u68 Z1854 68),(R Z5403 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2667,Z6153,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z566 4),Z3782,Z7032,(R u4 Z566 4)⟩,⟨Z1313,Z4569,Z1313,Z1313⟩,⟨Z2013,Z5547,Z2013,Z2013⟩,⟨(R u117 Z2784 117),(R Z6294 u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z747,Z4068,Z7249,Z747⟩,⟨Z1478,Z4974,Z1478,Z1478⟩,⟨(R u43 Z2191 43),Z5745,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨Z2946,Z6409,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R u124 (R Z3101 u108 108) 124) u128 128),Z6460,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z4105,(R Z7284 u108 108),(R u1 Z817 1)⟩,⟨Z1528,Z5008,Z1528,Z1528⟩,⟨(R Z2316 u61 61),Z5882,(R Z2316 u61 61),(R Z2316 u61 61)⟩⟩,⟨⟨(R u68 Z174 68),Z3469,Z6616,(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),Z4322,Z7539,(R u117 Z1056 117)⟩,⟨(R u65 Z1694 65),Z5179,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),Z6061,(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z3674,(R Z6912 u108 108),(R u1 Z398 1)⟩,⟨Z1198,Z4461,Z1198,Z1198⟩,⟨Z1931,Z5443,Z1931,Z1931⟩,⟨(R u124 Z2709 124),Z6196,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u78 Z635 78),Z3827,Z7120,(R u78 Z635 78)⟩,⟨Z1375,Z4644,Z1375,Z1375⟩,⟨Z2059,Z5600,Z2059,Z2059⟩,⟨Z2859,(R Z6324 u80 80),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3207 u128 128),Z6493,(R u65 Z32 65)⟩,⟨Z887,Z4150,(R Z7388 u108 108),Z887⟩,⟨Z1565,(R Z5075 u90 90),Z1565,Z1565⟩,⟨Z2347,Z5961,Z2347,Z2347⟩⟩,⟨⟨Z238,Z3505,(R Z6654 u108 108),Z238⟩,⟨Z1098,Z4363,Z7649,Z1098⟩,⟨Z1761,(R Z5330 u90 90),Z1761,Z1761⟩,⟨Z2583,Z6106,Z2583,Z2583⟩⟩,⟨⟨Z464,Z3712,(R Z6937 u80 80),Z464⟩,⟨Z1221,Z4498,Z1221,Z1221⟩,⟨Z1962,Z5494,Z1962,Z1962⟩,⟨(R u117 Z2739 117),Z6224,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z3874,Z7179,(R (R u78 Z699 78) u80 80)⟩,⟨Z1395,(R Z4905 u90 90),Z1395,Z1395⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5641,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R Z2906 u128 128),Z6353,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3341,Z6546,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z950 87),(R Z4258 u90 90),(R Z7441 u80 80),(R u87 Z950 87)⟩,⟨Z1609,Z5102,Z1609,Z1609⟩,⟨Z2382,Z5989,Z2382,Z2382⟩⟩,⟨⟨(R Z302 u23 23),Z3566,Z6734,(R Z302 u23 23)⟩,⟨Z1119,Z4402,Z7738,Z1119⟩,⟨(R u4 Z1822 4),(R Z5359 u90 90),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2634 u59 59),Z6134,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R Z544 u107 107),Z3738,Z6998,(R Z544 u107 107)⟩,⟨(R u121 Z1280 121),Z4537,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1998,Z5524,Z1998,Z1998⟩,⟨(R u53 Z2756 53),Z6261,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z716,Z3951,(R Z7200 u80 80),Z716⟩,⟨Z1452,Z4953,Z1452,Z1452⟩,⟨Z2160,Z5696,Z2160,Z2160⟩,⟨(R u121 Z2934 121),Z6378,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3386,(R Z6581 u108 108),(R u4 Z158 4)⟩,⟨(R u4 Z990 4),(R Z4292 u90 90),(R (R Z7479 u80 80) u108 108),(R u4 Z990 4)⟩,⟨(R u64 Z1625 64),Z5127,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u43 Z2414 43),Z6021,(R u43 Z2414 43),(R u43 Z2414 43)⟩⟩,⟨⟨(R u4 Z346 4),Z3593,Z6860,(R u4 Z346 4)⟩,⟨(R u87 Z1163 87),Z4431,Z7791,(R u87 Z1163 87)⟩,⟨(R Z1865 u108 108),(R Z5413 u90 90),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2673,Z6169,Z2673,Z2673⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),Z3787,Z7049,(R (R Z595 u80 80) u108 108)⟩,⟨Z1346,Z4576,Z1346,Z1346⟩,⟨Z2021,Z5562,Z2021,Z2021⟩,⟨(R u117 Z2788 117),(R Z6300 u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z751,Z4073,Z7253,Z751⟩,⟨Z1496,Z4980,Z1496,Z1496⟩,⟨(R u43 Z2198 43),Z5764,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u57 Z2954 57),Z6417,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 (R u117 Z3136 117) 121),Z6465,(R u65 Z20 65)⟩,⟨(R u65 Z843 65),Z4114,(R Z7295 u80 80),(R u65 Z843 65)⟩,⟨(R u78 Z1536 78),Z5017,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2321 u61 61),Z5902,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u1 Z181 1),Z3473,Z6622,(R u1 Z181 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4329,Z7548,(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1706,Z5188,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6070,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z422 65),Z3680,Z6920,(R u65 Z422 65)⟩,⟨(R Z1206 u23 23),Z4470,(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z1939,Z5450,Z1939,Z1939⟩,⟨(R u53 Z2722 53),Z6204,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z645,Z3831,(R Z7132 u108 108),Z645⟩,⟨Z1381,Z4678,Z1381,Z1381⟩,⟨(R u112 Z2065 112),Z5606,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u64 Z2873 64),(R (R Z6330 u80 80) u108 108),(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R Z6513 u108 108),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z911 u90 90),Z4168,(R Z7403 u80 80),(R Z911 u90 90)⟩,⟨Z1580,(R Z5080 u90 90),Z1580,Z1580⟩,⟨Z2356,(R Z5969 u80 80),Z2356,Z2356⟩⟩,⟨⟨Z251,Z3528,(R Z6674 u108 108),Z251⟩,⟨Z1102,Z4372,Z7669,Z1102⟩,⟨Z1765,(R Z5336 u90 90),Z1765,Z1765⟩,⟨Z2599,Z6113,Z2599,Z2599⟩⟩,⟨⟨(R u78 Z479 78),Z3719,(R (R Z6941 u80 80) u108 108),(R u78 Z479 78)⟩,⟨Z1226,Z4513,Z1226,Z1226⟩,⟨Z1971,Z5501,Z1971,Z1971⟩,⟨(R u117 Z2743 117),(R Z6236 u80 80),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z3878,Z7185,(R (R u78 Z704 78) u80 80)⟩,⟨(R Z1419 u60 60),Z4909,(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u121 Z2126 121),Z5653,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2911 u128 128),Z6358,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3355,(R Z6552 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z961 87),(R Z4263 u90 90),(R Z7454 u80 80),(R u87 Z961 87)⟩,⟨(R u64 Z1613 64),Z5109,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u112 Z2386 112),Z5997,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u87 Z310 87),Z3574,Z6767,(R u87 Z310 87)⟩,⟨Z1123,Z4408,Z7751,Z1123⟩,⟨(R u4 Z1831 4),(R Z5371 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2648,Z6140,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z551 4),Z3745,Z7006,(R u4 Z551 4)⟩,⟨Z1301,Z4546,Z1301,Z1301⟩,⟨Z2004,Z5530,Z2004,Z2004⟩,⟨(R u53 Z2760 53),Z6270,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z720,Z3967,Z7208,Z720⟩,⟨Z1464,Z4958,Z1464,Z1464⟩,⟨Z2180,Z5712,Z2180,Z2180⟩,⟨(R u121 Z2938 121),Z6385,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3413,Z6588,(R u68 Z162 68)⟩,⟨(R u68 Z1006 68),(R Z4298 u90 90),(R Z7486 u80 80),(R u68 Z1006 68)⟩,⟨Z1637,Z5133,Z1637,Z1637⟩,⟨(R u63 (R u43 Z2418 43) 63),Z6034,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩⟩,⟨⟨(R u4 Z353 4),Z3599,(R Z6886 u80 80),(R u4 Z353 4)⟩,⟨(R u87 Z1169 87),Z4440,Z7801,(R u87 Z1169 87)⟩,⟨(R u53 Z1885 53),Z5423,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2691 u60 60),(R Z6176 u80 80),(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z619,Z3794,(R Z7076 u80 80),Z619⟩,⟨Z1355,Z4584,Z1355,Z1355⟩,⟨Z2027,Z5575,Z2027,Z2027⟩,⟨(R u53 Z2807 53),(R Z6305 u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z755 u80 80),Z4078,Z7259,(R Z755 u80 80)⟩,⟨Z1500,Z4986,Z1500,Z1500⟩,⟨(R (R u43 Z2212 43) u59 59),Z5781,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6426,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u64 Z3170 64),(R Z6474 u108 108),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z4134,(R Z7299 u80 80),(R u65 Z854 65)⟩,⟨(R Z1548 u90 90),Z5042,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨Z2332,Z5918,Z2332,Z2332⟩⟩,⟨⟨(R u65 Z207 65),Z3491,(R Z6634 u108 108),(R u65 Z207 65)⟩,⟨Z1076,Z4345,Z7602,Z1076⟩,⟨Z1734,(R Z5316 u90 90),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6080,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3686,Z6924,(R u65 Z430 65)⟩,⟨(R u87 Z1211 87),Z4476,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1947,Z5462,Z1947,Z1947⟩,⟨(R u53 Z2728 53),Z6210,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z685 78),Z3839,Z7150,(R u78 Z685 78)⟩,⟨Z1387,Z4693,Z1387,Z1387⟩,⟨(R u112 Z2071 112),Z5613,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2882,(R Z6336 u80 80),Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3317,Z6533,(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z916 u90 90),Z4173,(R Z7425 u80 80),(R Z916 u90 90)⟩,⟨Z1585,Z5088,Z1585,Z1585⟩,⟨(R (R Z2372 u14 14) u48 48),Z5974,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩⟩,⟨⟨(R u78 Z263 78),Z3534,(R Z6682 u108 108),(R u78 Z263 78)⟩,⟨Z1107,Z4378,Z7694,Z1107⟩,⟨Z1788,(R Z5342 u90 90),Z1788,Z1788⟩,⟨Z2606,Z6121,Z2606,Z2606⟩⟩,⟨⟨(R u43 Z506 43),Z3726,Z6950,(R u43 Z506 43)⟩,⟨(R u57 Z1239 57),Z4522,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1975,Z5511,Z1975,Z1975⟩,⟨(R u117 Z2748 117),Z6246,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z708,Z3883,(R Z7192 u80 80),Z708⟩,⟨(R u124 Z1429 124),Z4917,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2137,Z5666,Z2137,Z2137⟩,⟨(R u57 Z2926 57),Z6365,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3373,Z6560,(R u4 Z150 4)⟩,⟨(R u4 Z976 4),(R Z4270 u90 90),(R Z7461 u80 80),(R u4 Z976 4)⟩,⟨Z1617,Z5115,Z1617,Z1617⟩,⟨(R u112 (R u78 Z2390 78) 112),Z6002,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩⟩,⟨⟨(R u87 Z327 87),Z3581,Z6798,(R u87 Z327 87)⟩,⟨Z1127,Z4416,(R Z7777 u108 108),Z1127⟩,⟨(R u4 Z1837 4),(R Z5378 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2661,Z6148,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z560 4),Z3775,Z7019,(R u4 Z560 4)⟩,⟨Z1309,Z4559,Z1309,Z1309⟩,⟨Z2009,Z5540,Z2009,Z2009⟩,⟨(R u117 Z2780 117),Z6278,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z743,(R Z4060 u90 90),Z7234,Z743⟩,⟨(R Z1472 u61 61),Z4966,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2185 u108 108),Z5730,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z2942 121),Z6394,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3420,Z6602,(R u68 Z166 68)⟩,⟨(R u68 Z1013 68),(R Z4306 u90 90),Z7508,(R u68 Z1013 68)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5146,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u112 Z2429 112),(R Z6042 u80 80),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u68 Z372 68),Z3632,(R Z6902 u80 80),(R u68 Z372 68)⟩,⟨(R u87 Z1177 87),Z4448,Z7812,(R u87 Z1177 87)⟩,⟨(R u117 Z1907 117),Z5429,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 Z2697 124),Z6182,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u78 Z626 78),Z3800,Z7082,(R u78 Z626 78)⟩,⟨(R Z1366 u59 59),Z4629,(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z2031,Z5587,Z2031,Z2031⟩,⟨(R u53 Z2818 53),(R Z6312 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z779 u14 14),Z4084,Z7263,(R Z779 u14 14)⟩,⟨Z1505,Z4992,Z1505,Z1505⟩,⟨(R (R Z2268 u48 48) u60 60),Z5828,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨(R u121 Z2980 121),Z6440,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3093 124),Z6453,(R u1 Z8 1)⟩,⟨(R (R Z784 u14 14) u48 48),Z4098,Z7274,(R (R Z784 u14 14) u48 48)⟩,⟨Z1515,Z5002,Z1515,Z1515⟩,⟨Z2304,Z5864,Z2304,Z2304⟩⟩,⟨⟨(R u68 Z171 68),Z3441,(R Z6612 u108 108),(R u68 Z171 68)⟩,⟨(R u53 Z1033 53),Z4318,(R Z7534 u108 108),(R u53 Z1033 53)⟩,⟨Z1680,Z5166,Z1680,Z1680⟩,⟨(R u112 Z2482 112),Z6054,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u1 Z389 1),Z3645,Z6909,(R u1 Z389 1)⟩,⟨Z1182,Z4453,(R Z7824 u108 108),Z1182⟩,⟨(R u117 Z1917 117),Z5438,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2705,Z6190,Z2705,Z2705⟩⟩,⟨⟨(R u78 Z632 78),Z3808,Z7092,(R u78 Z632 78)⟩,⟨Z1372,Z4636,Z1372,Z1372⟩,⟨(R Z2055 u48 48),Z5594,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u117 Z2844 117),(R Z6320 u80 80),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3202,Z6481,(R u65 Z29 65)⟩,⟨Z879,Z4142,Z7339,Z879⟩,⟨Z1559,Z5052,Z1559,Z1559⟩,⟨Z2344,Z5954,Z2344,Z2344⟩⟩,⟨⟨(R u65 Z219 65),Z3500,Z6644,(R u65 Z219 65)⟩,⟨Z1090,Z4356,Z7640,Z1090⟩,⟨Z1752,(R Z5327 u90 90),Z1752,Z1752⟩,⟨Z2576,Z6101,Z2576,Z2576⟩⟩,⟨⟨Z456,Z3696,(R Z6934 u80 80),Z456⟩,⟨(R u87 Z1217 87),Z4493,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1954,Z5482,Z1954,Z1954⟩,⟨(R (R u53 Z2736 53) u61 61),Z6217,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u78 Z696 78),Z3866,Z7176,(R u78 Z696 78)⟩,⟨Z1392,Z4713,Z1392,Z1392⟩,⟨Z2083,Z5630,Z2083,Z2083⟩,⟨Z2898,(R Z6342 u80 80),Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3327,Z6541,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z942 u23 23),Z4184,(R Z7435 u80 80),(R Z942 u23 23)⟩,⟨(R u87 Z1596 87),Z5097,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2379,Z5984,Z2379,Z2379⟩⟩,⟨⟨Z277,Z3557,Z6719,Z277⟩,⟨Z1115,Z4397,Z7715,Z1115⟩,⟨(R Z1816 u107 107),(R Z5350 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2611,Z6130,Z2611,Z2611⟩⟩,⟨⟨Z540,Z3733,Z6978,Z540⟩,⟨(R u121 Z1276 121),Z4533,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1986,Z5519,Z1986,Z1986⟩,⟨Z2753,Z6257,Z2753,Z2753⟩⟩,⟨⟨Z713,Z3926,(R (R Z7197 u80 80) u108 108),Z713⟩,⟨Z1447,(R Z4941 u90 90),Z1447,Z1447⟩,⟨Z2151,Z5685,Z2151,Z2151⟩,⟨(R u121 Z2931 121),Z6372,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3382,Z6573,(R u4 Z155 4)⟩,⟨(R u4 Z986 4),(R Z4284 u90 90),(R Z7470 u80 80),(R u4 Z986 4)⟩,⟨(R u64 Z1622 64),Z5122,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2401,(R Z6010 u108 108),Z2401,Z2401⟩⟩,⟨⟨(R u4 Z340 4),Z3587,Z6853,(R u4 Z340 4)⟩,⟨(R u87 Z1160 87),Z4428,(R Z7787 u108 108),(R u87 Z1160 87)⟩,⟨(R u68 Z1857 68),(R Z5404 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2669,Z6154,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z574 68),Z3783,(R Z7038 u80 80),(R u68 Z574 68)⟩,⟨Z1314,Z4570,Z1314,Z1314⟩,⟨Z2014,Z5549,Z2014,Z2014⟩,⟨(R u117 Z2785 117),(R Z6296 u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z748,Z4069,Z7250,Z748⟩,⟨Z1479,Z4975,Z1479,Z1479⟩,⟨(R u43 Z2193 43),Z5748,(R u43 Z2193 43),(R u43 Z2193 43)⟩,⟨(R u57 Z2951 57),Z6410,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 (R Z3102 u108 108) 124),Z6461,(R u1 Z15 1)⟩,⟨(R u1 Z819 1),Z4106,Z7287,(R u1 Z819 1)⟩,⟨(R u78 Z1529 78),Z5010,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R Z2318 u61 61),Z5886,(R Z2318 u61 61),(R Z2318 u61 61)⟩⟩,⟨⟨Z175,Z3470,Z6617,Z175⟩,⟨(R u117 Z1058 117),Z4325,(R Z7541 u108 108),(R u117 Z1058 117)⟩,⟨(R u65 Z1698 65),Z5181,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6062,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z3675,Z6913,(R u65 Z415 65)⟩,⟨(R Z1203 u23 23),Z4462,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z1933,Z5444,Z1933,Z1933⟩,⟨(R u124 Z2710 124),Z6197,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨Z637,Z3828,(R Z7123 u108 108),Z637⟩,⟨Z1376,Z4673,Z1376,Z1376⟩,⟨(R u112 Z2061 112),Z5602,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,(R Z6326 u80 80),Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3208 u128 128),Z6501,(R u65 Z33 65)⟩,⟨Z888,Z4158,Z7393,Z888⟩,⟨(R u63 Z1566 63),(R Z5076 u90 90),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2348,Z5962,Z2348,Z2348⟩⟩,⟨⟨Z244,Z3506,(R Z6656 u108 108),Z244⟩,⟨Z1099,Z4364,Z7653,Z1099⟩,⟨Z1762,(R Z5332 u90 90),Z1762,Z1762⟩,⟨Z2584,(R Z6109 u80 80),Z2584,Z2584⟩⟩,⟨⟨(R Z466 u14 14),Z3713,(R Z6938 u80 80),(R Z466 u14 14)⟩,⟨Z1222,Z4505,Z1222,Z1222⟩,⟨Z1963,Z5495,Z1963,Z1963⟩,⟨(R u117 Z2740 117),Z6225,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z3875,Z7180,(R (R u78 Z700 78) u80 80)⟩,⟨Z1396,Z4906,Z1396,Z1396⟩,⟨(R u121 Z2115 121),Z5643,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2907 u128 128),Z6354,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3351,Z6548,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z954 87),(R Z4260 u90 90),(R Z7444 u80 80),(R u87 Z954 87)⟩,⟨(R u64 Z1610 64),Z5103,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u78 Z2383 78),Z5990,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z303,Z3568,Z6742,Z303⟩,⟨Z1120,Z4404,Z7739,Z1120⟩,⟨(R u4 Z1825 4),(R Z5361 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2635 u59 59),Z6136,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R Z545 u107 107),Z3739,Z7002,(R Z545 u107 107)⟩,⟨(R Z1282 u90 90),Z4538,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2001,Z5526,Z2001,Z2001⟩,⟨(R u53 Z2757 53),Z6262,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z717,Z3954,Z7202,Z717⟩,⟨Z1455,Z4954,Z1455,Z1455⟩,⟨Z2161,Z5700,Z2161,Z2161⟩,⟨(R u121 Z2935 121),(R Z6381 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3388,(R Z6582 u108 108),(R u68 Z159 68)⟩,⟨(R u68 Z999 68),(R Z4293 u90 90),(R (R Z7480 u80 80) u108 108),(R u68 Z999 68)⟩,⟨(R u64 Z1626 64),Z5128,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u63 Z2415 63),Z6022,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u4 Z347 4),Z3594,Z6861,(R u4 Z347 4)⟩,⟨(R u87 Z1164 87),Z4432,Z7794,(R u87 Z1164 87)⟩,⟨Z1871,Z5418,Z1871,Z1871⟩,⟨Z2679,Z6170,Z2679,Z2679⟩⟩,⟨⟨Z599,Z3789,Z7050,Z599⟩,⟨Z1347,Z4581,Z1347,Z1347⟩,⟨Z2024,Z5564,Z2024,Z2024⟩,⟨(R u117 Z2789 117),(R Z6301 u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z752 u80 80),Z4074,Z7254,(R Z752 u80 80)⟩,⟨Z1497,Z4981,Z1497,Z1497⟩,⟨(R u43 Z2200 43),Z5766,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u57 Z2955 57),Z6418,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u117 Z3148 117) 121),Z6466,(R u65 Z21 65)⟩,⟨(R u65 Z845 65),Z4116,(R Z7296 u80 80),(R u65 Z845 65)⟩,⟨(R u78 Z1540 78),Z5019,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2322,Z5906,Z2322,Z2322⟩⟩,⟨⟨(R u1 Z186 1),Z3475,Z6630,(R u1 Z186 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4330,Z7553,(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1712,(R Z5313 u90 90),Z1712,Z1712⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6073,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z3682,Z6921,(R u65 Z424 65)⟩,⟨(R Z1207 u23 23),Z4472,(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨Z1944,Z5452,Z1944,Z1944⟩,⟨(R u53 Z2724 53),Z6205,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z651,Z3833,Z7133,Z651⟩,⟨Z1384,Z4685,Z1384,Z1384⟩,⟨Z2066,Z5609,Z2066,Z2066⟩,⟨(R u64 Z2876 64),(R (R Z6332 u80 80) u108 108),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 (R u63 Z3266 63) 64),(R Z6514 u108 108),(R u4 (R u1 Z37 1) 4)⟩,⟨Z913,Z4169,(R Z7413 u80 80),Z913⟩,⟨(R u87 Z1581 87),(R Z5082 u90 90),(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2365,(R Z5970 u80 80),Z2365,Z2365⟩⟩,⟨⟨(R Z253 u14 14),Z3530,(R Z6678 u108 108),(R Z253 u14 14)⟩,⟨Z1103,Z4373,Z7670,Z1103⟩,⟨(R u43 Z1770 43),(R Z5338 u90 90),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2601,Z6114,Z2601,Z2601⟩⟩,⟨⟨(R Z490 u90 90),Z3721,(R Z6942 u80 80),(R Z490 u90 90)⟩,⟨Z1228,Z4514,Z1228,Z1228⟩,⟨Z1972,Z5504,Z1972,Z1972⟩,⟨(R u117 Z2744 117),Z6237,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z705,Z3880,Z7186,Z705⟩,⟨Z1425,Z4911,Z1425,Z1425⟩,⟨(R u121 Z2128 121),Z5658,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2916 57),Z6361,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3357,Z6553,(R u4 Z144 4)⟩,⟨Z967,(R Z4264 u90 90),(R Z7455 u80 80),Z967⟩,⟨Z1614,Z5110,Z1614,Z1614⟩,⟨(R u112 (R u78 Z2387 78) 112),Z5998,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩⟩,⟨⟨(R u87 Z315 87),Z3575,(R Z6779 u80 80),(R u87 Z315 87)⟩,⟨Z1124,Z4413,(R Z7759 u108 108),Z1124⟩,⟨(R u4 Z1833 4),(R Z5374 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2649,Z6141,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z554 4),Z3749,Z7013,(R u4 Z554 4)⟩,⟨Z1302,Z4548,Z1302,Z1302⟩,⟨Z2005,Z5536,Z2005,Z2005⟩,⟨(R u53 Z2761 53),(R Z6273 u108 108),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z722,Z4050,Z7217,Z722⟩,⟨(R Z1469 u61 61),Z4960,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2182,Z5713,Z2182,Z2182⟩,⟨(R u121 Z2939 121),Z6386,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3415,Z6590,(R u68 Z163 68)⟩,⟨(R u68 Z1008 68),(R Z4299 u90 90),Z7493,(R u68 Z1008 68)⟩,⟨Z1643,Z5134,Z1643,Z1643⟩,⟨(R u43 Z2419 43),Z6037,(R u43 Z2419 43),(R u43 Z2419 43)⟩⟩,⟨⟨(R u68 Z361 68),Z3613,Z6887,(R u68 Z361 68)⟩,⟨(R u87 Z1172 87),Z4445,Z7806,(R u87 Z1172 87)⟩,⟨(R u117 Z1900 117),Z5425,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2692 u60 60),Z6177,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R Z621 u14 14),Z3795,(R (R Z7077 u80 80) u108 108),(R Z621 u14 14)⟩,⟨Z1358,Z4625,Z1358,Z1358⟩,⟨Z2028,Z5577,Z2028,Z2028⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z6306 u80 80),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R Z756 u80 80),Z4080,(R Z7260 u108 108),(R Z756 u80 80)⟩,⟨Z1501,Z4987,Z1501,Z1501⟩,⟨(R (R u43 Z2215 43) u59 59),Z5784,(R (R u43 Z2215 43) u59 59),(R (R u43 Z2215 43) u59 59)⟩,⟨(R u124 (R u121 Z2975 121) 124),Z6428,(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3171 64),(R Z6476 u108 108),(R u65 Z25 65)⟩,⟨Z859,Z4137,(R Z7300 u80 80),Z859⟩,⟨Z1553,Z5043,Z1553,Z1553⟩,⟨Z2334,Z5922,Z2334,Z2334⟩⟩,⟨⟨(R u65 Z208 65),Z3493,(R Z6636 u108 108),(R u65 Z208 65)⟩,⟨Z1081,Z4346,Z7614,Z1081⟩,⟨Z1736,(R Z5319 u90 90),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6081 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3689,Z6925,(R u65 Z431 65)⟩,⟨(R u87 Z1212 87),Z4481,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1948,Z5465,Z1948,Z1948⟩,⟨(R u53 Z2729 53),Z6212,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z686 78),Z3840,(R Z7163 u108 108),(R u78 Z686 78)⟩,⟨Z1388,Z4696,Z1388,Z1388⟩,⟨Z2072,Z5615,Z2072,Z2072⟩,⟨Z2891,(R Z6337 u80 80),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3319,Z6536,(R u68 (R u65 Z63 65) 68)⟩,⟨Z917,Z4174,(R Z7428 u80 80),Z917⟩,⟨(R u87 Z1587 87),Z5089,(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨(R u112 Z2375 112),Z5977,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z264,Z3546,Z6689,Z264⟩,⟨Z1108,Z4380,Z7702,Z1108⟩,⟨Z1803,(R Z5344 u90 90),Z1803,Z1803⟩,⟨Z2607,Z6122,Z2607,Z2607⟩⟩,⟨⟨(R u43 Z512 43),Z3727,Z6951,(R u43 Z512 43)⟩,⟨(R u57 Z1242 57),Z4524,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1976,Z5513,Z1976,Z1976⟩,⟨(R u117 Z2749 117),Z6248,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z709,Z3884,(R Z7193 u80 80),Z709⟩,⟨(R u124 Z1430 124),Z4919,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2145,Z5667,Z2145,Z2145⟩,⟨(R u57 Z2927 57),Z6366,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3375,Z6561,(R u4 Z151 4)⟩,⟨(R u4 Z978 4),(R Z4272 u90 90),(R (R Z7463 u80 80) u108 108),(R u4 Z978 4)⟩,⟨Z1618,Z5116,Z1618,Z1618⟩,⟨Z2391,Z6004,Z2391,Z2391⟩⟩,⟨⟨Z329,Z3582,Z6802,Z329⟩,⟨Z1128,Z4421,Z7778,Z1128⟩,⟨(R u4 Z1838 4),(R Z5380 u90 90),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2662,(R Z6149 u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z561 4),Z3776,(R Z7027 u108 108),(R u4 Z561 4)⟩,⟨Z1310,Z4560,Z1310,Z1310⟩,⟨Z2010,Z5543,Z2010,Z2010⟩,⟨(R u117 Z2781 117),Z6281,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z744,Z4062,Z7238,Z744⟩,⟨(R Z1473 u61 61),Z4967,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2186 u108 108),Z5739,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 Z2943 121),Z6401,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3422,Z6606,(R u68 Z167 68)⟩,⟨(R u68 Z1015 68),(R Z4307 u90 90),Z7509,(R u68 Z1015 68)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5149,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u112 Z2431 112),(R Z6044 u80 80),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u68 Z373 68),Z3633,Z6905,(R u68 Z373 68)⟩,⟨(R u87 Z1178 87),Z4449,Z7813,(R u87 Z1178 87)⟩,⟨(R u117 Z1909 117),Z5431,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 Z2700 124),Z6185,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u78 Z627 78),Z3801,Z7085,(R u78 Z627 78)⟩,⟨(R Z1367 u59 59),Z4630,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2033,Z5588,Z2033,Z2033⟩,⟨(R u63 (R u53 Z2820 53) 63),(R Z6313 u80 80),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4089,Z7268,(R (R Z780 u14 14) u48 48)⟩,⟨Z1507,Z4994,Z1507,Z1507⟩,⟨Z2295,Z5830,Z2295,Z2295⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6441,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R u124 (R Z3099 u108 108) 124) u128 128),Z6454,(R u1 Z9 1)⟩,⟨Z811,Z4102,Z7275,Z811⟩,⟨Z1518,Z5004,Z1518,Z1518⟩,⟨Z2306,Z5874,Z2306,Z2306⟩⟩,⟨⟨(R u68 Z172 68),Z3443,Z6613,(R u68 Z172 68)⟩,⟨(R Z1044 u23 23),Z4320,Z7535,(R Z1044 u23 23)⟩,⟨(R u65 Z1689 65),Z5168,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u112 (R Z2501 u108 108) 112) u128 128),Z6056,(R (R u112 (R Z2501 u108 108) 112) u128 128),(R (R u112 (R Z2501 u108 108) 112) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z3651,Z6910,(R u1 Z392 1)⟩,⟨Z1195,Z4454,Z7828,Z1195⟩,⟨Z1919,Z5439,Z1919,Z1919⟩,⟨(R u124 Z2706 124),Z6193,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u78 Z633 78),Z3823,Z7093,(R u78 Z633 78)⟩,⟨Z1373,Z4641,Z1373,Z1373⟩,⟨(R Z2056 u48 48),Z5596,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6321 u80 80),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3205 u128 128),Z6482,(R u65 Z30 65)⟩,⟨Z882,Z4146,Z7353,Z882⟩,⟨(R u63 Z1560 63),(R Z5073 u90 90),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2345,Z5957,Z2345,Z2345⟩⟩,⟨⟨Z225,Z3501,Z6645,Z225⟩,⟨Z1093,Z4361,Z7644,Z1093⟩,⟨Z1755,(R Z5328 u90 90),Z1755,Z1755⟩,⟨Z2581,Z6104,Z2581,Z2581⟩⟩,⟨⟨(R Z461 u14 14),Z3707,(R Z6935 u80 80),(R Z461 u14 14)⟩,⟨(R u87 Z1218 87),Z4494,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1957,Z5484,Z1957,Z1957⟩,⟨(R u117 Z2737 117),Z6221,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z697 78),Z3868,Z7177,(R u78 Z697 78)⟩,⟨Z1393,Z4714,Z1393,Z1393⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5638,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z2901,Z6349,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3331,Z6544,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z943 u23 23),(R Z4254 u90 90),(R (R Z7439 u80 80) u108 108),(R Z943 u23 23)⟩,⟨(R Z1602 u127 127),Z5098,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2380,Z5985,Z2380,Z2380⟩⟩,⟨⟨Z281,Z3563,Z6721,Z281⟩,⟨Z1116,Z4398,(R Z7723 u108 108),Z1116⟩,⟨(R Z1817 u107 107),(R Z5352 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2613,Z6132,Z2613,Z2613⟩⟩,⟨⟨(R Z541 u107 107),Z3735,Z6982,(R Z541 u107 107)⟩,⟨(R u121 Z1277 121),Z4534,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1988,Z5521,Z1988,Z1988⟩,⟨(R u53 Z2754 53),Z6258,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z714,Z3934,(R Z7198 u80 80),Z714⟩,⟨Z1448,(R Z4948 u90 90),Z1448,Z1448⟩,⟨Z2154,Z5693,Z2154,Z2154⟩,⟨(R u121 Z2932 121),Z6373,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3384,Z6578,(R u4 Z156 4)⟩,⟨(R u4 Z987 4),(R Z4289 u90 90),(R Z7471 u80 80),(R u4 Z987 4)⟩,⟨Z1623,Z5123,Z1623,Z1623⟩,⟨(R u43 Z2412 43),Z6017,(R u43 Z2412 43),(R u43 Z2412 43)⟩⟩,⟨⟨(R u4 Z341 4),Z3589,Z6856,(R u4 Z341 4)⟩,⟨(R u87 Z1161 87),Z4429,(R Z7788 u108 108),(R u87 Z1161 87)⟩,⟨(R u68 Z1860 68),(R Z5406 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2670,Z6157,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z580 68),Z3784,Z7043,(R u68 Z580 68)⟩,⟨Z1341,Z4573,Z1341,Z1341⟩,⟨Z2016,Z5560,Z2016,Z2016⟩,⟨(R u117 Z2786 117),(R Z6297 u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z749,Z4070,Z7251,Z749⟩,⟨Z1481,Z4977,Z1481,Z1481⟩,⟨(R u43 Z2194 43),Z5762,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u57 Z2952 57),Z6412,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6462,(R u1 Z16 1)⟩,⟨(R u1 Z825 1),Z4108,Z7288,(R u1 Z825 1)⟩,⟨Z1530,Z5013,Z1530,Z1530⟩,⟨(R Z2319 u61 61),(R Z5894 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩⟩,⟨⟨(R u1 Z176 1),Z3471,Z6618,(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),Z4326,Z7542,(R u117 Z1059 117)⟩,⟨(R u65 Z1700 65),Z5183,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),Z6064,(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128),(R (R u112 (R (R Z2505 u80 80) u108 108) 112) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),Z3677,Z6914,(R u65 Z418 65)⟩,⟨(R Z1204 u23 23),Z4463,(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨Z1935,Z5448,Z1935,Z1935⟩,⟨Z2715,Z6201,Z2715,Z2715⟩⟩,⟨⟨Z639,Z3829,Z7124,Z639⟩,⟨Z1377,Z4674,Z1377,Z1377⟩,⟨Z2062,Z5603,Z2062,Z2062⟩,⟨Z2866,(R Z6328 u80 80),Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3209,Z6502,(R u65 Z34 65)⟩,⟨Z897,Z4165,Z7395,Z897⟩,⟨(R u63 Z1569 63),(R Z5077 u90 90),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2353,Z5965,Z2353,Z2353⟩⟩,⟨⟨(R Z249 u14 14),Z3521,Z6664,(R Z249 u14 14)⟩,⟨Z1100,Z4369,Z7657,Z1100⟩,⟨Z1763,(R Z5334 u90 90),Z1763,Z1763⟩,⟨Z2585,(R Z6110 u80 80),Z2585,Z2585⟩⟩,⟨⟨(R u78 Z467 78),Z3715,(R Z6939 u80 80),(R u78 Z467 78)⟩,⟨Z1223,Z4506,Z1223,Z1223⟩,⟨Z1966,Z5497,Z1966,Z1966⟩,⟨(R u117 Z2741 117),(R Z6233 u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z3876,Z7181,(R (R u78 Z701 78) u80 80)⟩,⟨Z1397,Z4907,Z1397,Z1397⟩,⟨(R u121 Z2117 121),Z5645,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2909 u128 128),Z6356,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3352,(R Z6549 u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z956 87),(R Z4261 u90 90),(R Z7449 u80 80),(R u87 Z956 87)⟩,⟨Z1611,Z5105,Z1611,Z1611⟩,⟨(R u78 Z2384 78),Z5994,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R Z304 u23 23),Z3569,Z6744,(R Z304 u23 23)⟩,⟨Z1121,Z4405,(R Z7743 u108 108),Z1121⟩,⟨(R u4 Z1827 4),(R Z5363 u90 90),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2639 u59 59),Z6137,(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨Z546,Z3741,Z7003,Z546⟩,⟨Z1293,Z4540,Z1293,Z1293⟩,⟨Z2002,Z5527,Z2002,Z2002⟩,⟨(R u53 Z2758 53),Z6265,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z718,Z3958,Z7205,Z718⟩,⟨Z1459,Z4955,Z1459,Z1459⟩,⟨Z2167,Z5703,Z2167,Z2167⟩,⟨(R u121 Z2936 121),(R Z6382 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3390,(R Z6584 u108 108),(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),(R Z4296 u90 90),(R Z7483 u80 80),(R u68 Z1002 68)⟩,⟨Z1633,Z5130,Z1633,Z1633⟩,⟨Z2416,Z6029,Z2416,Z2416⟩⟩,⟨⟨(R u4 Z351 4),Z3595,Z6865,(R u4 Z351 4)⟩,⟨(R u87 Z1165 87),Z4437,Z7799,(R u87 Z1165 87)⟩,⟨(R u53 Z1874 53),Z5419,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2689,(R Z6173 u80 80),Z2689,Z2689⟩⟩,⟨⟨Z615,Z3791,Z7064,Z615⟩,⟨Z1349,Z4582,Z1349,Z1349⟩,⟨Z2025,Z5572,Z2025,Z2025⟩,⟨Z2805,(R Z6302 u80 80),Z2805,Z2805⟩⟩,⟨⟨(R Z753 u80 80),Z4076,Z7255,(R Z753 u80 80)⟩,⟨Z1498,Z4983,Z1498,Z1498⟩,⟨(R u43 Z2207 43),Z5775,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u57 Z2956 57),Z6421,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u117 Z3149 117) 121),Z6470,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R Z4126 u90 90),(R Z7297 u80 80),(R u65 Z849 65)⟩,⟨(R u78 Z1542 78),Z5032,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2323,Z5910,Z2323,Z2323⟩⟩,⟨⟨(R u65 Z202 65),Z3488,Z6632,(R u65 Z202 65)⟩,⟨(R u117 Z1067 117),Z4337,(R Z7559 u108 108),(R u117 Z1067 117)⟩,⟨Z1726,(R Z5314 u90 90),Z1726,Z1726⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6074,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z427 65),Z3683,Z6922,(R u65 Z427 65)⟩,⟨Z1208,Z4473,Z1208,Z1208⟩,⟨Z1945,Z5458,Z1945,Z1945⟩,⟨(R u53 Z2725 53),Z6206,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z683 78),Z3835,Z7142,(R u78 Z683 78)⟩,⟨Z1385,Z4686,Z1385,Z1385⟩,⟨(R u112 Z2067 112),Z5611,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u64 Z2877 64),(R Z6333 u80 80),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 (R u63 Z3268 63) 64),Z6521,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z914 u90 90),Z4170,(R Z7423 u80 80),(R Z914 u90 90)⟩,⟨Z1582,(R Z5084 u90 90),Z1582,Z1582⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z5972 u80 80),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R Z254 u14 14),Z3531,(R Z6680 u108 108),(R Z254 u14 14)⟩,⟨Z1104,Z4374,(R Z7678 u108 108),Z1104⟩,⟨(R u43 Z1779 43),(R Z5340 u90 90),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2602,Z6117,Z2602,Z2602⟩⟩,⟨⟨Z493,Z3722,(R Z6943 u80 80),Z493⟩,⟨Z1234,Z4516,Z1234,Z1234⟩,⟨Z1973,Z5509,Z1973,Z1973⟩,⟨(R u117 Z2745 117),Z6241,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z706,Z3881,(R Z7190 u80 80),Z706⟩,⟨Z1426,Z4915,Z1426,Z1426⟩,⟨(R Z2131 u107 107),Z5659,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2917 57),Z6362,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3359,Z6556,(R u4 Z148 4)⟩,⟨Z970,(R Z4265 u90 90),(R Z7457 u80 80),Z970⟩,⟨(R u64 Z1615 64),Z5111,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u112 Z2388 112),Z6000,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u87 Z317 87),Z3578,(R Z6781 u80 80),(R u87 Z317 87)⟩,⟨Z1125,Z4414,Z7773,Z1125⟩,⟨(R u4 Z1834 4),(R Z5376 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,Z6144,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z555 4),Z3756,(R Z7017 u108 108),(R u4 Z555 4)⟩,⟨Z1303,Z4557,Z1303,Z1303⟩,⟨Z2007,Z5537,Z2007,Z2007⟩,⟨(R u53 Z2762 53),(R Z6274 u108 108),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z723,Z4052,Z7228,Z723⟩,⟨(R Z1470 u61 61),Z4962,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2183 u108 108),Z5715,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z2940 121),Z6389,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3417,Z6592,(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),(R Z4300 u90 90),Z7504,(R u68 Z1010 68)⟩,⟨(R Z1653 u80 80),Z5136,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u63 (R u43 Z2420 43) 63),Z6038,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩⟩,⟨⟨(R u68 Z366 68),Z3620,Z6898,(R u68 Z366 68)⟩,⟨(R u87 Z1175 87),Z4446,(R Z7808 u108 108),(R u87 Z1175 87)⟩,⟨(R u117 Z1903 117),Z5426,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2693,Z6178,Z2693,Z2693⟩⟩,⟨⟨(R Z622 u14 14),Z3797,(R Z7078 u80 80),(R Z622 u14 14)⟩,⟨(R Z1363 u59 59),Z4626,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2029,Z5579,Z2029,Z2029⟩,⟨(R u53 Z2809 53),(R Z6309 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z757,Z4081,Z7261,Z757⟩,⟨Z1502,Z4989,Z1502,Z1502⟩,⟨(R u43 Z2244 43),Z5824,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u121 Z2977 121),(R Z6429 u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3173 64),Z6477,(R u65 Z26 65)⟩,⟨Z864,Z4138,(R Z7303 u80 80),Z864⟩,⟨Z1554,Z5045,Z1554,Z1554⟩,⟨Z2336,(R Z5934 u108 108),Z2336,Z2336⟩⟩,⟨⟨(R u65 Z212 65),Z3495,Z6637,(R u65 Z212 65)⟩,⟨Z1082,Z4353,Z7633,Z1082⟩,⟨Z1743,(R Z5321 u90 90),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6082 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z436,Z3691,Z6928,Z436⟩,⟨(R u87 Z1213 87),Z4482,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z1949,Z5467,Z1949,Z1949⟩,⟨(R u53 Z2731 53),(R Z6213 u108 108),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u78 Z687 78),Z3841,(R Z7165 u108 108),(R u78 Z687 78)⟩,⟨Z1389,Z4701,Z1389,Z1389⟩,⟨(R u112 Z2073 112),Z5626,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2892,(R Z6338 u80 80),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3321,Z6537,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z938 u23 23),Z4176,(R Z7430 u80 80),(R Z938 u23 23)⟩,⟨(R u87 Z1590 87),Z5091,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u112 Z2376 112),Z5978,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u78 Z268 78),Z3547,Z6701,(R u78 Z268 78)⟩,⟨Z1110,Z4381,(R Z7707 u108 108),Z1110⟩,⟨(R Z1813 u107 107),(R Z5346 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2608,Z6124,Z2608,Z2608⟩⟩,⟨⟨Z514,Z3729,Z6961,Z514⟩,⟨(R u57 Z1248 57),Z4529,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1977,Z5515,Z1977,Z1977⟩,⟨(R u117 Z2750 117),Z6249,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z710,Z3885,(R Z7194 u80 80),Z710⟩,⟨(R u124 Z1438 124),(R Z4938 u90 90),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2147,Z5668,Z2147,Z2147⟩,⟨(R u57 Z2928 57),Z6368,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3376,Z6564,(R u4 Z152 4)⟩,⟨(R u4 Z980 4),(R Z4273 u90 90),(R Z7464 u80 80),(R u4 Z980 4)⟩,⟨(R u64 Z1619 64),Z5117,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u78 Z2392 78),Z6006,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨Z334,Z3583,Z6803,Z334⟩,⟨(R u87 Z1156 87),Z4422,Z7779,(R u87 Z1156 87)⟩,⟨(R u68 Z1848 68),(R Z5393 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,(R Z6150 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z563 4),Z3778,(R Z7028 u108 108),(R u4 Z563 4)⟩,⟨Z1311,Z4565,Z1311,Z1311⟩,⟨Z2011,Z5545,Z2011,Z2011⟩,⟨(R u117 Z2782 117),Z6285,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z745,Z4064,(R Z7243 u108 108),Z745⟩,⟨Z1474,Z4968,Z1474,Z1474⟩,⟨Z2187,Z5741,Z2187,Z2187⟩,⟨(R u121 Z2944 121),Z6404,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3424,Z6608,(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),(R Z4308 u90 90),Z7513,(R u68 Z1016 68)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5151,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u112 Z2436 112),Z6045,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u68 Z379 68),Z3639,Z6906,(R u68 Z379 68)⟩,⟨(R u87 Z1179 87),Z4450,Z7815,(R u87 Z1179 87)⟩,⟨(R u117 Z1911 117),Z5433,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u124 Z2701 124),Z6186,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u78 Z628 78),Z3803,Z7086,(R u78 Z628 78)⟩,⟨Z1368,Z4632,Z1368,Z1368⟩,⟨Z2034,Z5590,Z2034,Z2034⟩,⟨(R u117 Z2833 117),(R Z6316 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z4090,Z7269,(R (R Z781 u14 14) u48 48)⟩,⟨Z1509,Z4996,Z1509,Z1509⟩,⟨Z2297,Z5833,Z2297,Z2297⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6442,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40638 ok40638)
