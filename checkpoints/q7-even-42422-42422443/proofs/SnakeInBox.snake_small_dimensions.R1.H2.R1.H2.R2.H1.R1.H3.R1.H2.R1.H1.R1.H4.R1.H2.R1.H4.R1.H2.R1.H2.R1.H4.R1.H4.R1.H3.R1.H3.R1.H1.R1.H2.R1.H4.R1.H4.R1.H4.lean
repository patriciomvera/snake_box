import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s35251 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424613) (lf 90117) (lf 90117)) (node (lf 1319065) (lf 125351037239324) (lf 1319065) (lf 1319065)) (node (lf 12685090993) (lf 1022401787203895308) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563297027211302) (lf 6124985643284297842702) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1646745) (lf 126452897726492) (lf 1646745) (lf 1646745)) (node (lf 1400875) (lf 981880382318624814) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 1130504671606538262) (lf 15638012101) (lf 15638012101)) (node (lf 8523735143) (lf 7969849205141493235732) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 963883579015348302) (lf 1543675923) (lf 1543675923)) (node (lf 131403384938639) (lf 1035926877187604532) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461298454544) (lf 1022421580158320678) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 14020088513050675347516) (lf 7969741125347505913888) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10404369013426366930954) (lf 94565516541980) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 31339772813337) (lf 8412679181188222074958) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610245066955) (lf 1022439175700070488) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457325) (lf 7674692308155511570480) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 783720899605282860) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 1044959917515800588) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 8191093037137563779086) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11476885643) (lf 94566926385196) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 8412643134799017001006) (lf 1417261) (lf 1417261)) (node (lf 14027415693) (lf 1022418280818081818) (lf 14027415693) (lf 14027415693)) (node (lf 958547) (lf 6936723451720333836310) (lf 958547) (lf 958547))) (node (node (lf 10182728842672787832836) (lf 117656066375685) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 97318524526737) (lf 113256140750902) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564352197) (lf 1022431476434206768) (lf 14564352197) (lf 14564352197)) (node (lf 3211529) (lf 8560136014899087638560) (lf 3211529) (lf 3211529))) (node (node (lf 33537051025421) (lf 837768490630152220) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638576115739) (lf 981902374967394390) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701915) (lf 7305577262904345001996) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277113) (lf 7674701319752812838968) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 837764097012875308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1130507969604599822) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 614443) (lf 6124994653782087483412) (lf 614443) (lf 614443))) (node (node (lf 81605370723237347941498886) (lf 963869282075574277) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915728511141) (lf 95665968119854) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784527) (lf 1022413883174158368) (lf 52232238784527) (lf 52232238784527)) (node (lf 1728691) (lf 8191210135125922136086) (lf 1728691) (lf 1728691))) (node (node (lf 14429659287) (lf 7516979205) (lf 14429659287) (lf 14429659287)) (node (lf 1482805) (lf 1035953265466703926) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 1022421581634715708) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178773) (lf 6936768495413189017636) (lf 3178773) (lf 3178773))) (node (node (lf 14966595739) (lf 126450682740764) (lf 14966595739) (lf 14966595739)) (node (lf 68723570860085) (lf 8486529214475047567450) (lf 68723570860085) (lf 68723570860085)) (node (lf 6510338081) (lf 7010483400919983849484) (lf 6510338081) (lf 6510338081)) (node (lf 3260741) (lf 8191246184813662093372) (lf 3260741) (lf 3260741)))) (node (node (node (lf 335889) (lf 98964972404764) (lf 335889) (lf 335889)) (node (lf 3825541157) (lf 94566456492076) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 1022420479438716948) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023323630321834) (lf 8560009907512451268628) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473613) (lf 7516635143) (lf 3288473613) (lf 3288473613)) (node (lf 34637904994347) (lf 837768494254080052) (lf 34637904994347) (lf 34637904994347)) (node (lf 113813078204559) (lf 1130525562998865952) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577798361) (lf 6936768489915630878746) (lf 16577798361) (lf 16577798361))) (node (node (lf 12416393367) (lf 126452897923174) (lf 12416393367) (lf 12416393367)) (node (lf 101716973625493) (lf 981886981670387770) (lf 101716973625493) (lf 101716973625493)) (node (lf 1549291054346977304) (lf 1022439173955239998) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3211553) (lf 7674674288259443916838) (lf 3211553) (lf 3211553))) (node (node (lf 14966841487) (lf 1026933971449659420) (lf 14966841487) (lf 14966841487)) (node (lf 69823216705591) (lf 8322416736) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 6936804511016068513804) (lf 1876069) (lf 1876069)) (lf 3178841)))) (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 8456503324) (lf 11476967587) (lf 11476967587)) (node (lf 1548465) (lf 1022407284762116108) (lf 1548465) (lf 1548465)) (node (lf 135805324288167) (lf 8191029986742780477454) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1006739467) (lf 8321728517) (lf 1006739467) (lf 1006739467)) (node (lf 3959775267) (lf 95665833558062) (lf 3959775267) (lf 3959775267)) (node (lf 1663051) (lf 1022424877619511318) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 8191291198819703324692) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 1026933973664432206) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 8486529193584326639668) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912791167120) (lf 1022431475763118118) (lf 114912791167120) (lf 114912791167120)) (node (lf 14093884496544902529086) (lf 7010555469509138186272) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14698111115) (lf 95661135872028) (lf 14698111115) (lf 14698111115)) (node (lf 1405154423445192728) (lf 981897976786665550) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1126021967331868826) (lf 1130531064717836382) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211569) (lf 7305766433879904206896) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 99517413531813) (lf 6862999537914772619308) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 1022401787338113038) (lf 1614019) (lf 1614019)) (node (lf 15638257893) (lf 7674638246268285353998) (lf 15638257893) (lf 15638257893))) (node (node (lf 80999653353768227677749252) (lf 810743599498428462) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 927837189206294574) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906513037) (lf 1022424877887946778) (lf 15906513037) (lf 15906513037)) (node (lf 974899) (lf 6936768487716607623190) (lf 974899) (lf 974899))) (node (node (lf 12147925139) (lf 117656804900950) (lf 12147925139) (lf 12147925139)) (node (lf 11879686289) (lf 1035945568885194806) (lf 11879686289) (lf 11879686289)) (node (lf 14497235140) (lf 1130525564072607792) (lf 14497235140) (lf 14497235140)) (node (lf 3326217) (lf 8191210140623480274976) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477269) (lf 98962489376796) (lf 33537319477269) (lf 33537319477269)) (node (lf 94905178115550791936065562) (lf 117656066457686) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909938767) (lf 6051207673089068548108) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391803) (lf 8191291218610912624696) (lf 3391803) (lf 3391803)))) (node (node (node (lf 122887) (lf 3473791) (lf 122887) (lf 122887)) (node (lf 127005338427555) (lf 963864884700430380) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486189767) (lf 1022435872199081998) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056429) (lf 6493947549655459119124) (lf 2056429) (lf 2056429))) (node (node (lf 13892722831) (lf 1026919680147488820) (lf 13892722831) (lf 13892722831)) (node (lf 130304812916909) (lf 1035923579323858990) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929432590) (lf 1022420480244023328) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852564533) (lf 8560226081394077073430) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 9060712544) (lf 1677910037) (lf 1677910037)) (node (lf 33538930286613) (lf 126452293746742) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441649815) (lf 1022431477239513148) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293461) (lf 7010591500505180471332) (lf 3293461) (lf 3293461))) (node (node (lf 12819112079) (lf 927843783054671900) (lf 12819112079) (lf 12819112079)) (node (lf 33538661785629) (lf 1035947769384976474) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510288977) (lf 8191075021639542636556) (lf 6510288977) (lf 6510288977)) (node (lf 3211591) (lf 8560289152679581302844) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1187975) (lf 102263507337244) (lf 1187975) (lf 1187975)) (node (lf 7046897705) (lf 1035922480751755308) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 1022431474555158548) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 6789149498030877360148) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436219409) (lf 9060712502) (lf 5436219409) (lf 5436219409)) (node (lf 61027123601455) (lf 8486430114392524308532) (lf 61027123601455) (lf 61027123601455)) (node (lf 131405532684431) (lf 1022418281489170468) (lf 131405532684431) (lf 131405532684431)) (node (lf 1908921) (lf 7969822186842263846938) (lf 1908921) (lf 1908921))) (node (node (lf 14563877013) (lf 8926511228) (lf 14563877013) (lf 14563877013)) (node (lf 828761849185206420) (lf 102262098362426) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777879) (lf 1022425980218163268) (lf 1777879) (lf 1777879)) (node (lf 3178789) (lf 7674701309857208188966) (lf 3178789) (lf 3178789))) (node (node (lf 999903581619568782) (lf 113258154016796) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 12819325103) (lf 1035953267077333092) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304280612) (lf 7674692288364302270476) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3293529)))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 126451354222620) (lf 12013887651) (lf 12013887651)) (node (lf 1515681) (lf 1022420478901846028) (lf 1515681) (lf 1515681)) (node (lf 9076870068535266394310) (lf 8191048001141289992206) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5033385995) (lf 9060728860) (lf 5033385995) (lf 5033385995)) (node (lf 12550774955) (lf 837765194645454894) (lf 12550774955) (lf 12550774955)) (node (lf 1794251) (lf 1022439171270885398) (lf 1794251) (lf 1794251)) (node (lf 16040714415) (lf 6125039690877872898070) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403111059) (lf 113258758373454) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688749) (lf 1035926878798266420) (lf 62125695688749) (lf 62125695688749)) (node (lf 1794259) (lf 1044959919260631078) (lf 1794259) (lf 1794259)) (node (lf 3162371) (lf 6936804522011184791584) (lf 3162371) (lf 3162371))) (node (node (lf 981886983751221386) (lf 981880382318559260) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515701) (lf 113258019946574) (lf 1515701) (lf 1515701)) (node (lf 8389402715) (lf 7674485122781442850828) (lf 8389402715) (lf 8389402715)) (node (lf 3424565) (lf 7969930285327948841008) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 810742499382820908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369576645) (lf 1022408384407977998) (lf 15369576645) (lf 15369576645)) (node (lf 15638241449) (lf 7010609502809062080526) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887652997286160605188) (lf 95665028186119) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 90673421238059478307651596) (lf 981880382721572910) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062963874826322060) (lf 1022435873004388378) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 2023651) (lf 7674674279463350894614) (lf 2023651) (lf 2023651))) (node (node (lf 47832447000599) (lf 1035947769988956250) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 119854284357686) (lf 3959857203) (lf 3959857203)) (node (lf 14497120404) (lf 1130507972423172152) (lf 14497120404) (lf 14497120404)) (node (lf 3260685) (lf 8191291205416773091360) (lf 3260685) (lf 3260685))) (node (node (lf 4093911069) (lf 98964368424988) (lf 4093911069) (lf 4093911069)) (node (lf 9224227824150620029098) (lf 1035945570361720918) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12913153249393756520526) (lf 8191029985643268849676) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3522875) (lf 7305766440476973973564) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171591) (lf 126452897726469) (lf 1171591) (lf 1171591)) (node (lf 1035923583082487942) (lf 8486484153190006341676) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 1022399588717477908) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056431) (lf 6493974571253223391252) (lf 2056431) (lf 2056431))) (node (node (lf 13892968591) (lf 98964502642693) (lf 13892968591) (lf 13892968591)) (node (lf 130304812884109) (lf 95665968250926) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300559) (lf 1022424878290599968) (lf 114912858300559) (lf 114912858300559)) (node (lf 7986798679) (lf 6936696432321592819738) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797333) (lf 1035953267681312868) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337364) (lf 927843784262795322) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 1130525564877914172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227927) (lf 8560136017098110894116) (lf 3227927) (lf 3227927))) (node (node (lf 12819062935) (lf 1026922976333217820) (lf 12819062935) (lf 12819062935)) (node (lf 11658900734477227884572) (lf 119855224160346) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 12986944728738332016672) (lf 7231862344203410636812) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440975) (lf 8191327250706466537534) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1187973) (lf 119852807454725) (lf 1187973) (lf 1187973)) (node (lf 15637749927) (lf 810743594062610478) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 1044959918052671508) (lf 7047094345) (lf 7047094345)) (node (lf 1941733) (lf 8191147083631627206676) (lf 1941733) (lf 1941733))) (node (node (lf 14026940559) (lf 963872583764852794) (lf 14026940559) (lf 14026940559)) (node (lf 97318524510375) (lf 963869282746941492) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125297806) (lf 1022425978070679588) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1024123) (lf 8560136011600552755226) (lf 1024123) (lf 1024123))) (node (node (lf 7969822190145161576596) (lf 94561624227868) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638441930775) (lf 1026922977944174650) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777865) (lf 1044959921273897028) (lf 1777865) (lf 1777865)) (node (lf 3309861) (lf 8191327237512327004198) (lf 3309861) (lf 3309861))) (node (node (lf 53328528777241) (lf 117656066375708) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819341489) (lf 126452293927014) (lf 12819341489) (lf 12819341489)) (node (lf 1062977070778040516) (lf 7305766414088694906892) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3490139)))) (node (node (node (node (lf 548899) (lf 3539307) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 8456634396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 1022425976460066828) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 7010483402019495477262) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 94567060471852) (lf 13624254603) (lf 13624254603)) (node (lf 11745452171) (lf 837765196658720814) (lf 11745452171) (lf 11745452171)) (node (lf 13893197963) (lf 1130491477735243802) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510992432) (lf 7010483406417541988374) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161240211) (lf 117656670437462) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914795094032) (lf 981886979388424246) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 1022421580829409328) (lf 14430134467) (lf 14430134467)) (node (lf 3514795) (lf 7305757417884556427296) (lf 3514795) (lf 3514795))) (node (node (lf 2214830107) (lf 95665028186140) (lf 2214830107) (lf 2214830107)) (node (lf 1515673) (lf 981902372954128470) (lf 1515673) (lf 1515673)) (node (lf 191321466421276) (lf 6493920523659648335884) (lf 191321466421276) (lf 191321466421276)) (node (lf 3522871) (lf 7010609525898806263864) (lf 3522871) (lf 3522871)))) (node (node (node (lf 172037) (lf 3391869) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 94566456148012) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 1130504671069667342) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 8191210130727875624974) (lf 892971) (lf 892971))) (node (node (lf 1171471) (lf 95665967710215) (lf 1171471) (lf 1171471)) (node (lf 97318390292621) (lf 1026916379263762478) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 1044959918455324698) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 7969840199041750106134) (lf 2056403) (lf 2056403))) (node (node (lf 10256777044238889312262) (lf 119855828140122) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12148170899) (lf 126450683084854) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 1022435875017654328) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 8560289137286418513952) (lf 3244303) (lf 3244303))) (node (node (lf 4093878285) (lf 117653515976732) (lf 4093878285) (lf 4093878285)) (node (lf 9224227823600260169882) (lf 1026940568519573594) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967038159) (lf 8191048000041778364428) (lf 14967038159) (lf 14967038159)) (node (lf 3547567) (lf 8560145037491505184828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 139271) (lf 94567060045852) (lf 139271) (lf 139271)) (node (lf 3288670247) (lf 1026915279752134700) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 1022408384810631188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 7305631310497920057364) (lf 1859755) (lf 1859755))) (node (node (lf 2214731791) (lf 8926265398) (lf 2214731791) (lf 2214731791)) (node (lf 8707709976289488486540) (lf 98964368441396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131406606508239) (lf 1130517866417356832) (lf 131406606508239) (lf 131406606508239)) (node (lf 2023639) (lf 6936714446720102334490) (lf 2023639) (lf 2023639))) (node (node (lf 5972959257) (lf 125353386295396) (lf 5972959257) (lf 5972959257)) (node (lf 103915996995749) (lf 963872583160873018) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798001593970114710) (lf 1022431477373730878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162395) (lf 6936768496512700645414) (lf 3162395) (lf 3162395))) (node (node (lf 14966841499) (lf 102263037575196) (lf 14966841499) (lf 14966841499)) (node (lf 12685058221) (lf 125352782102624) (lf 12685058221) (lf 12685058221)) (node (lf 1876195) (lf 7969741114352389636108) (lf 1876195) (lf 1876195)) (lf 3244369))) (node (node (node (lf 1253521) (lf 9060483100) (lf 1253521) (lf 1253521)) (node (lf 12416589993) (lf 810743596881182766) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 1022407285433204758) (lf 14564270279) (lf 14564270279)) (node (lf 7584211047) (lf 7010609506107596963860) (lf 7584211047) (lf 7584211047))) (node (node (lf 14027071633) (lf 102263507779642) (lf 14027071633) (lf 14027071633)) (node (lf 105015240155279) (lf 981883682330198068) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192783) (lf 1044959919126413348) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056411) (lf 8560027928508030550048) (lf 2056411) (lf 2056411))) (node (node (lf 50031738707979) (lf 981879282806915100) (lf 50031738707979) (lf 50031738707979)) (node (lf 93696104730989123407855638) (lf 102263038017594) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107586587) (lf 1044959921408114758) (lf 6107586587) (lf 6107586587)) (node (lf 3260711) (lf 8560118009296671146032) (lf 3260711) (lf 3260711))) (node (node (lf 1297089471455658008) (lf 1035947767908483100) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 12819308705) (lf 1022395190134030348) (lf 12819308705) (lf 12819308705)) (node (lf 1892455) (lf 7674737324360576057356) (lf 1892455) (lf 1892455)) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3457381) (lf 155653) (lf 155653)) (node (lf 1319057) (lf 126450683084828) (lf 1319057) (lf 1319057)) (node (lf 12685090977) (lf 1130488178260787212) (lf 12685090977) (lf 12685090977)) (node (lf 131407277777095) (lf 7010429358823966933006) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1646761) (lf 8926396444) (lf 1646761) (lf 1646761)) (node (lf 3154485291) (lf 95663954509870) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 1022420479572934678) (lf 14564335817) (lf 14564335817)) (node (lf 7449927759) (lf 8191210134026410508308) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 981897977524863054) (lf 1812111379) (lf 1812111379)) (node (lf 7010555477762724118670) (lf 98963563479092) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12396716473473078722576) (lf 1130507971215212582) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 69826975096895) (lf 8191102054232423186464) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12550627475) (lf 94566321848348) (lf 12550627475) (lf 12550627475)) (node (lf 11511025036863824265240) (lf 963883578277150798) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610245066907) (lf 1130525566756962392) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457327) (lf 7969840213335401267248) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 8412499018511429255212) (lf 99517413499043) (lf 99517413499043)) (node (lf 1459205866317692932) (lf 1022398488803180558) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 62129454227497) (lf 7305658328797149446158) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13624369291) (lf 94565516541959) (lf 13624369291) (lf 13624369291)) (node (lf 33538393350187) (lf 8486430111093989425198) (lf 33538393350187) (lf 33538393350187)) (node (lf 13624713357) (lf 1022420479841370138) (lf 13624713357) (lf 13624713357)) (node (lf 958515) (lf 7305658333195195957270) (lf 958515) (lf 958515))) (node (node (lf 10182836929063844724740) (lf 117656670666838) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879702697) (lf 113257214492726) (lf 11879702697) (lf 11879702697)) (node (lf 14564352149) (lf 1022435874480783408) (lf 14564352149) (lf 14564352149)) (node (lf 3227913) (lf 7305766425083811184672) (lf 3227913) (lf 3227913))) (node (node (lf 1946378253) (lf 927840484519739420) (lf 1946378253) (lf 1946378253)) (node (lf 94905178124558541550665770) (lf 1026938369496318038) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690001999) (lf 7674512144379207122956) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309881) (lf 8191210153817619808312) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952419553286) (lf 837764097147093036) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821732469624815622) (lf 1022424877082640398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 109412288176133264657432618) (lf 6789077440436839301140) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961593105863934074886) (lf 981883683739484212) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318390243469) (lf 8486529190285791756334) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 1130500274231050272) (lf 52232104501263) (lf 52232104501263)) (node (lf 1126035161941164210) (lf 8191237156723686408214) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14429642899) (lf 8926396512) (lf 14429642899) (lf 14429642899)) (node (lf 33538661834789) (lf 125352647884854) (lf 33538661834789) (lf 33538661834789)) (node (lf 103367511432038939215151126) (lf 1130507972691607612) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195157) (lf 7010555471708161441828) (lf 3195157) (lf 3195157))) (node (node (lf 10805764239) (lf 7516635164) (lf 10805764239) (lf 10805764239)) (node (lf 33539064438813) (lf 1026940569324912730) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690018385) (lf 7305631306099873546252) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293509) (lf 7969930291925018607676) (lf 3293509) (lf 3293509)))) (node (node (node (lf 598033) (lf 98965106622492) (lf 598033) (lf 598033)) (node (lf 7046766629) (lf 1026915281362780204) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 1022421578950361108) (lf 5436416071) (lf 5436416071)) (node (lf 1941613) (lf 6936714443421567451156) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 8321941509) (lf 5435957261) (lf 5435957261)) (node (lf 34637904994343) (lf 837768495059386420) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439694991) (lf 1044959918857977888) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577798329) (lf 7010555466210603302938) (lf 16577798329) (lf 16577798329))) (node (node (lf 14563877015) (lf 8926494832) (lf 14563877015) (lf 14563877015)) (node (lf 103915996881045) (lf 981886981804605498) (lf 103915996881045) (lf 103915996881045)) (node (lf 1549287205854838808) (lf 1130525565012131902) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3244321) (lf 8560118003799113007142) (lf 3244321) (lf 3244321))) (node (node (lf 855771900466610318) (lf 1035941170838618140) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 69823216705583) (lf 8456634464) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 7969822179145682452492) (lf 57731139018789) (lf 57731139018789)) (lf 3211609)))) (node (node (node (node (lf 286727) (lf 3539303) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 125351842578460) (lf 12013838499) (lf 12013838499)) (node (lf 1548449) (lf 1022408384273760268) (lf 1548449) (lf 1548449)) (node (lf 128108608413863) (lf 6125012664882062114830) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1812045835) (lf 8926494748) (lf 1812045835) (lf 1812045835)) (node (lf 3959775243) (lf 95665967775790) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 1022425977131155478) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 8191327227616722354196) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 1035941172919189582) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715618958) (lf 1026919679409291316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728595) (lf 1022435873809694758) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902398014) (lf 7674638256163890004000) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14698373275) (lf 837765192095219740) (lf 14698373275) (lf 14698373275)) (node (lf 1405154423310975000) (lf 981897976920883278) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1126021967331803290) (lf 5903597691702104670220) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244337) (lf 7969849220534656024624) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 125905692598437) (lf 810742497369554988) (lf 125905692598437) (lf 125905692598437)) (node (lf 15369543875) (lf 1022405085873045518) (lf 15369543875) (lf 15369543875)) (node (lf 15638257865) (lf 8191147080333092323342) (lf 15638257865) (lf 15638257865))) (node (node (lf 9887580933094851559428) (lf 95666571755566) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538124849165) (lf 8043744282121173909550) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906414733) (lf 1022425977399590938) (lf 15906414733) (lf 15906414733)) (node (lf 811091) (lf 7010555464011580047382) (lf 811091) (lf 811091))) (node (node (lf 12147957909) (lf 119855693693018) (lf 12147957909) (lf 12147957909)) (node (lf 797232803100295312) (lf 117655261069366) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14497235092) (lf 1044959919931719728) (lf 14497235092) (lf 14497235092)) (node (lf 3178765) (lf 7674737335355692335136) (lf 3178765) (lf 3178765))) (node (node (lf 2214830101) (lf 1026919677798285340) (lf 2214830101) (lf 2214830101)) (node (lf 94905178124557991190806554) (lf 117656200675414) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451415) (lf 6936651388628737638412) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440955) (lf 8560226100085774745656) (lf 3440955) (lf 3440955)))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 783718705347707014) (lf 963864886579478572) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023060679) (lf 1022439170734014478) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941707) (lf 6936669407425293664276) (lf 1941707) (lf 1941707))) (node (node (lf 11745222795) (lf 1035926879402246196) (lf 11745222795) (lf 11745222795)) (node (lf 130304007577741) (lf 1035923580129165358) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644899552838074382) (lf 1130506871300915232) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523800679) (lf 8560289131788860375062) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797335) (lf 8926511200) (lf 2214797335) (lf 2214797335)) (node (lf 31339638464533) (lf 8322416694) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631495) (lf 1022435875286089788) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326229) (lf 8560118002699601379364) (lf 3326229) (lf 3326229))) (node (node (lf 14966595727) (lf 963872580610506780) (lf 14966595727) (lf 14966595727)) (node (lf 68723570810925) (lf 1035947769519194202) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510288929) (lf 8560009903114404757516) (lf 6510288929) (lf 6510288929)) (node (lf 3260743) (lf 7969930293024530235454) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253511) (lf 102263641554972) (lf 1253511) (lf 1253511)) (node (lf 11342766245) (lf 94566322405420) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 1022435872601735188) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 7010510426915794632724) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731956877) (lf 9060728886) (lf 9731956877) (lf 9731956877)) (node (lf 34637770711055) (lf 927840487606960180) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297862) (lf 1022420480512458788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1777849) (lf 8191183115727181119514) (lf 1777849) (lf 1777849))) (node (node (lf 12416458905) (lf 9060728956) (lf 12416458905) (lf 12416458905)) (node (lf 846776247694688404) (lf 102262903668794) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564384921) (lf 1022431477776384068) (lf 14564384921) (lf 14564384921)) (node (lf 3195173) (lf 8191210143922015158310) (lf 3195173) (lf 3195173))) (node (node (lf 999903581619536014) (lf 981902372551442460) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1564859) (lf 125352782299236) (lf 1564859) (lf 1564859)) (node (lf 107598678076771388835266596) (lf 7969840193544191967244) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3342681)))) (node (node (node (node (lf 548875) (lf 3359083) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 126452159528988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1450145) (lf 1130506869958737932) (lf 1450145) (lf 1450145)) (node (lf 9076870068535266394278) (lf 6493974567954688507918) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9597722763) (lf 810742499852582956) (lf 9597722763) (lf 9597722763)) (node (lf 11611234443) (lf 8412553062806469427246) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 1130525562327777302) (lf 1663115) (lf 1663115)) (node (lf 131407076245678) (lf 6493974572352735019030) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013723795) (lf 113258758389838) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672361) (lf 98964368916532) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728707) (lf 1022418282294476848) (lf 1728707) (lf 1728707)) (node (lf 3195139) (lf 7010591498306157215776) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 95663954444316) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 113258154164302) (lf 12416622761) (lf 12416622761)) (node (lf 6510305309) (lf 5682263784414951669772) (lf 6510305309) (lf 6510305309)) (node (lf 3473717) (lf 8191291214212866113584) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 837764092583657516) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1876165) (lf 1130494775464869902) (lf 1876165) (lf 1876165)) (node (lf 1049465172316979368) (lf 7969840194643703595022) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11610988683) (lf 95666438111278) (lf 11610988683) (lf 11610988683)) (node (lf 90673421238057828838834188) (lf 8412697177994545545262) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129756332376204) (lf 1130522264061280282) (lf 129756332376204) (lf 129756332376204)) (node (lf 2023635) (lf 8191183113528157863958) (lf 2023635) (lf 2023635))) (node (node (lf 10256632912558071889926) (lf 119855089664005) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3959873587) (lf 119855089664054) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1022424879901212728) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 8560226086891635212320) (lf 3293453) (lf 3293453))) (node (node (lf 33537050976269) (lf 98964502642716) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 117656066588758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245099727) (lf 5903651734897633214476) (lf 122610245099727) (lf 122610245099727)) (node (lf 3309885) (lf 7674701321951836094524) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1237127) (lf 9060614149) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 981879284283686956) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023109831) (lf 1022401787740766228) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958091) (lf 6789122476433113088020) (lf 1958091) (lf 1958091))) (node (node (lf 7600842263877932630150) (lf 98964973010996) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 6936768500368374268044) (lf 95665968349230) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609573945543) (lf 1022425977802244128) (lf 122609573945543) (lf 122609573945543)) (node (lf 7986798647) (lf 7674566195271317061658) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825410069) (lf 125353251962980) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025196665124454420) (lf 927843786141843514) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571222) (lf 1044959920737026108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 7969849213937586257956) (lf 3277079) (lf 3277079))) (node (node (lf 14966546583) (lf 1035930175722176540) (lf 14966546583) (lf 14966546583)) (node (lf 12685107381) (lf 1035953265466703968) (lf 12685107381) (lf 12685107381)) (node (lf 1859683) (lf 7305649320498383061004) (lf 1859683) (lf 1859683)) (node (lf 3457359) (lf 8560289153779092930622) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1253509) (lf 119855827861532) (lf 1253509) (lf 1253509)) (node (lf 11879653541) (lf 6862999539014284247086) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 1022401787874983958) (lf 7047159881) (lf 7047159881)) (node (lf 15906676909) (lf 7010591491709087449108) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715085) (lf 102263641866298) (lf 10805715085) (lf 10805715085)) (node (lf 97318524510351) (lf 963869284625989684) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125265038) (lf 1022431475628900388) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1040507) (lf 8191210137324945391642) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 837764092583575580) (lf 1269787) (lf 1269787)) (node (lf 31339772698647) (lf 1026922978078392378) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777817) (lf 1022431477910601798) (lf 1777817) (lf 1777817)) (node (lf 3162407) (lf 6936804530807277813808) (lf 3162407) (lf 3162407))) (node (node (lf 53328528777233) (lf 117656200593436) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819341473) (lf 8456732784) (lf 12819341473) (lf 12819341473)) (node (lf 1062977070778040484) (lf 7969849200743446724620) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3342685)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 8456732700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 1022431474018287628) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 7674566188674247294990) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403045515) (lf 1026915281966759980) (lf 10403045515) (lf 10403045515)) (node (lf 12550758563) (lf 7896134300734210031662) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 1022407285701640218) (lf 14698504387) (lf 14698504387)) (node (lf 13577312605488510795824) (lf 8191075027137100775446) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 1026938371710943318) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124826914660876304) (lf 102261024309302) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134419) (lf 1130507971886301232) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 7674692299359418548256) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 95665833492508) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 8412697199984778100822) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 6789068428839538032652) (lf 1826911) (lf 1826911)) (node (lf 3178809) (lf 7969840217733447778360) (lf 3178809) (lf 3178809)))) (node (node (node (lf 303109) (lf 3416479) (lf 303109) (lf 303109)) (node (lf 56628540203047) (lf 7600896322462261133356) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151012419) (lf 1022420479036063758) (lf 56630151012419) (lf 56630151012419)) (node (lf 909387) (lf 7969930266636251168782) (lf 909387) (lf 909387))) (node (node (lf 43433863553039) (lf 95666572345390) (lf 43433863553039) (lf 43433863553039)) (node (lf 103915460059301) (lf 1035923578652721198) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535523139655) (lf 1022407286104293408) (lf 44535523139655) (lf 44535523139655)) (node (lf 2056371) (lf 8191201127926667378710) (lf 2056371) (lf 2056371))) (node (node (lf 10256777044238822162438) (lf 119855693938778) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824099) (lf 7516979254) (lf 12550824099) (lf 12550824099)) (node (lf 48934106488855) (lf 1022439173552586808) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 6936723459416915230756) (lf 3260687) (lf 3260687))) (node (node (lf 10805797015) (lf 119852807667740) (lf 10805797015) (lf 10805797015)) (node (lf 1548349) (lf 119854284406874) (lf 1548349) (lf 1548349)) (node (lf 122610177982670) (lf 6493974566855176880140) (lf 122610177982670) (lf 122610177982670)) (node (lf 3178821) (lf 8191237177614407335996) (lf 3178821) (lf 3178821)))) (node (node (node (lf 335879) (lf 95660598853637) (lf 335879) (lf 335879)) (node (lf 3825541159) (lf 1035922479141093420) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 1022413882368851988) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056395) (lf 7674566191972782178324) (lf 2056395) (lf 2056395))) (node (node (lf 3288473615) (lf 9060483126) (lf 3288473615) (lf 3288473615)) (node (lf 8707709974640019669132) (lf 98964502659124) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945487) (lf 1022435873407041568) (lf 122609573945487) (lf 122609573945487)) (node (lf 16577781975) (lf 6494001596149522546714) (lf 16577781975) (lf 16577781975))) (node (node (lf 5973155865) (lf 126451354222599) (lf 5973155865) (lf 5973155865)) (node (lf 103915996995733) (lf 963872583295090746) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777753) (lf 1130517868430622782) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 8191147093527231856678) (lf 3195163) (lf 3195163))) (node (node (lf 12819030159) (lf 963883575726948380) (lf 12819030159) (lf 12819030159)) (node (lf 103916332548268) (lf 126451354222688) (lf 103916332548268) (lf 103916332548268)) (node (lf 1892579) (lf 6936768482219049484300) (lf 1892579) (lf 1892579)) (lf 3260753))) (node (node (node (lf 1384593) (lf 125351036682247) (lf 1384593) (lf 1384593)) (node (lf 15637815465) (lf 8412526041208705155118) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 1022408384944848918) (lf 15638012103) (lf 15638012103)) (node (lf 8523751535) (lf 8191201126827155750932) (lf 8523751535) (lf 8523751535))) (node (node (lf 14027202705) (lf 102262098051079) (lf 14027202705) (lf 14027202705)) (node (lf 131403519221903) (lf 981883683135504436) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192777) (lf 1022413883576811558) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056379) (lf 6789149504627947126816) (lf 2056379) (lf 2056379))) (node (node (lf 10404224881745549475850) (lf 94564442800156) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 93696104730988573316399126) (lf 102263038115898) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107521051) (lf 1022435876628267088) (lf 6107521051) (lf 6107521051)) (node (lf 3309863) (lf 7010609521500759752752) (lf 3309863) (lf 3309863))) (node (node (lf 1297089471455658000) (lf 119854284357660) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1564857) (lf 1022398488668962828) (lf 1564857) (lf 1564857)) (node (lf 57731273252903) (lf 7969885229540465754124) (lf 57731273252903) (lf 57731273252903)) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 7516979228) (lf 2617548835) (lf 2617548835)) (node (lf 1548473) (lf 1022405085738827788) (lf 1548473) (lf 1548473)) (node (lf 131407277777063) (lf 5903633721598635327502) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7379454317793767374980) (lf 7516422151) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 1035923578652377134) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 1022421579084578838) (lf 15638077641) (lf 15638077641)) (node (lf 7449927727) (lf 8191237155624174780436) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570207763) (lf 113258623926350) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 98964368785460) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448521) (lf 1022424878693253158) (lf 14027448521) (lf 14027448521)) (node (lf 69826438225983) (lf 6789194540624220913696) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14698111123) (lf 94566456066076) (lf 14698111123) (lf 14698111123)) (node (lf 1405154423445291032) (lf 963883578411368526) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 122610245001371) (lf 1044959922616074328) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522863) (lf 8191201142220318539824) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 125905692565667) (lf 783720901484331052) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940559313576148996) (lf 1022399588314824718) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282128667113555558440) (lf 8191102044336818536462) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 94566926483500) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538393350181) (lf 927837188266770478) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906513093) (lf 1130506870898262042) (lf 15906513093) (lf 15906513093)) (node (lf 974947) (lf 7674593214670058078230) (lf 974947) (lf 974947))) (node (node (lf 10182836931263069331460) (lf 117656066375687) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11879702673) (lf 113258019799094) (lf 11879702673) (lf 11879702673)) (node (lf 14161584277) (lf 1130522265537675312) (lf 14161584277) (lf 14161584277)) (node (lf 3260681) (lf 7674701306558673305632) (lf 3260681) (lf 3260681))) (node (node (lf 4093878299) (lf 963869282075574300) (lf 4093878299) (lf 4093878299)) (node (lf 94905178124558541550665754) (lf 1035945568885276758) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701911) (lf 8191020978444014092300) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326265) (lf 8191237175415384080440) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 96218610196643) (lf 927836089560449068) (lf 96218610196643) (lf 96218610196643)) (node (lf 98531217821735768226848774) (lf 1022425976594284558) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958125) (lf 7010438369321756573716) (lf 1958125) (lf 1958125))) (node (node (lf 9961593105863866925062) (lf 98964972765236) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130304007577765) (lf 1026916380874407982) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644900102929465414) (lf 1022418281220735008) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389566565) (lf 8191246163922941165590) (lf 8389566565) (lf 8389566565))) (node (node (lf 963853893275631750) (lf 9060614240) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 29140480991253) (lf 125352782102582) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610110881991) (lf 1022424880169648188) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227925) (lf 8191147092427720228900) (lf 3227925) (lf 3227925))) (node (node (lf 12819112087) (lf 8321941532) (lf 12819112087) (lf 12819112087)) (node (lf 68723570860077) (lf 1026940570130219098) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690018337) (lf 7674566187574735667212) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342661) (lf 8191291220809935880252) (lf 3342661) (lf 3342661)))) (node (node (node (lf 598041) (lf 3624108037) (lf 598041) (lf 598041)) (node (lf 3825606697) (lf 1026915281496997932) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 1022424877485293588) (lf 5973286983) (lf 5973286983)) (node (lf 7584194661) (lf 7010501419716539875348) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 8926494774) (lf 3288604689) (lf 3288604689)) (node (lf 26941189316623) (lf 837768495193604148) (lf 26941189316623) (lf 26941189316623)) (node (lf 131406606491847) (lf 1022408385884373028) (lf 131406606491847) (lf 131406606491847)) (node (lf 16577667257) (lf 8191147086930162090010) (lf 16577667257) (lf 16577667257))) (node (node (lf 10805780629) (lf 9060712560) (lf 10805780629) (lf 10805780629)) (node (lf 846777897163571364) (lf 1026922976333529146) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12691792317210438467608) (lf 1044959920871243838) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277089) (lf 7010609516003201613862) (lf 3277089) (lf 3277089))) (node (node (lf 999887088542466190) (lf 113257214492700) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 69823216672815) (lf 8456732768) (lf 69823216672815) (lf 69823216672815)) (node (lf 64328208785445) (lf 8191183108030599725068) (lf 64328208785445) (lf 64328208785445)) (lf 3227993)))) (node (node (node (node (lf 548871) (lf 3228009) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 125352647884828) (lf 11476983971) (lf 11476983971)) (node (lf 12416589985) (lf 1022413881831981068) (lf 12416589985) (lf 12416589985)) (node (lf 131407143297191) (lf 6493947546356924235790) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812062219) (lf 8321728519) (lf 1812062219) (lf 1812062219)) (node (lf 11745468587) (lf 7896044228741662457902) (lf 11745468587) (lf 11745468587)) (node (lf 1695947) (lf 1022431474689376278) (lf 1695947) (lf 1695947)) (node (lf 16040911055) (lf 8560289130689348747284) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 113258624057422) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 1026919679543509044) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6107619411) (lf 1130522264866586662) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544365527102) (lf 7969786161343779700768) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120409073868947) (lf 927837185984806940) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622761) (lf 1026933971449806926) (lf 12416622761) (lf 12416622761)) (node (lf 1126020317460381850) (lf 6493893502061884063756) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260721) (lf 8191210149419573297200) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597579) (lf 3473779) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 810742498443296812) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543875) (lf 1130491476929937422) (lf 15369543875) (lf 15369543875)) (node (lf 15638257833) (lf 7305739393590442262542) (lf 15638257833) (lf 15638257833))) (node (node (lf 9887652990688889487364) (lf 1035923580867362862) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90673421238059478307651620) (lf 963865984212058158) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 129756332376260) (lf 1022431474957811738) (lf 129756332376260) (lf 129756332376260)) (node (lf 111830139851395718072385586) (lf 8191147084731138834454) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 119855827910746) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466419) (lf 117656066375734) (lf 1466419) (lf 1466419)) (node (lf 118761350267028) (lf 1022420481854636088) (lf 118761350267028) (lf 118761350267028)) (node (lf 3195149) (lf 7969885240535582031904) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477261) (lf 1035926877187244060) (lf 33537319477261) (lf 33537319477261)) (node (lf 103916399648923) (lf 8486529212276024311894) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364451407) (lf 7010438364923710062604) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473723) (lf 8560289150480558047288) (lf 3473723) (lf 3473723)))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 963864886713696300) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393151171) (lf 1130525561790906382) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941675) (lf 7674539170375017906196) (lf 1941675) (lf 1941675))) (node (node (lf 13892706443) (lf 98964972896308) (lf 13892706443) (lf 13892706443)) (node (lf 103915460010125) (lf 1035923580263383086) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300615) (lf 1022421579755667488) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523800663) (lf 6493974574551758274586) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410071) (lf 9060728928) (lf 3825410071) (lf 3825410071)) (node (lf 33538661720085) (lf 8456634422) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 999902478013808700) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162391) (lf 7010609514903689986084) (lf 3162391) (lf 3162391))) (node (node (lf 14966841505) (lf 981886979388424220) (lf 14966841505) (lf 14966841505)) (node (lf 68723570810909) (lf 119855089844314) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510223393) (lf 6936714439023520940044) (lf 6510223393) (lf 6510223393)) (node (lf 3293511) (lf 8191291221909447508030) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384583) (lf 113258757996572) (lf 1384583) (lf 1384583)) (node (lf 11879653543) (lf 94566456623148) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 1022439171136667668) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 6936768486617095995412) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 927843786745823290) (lf 10805715087) (lf 10805715087)) (node (lf 91277957943850287122169894) (lf 927840487741177908) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8191291231262545068174) (lf 1022421580024102948) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15638143161) (lf 7010609509406131847194) (lf 15638143161) (lf 15638143161))) (node (node (lf 14563942553) (lf 783720896249823260) (lf 14563942553) (lf 14563942553)) (node (lf 846777897163456660) (lf 102263037886522) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564384969) (lf 1022435875822960708) (lf 14564384969) (lf 14564384969)) (node (lf 3227941) (lf 7969930279830390702118) (lf 3227941) (lf 3227941))) (node (node (lf 999903581216882830) (lf 117654187327516) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 1564847) (lf 126452159610982) (lf 1564847) (lf 1564847)) (node (lf 130307766132901) (lf 8191201122429109239820) (lf 130307766132901) (lf 130307766132901)) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 126452293746716) (lf 1351717) (lf 1351717)) (node (lf 855787295642878112) (lf 1022421578413490188) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9076843046387410583718) (lf 6789122473134578204686) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403029131) (lf 837764097616855084) (lf 10403029131) (lf 10403029131)) (node (lf 11745452195) (lf 8486340039101441851438) (lf 11745452195) (lf 11745452195)) (node (lf 13893198019) (lf 1044959918186889238) (lf 13893198019) (lf 13893198019)) (node (lf 62129454063665) (lf 6789122477532624715798) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 981902375437156438) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672337) (lf 98964503134260) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728659) (lf 1022420481317765168) (lf 1728659) (lf 1728659)) (node (lf 3326211) (lf 8191183119025716002848) (lf 3326211) (lf 3326211))) (node (node (lf 18143888236557) (lf 1026916379263352860) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 113258020077646) (lf 12416622745) (lf 12416622745)) (node (lf 8389353501) (lf 5903624713299868942348) (lf 8389353501) (lf 8389353501)) (node (lf 3408183) (lf 8191327243009885143088) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 94564442882092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1022413881966198798) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 8191201123528620867598) (lf 909421) (lf 909421))) (node (node (lf 11611021453) (lf 95665967710213) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 981880384600621102) (lf 97318390292645) (lf 97318390292645)) (node (lf 129755929673868) (lf 1022439171539320858) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023603) (lf 7010609507207108591638) (lf 2023603) (lf 2023603))) (node (node (lf 10256777027746147745798) (lf 119855693922394) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550840499) (lf 119855223881782) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721043) (lf 1022425979412856888) (lf 52232775721043) (lf 52232775721043)) (node (lf 3162383) (lf 8191327234213792120864) (lf 3162383) (lf 3162383))) (node (node (lf 1946329101) (lf 102258474139676) (lf 1946329101) (lf 1946329101)) (node (lf 9224227824150619963546) (lf 117656200806486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14967070935) (lf 6493947545257412608012) (lf 14967070935) (lf 14967070935)) (node (lf 3309887) (lf 7969849227131725791292) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 8926396423) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 981879285088993324) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 1022405086275698708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958059) (lf 6936696429023057936404) (lf 1958059) (lf 1958059))) (node (node (lf 1187857) (lf 117656670355510) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 837768490630168628) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967751) (lf 1130512368859136032) (lf 131405666967751) (lf 131405666967751)) (node (lf 7986667575) (lf 7969714100451206758426) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972893717) (lf 125353252061284) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447603) (lf 8043744288718243676218) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076770979996205891734) (lf 1022424880303865918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293463) (lf 8191291207615796346916) (lf 3293463) (lf 3293463))) (node (node (lf 12819062927) (lf 102262098051100) (lf 12819062927) (lf 12819062927)) (node (lf 12685107373) (lf 125351842578528) (lf 12685107373) (lf 12685107373)) (node (lf 827491) (lf 7969732107153134878732) (lf 827491) (lf 827491)) (node (lf 3490127) (lf 8191327260602071187536) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1384581) (lf 6442680325) (lf 1384581) (lf 1384581)) (node (lf 12416524453) (lf 7600869301964008489006) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 1022405086409916438) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 8191183112428646236180) (lf 1941677) (lf 1941677))) (node (node (lf 11879456909) (lf 1026922978548154426) (lf 11879456909) (lf 11879456909)) (node (lf 105015240155303) (lf 963869284760207412) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092016033906830) (lf 1022435873675477028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1007707) (lf 7969930273233320935450) (lf 1007707) (lf 1007707))) (node (node (lf 32437539397651) (lf 927836086473162780) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638307581975) (lf 1035930177198932026) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1022435875957178438) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 7010591507102250238000) (lf 3211559) (lf 3211559))) (node (node (lf 1297054836503805968) (lf 119853210615836) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1564861) (lf 124805710831654) (lf 1564861) (lf 1564861)) (node (lf 1044961022799544484) (lf 8191210129628363997196) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 783720896786710572) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 1022435872064864268) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 7969714093854136991758) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476787339) (lf 1026915279751708679) (lf 11476787339) (lf 11476787339)) (node (lf 12550758539) (lf 8043708253324154880046) (lf 12550758539) (lf 12550758539)) (node (lf 14698504331) (lf 1022408385213284378) (lf 14698504331) (lf 14698504331)) (node (lf 974965) (lf 6936714444521079078934) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 117656670568534) (lf 1220629) (lf 1220629)) (node (lf 97318524526761) (lf 102262903357494) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569923) (lf 1022424879364341808) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 7969840204539308245024) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025429) (lf 95665967710236) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638710399003) (lf 981902374027870294) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034775) (lf 6936642381429482881036) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211577) (lf 8191201146618365050936) (lf 3211577) (lf 3211577)))) (node (node (node (lf 565253) (lf 3441021) (lf 565253) (lf 565253)) (node (lf 88858040197222780681601030) (lf 837764095133827116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687948871) (lf 1130506870092955662) (lf 56630687948871) (lf 56630687948871)) (node (lf 909355) (lf 8191327224318187470862) (lf 909355) (lf 909355))) (node (node (lf 9961448974183116652550) (lf 98965106638900) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 95119232770189) (lf 95665028595758) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232238784583) (lf 1022408385615937568) (lf 52232238784583) (lf 52232238784583)) (node (lf 1859795) (lf 8560136009401529499670) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 125353251864672) (lf 10268893331) (lf 10268893331)) (node (lf 12550824083) (lf 8322285622) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470535) (lf 1130525564609478712) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293455) (lf 7010510435711887654948) (lf 3293455) (lf 3293455))) (node (node (lf 10805797007) (lf 6442893340) (lf 10805797007) (lf 10805797007)) (node (lf 33539064504365) (lf 119855089713242) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338137) (lf 6789122472035066576908) (lf 6510338137) (lf 6510338137)) (node (lf 3195205) (lf 7674737350748855124028) (lf 3195205) (lf 3195205)))) (node (node (node (lf 598023) (lf 95666437472284) (lf 598023) (lf 598023)) (node (lf 7046766631) (lf 94565516967980) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 1130500273425743892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056363) (lf 7969714097152671875092) (lf 2056363) (lf 2056363))) (node (node (lf 5435957263) (lf 125353251864630) (lf 5435957263) (lf 5435957263)) (node (lf 8707709976289488437388) (lf 7896044232040197341236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967695) (lf 1130522264463933472) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023657) (lf 7010510430214329516058) (lf 2023657) (lf 2023657))) (node (node (lf 10268893333) (lf 126452897906790) (lf 10268893333) (lf 10268893333)) (node (lf 99517816152213) (lf 981886979791339578) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549291054346977352) (lf 1022435875420307518) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3244315) (lf 8560081975002093977638) (lf 3244315) (lf 3244315))) (node (node (lf 14966513807) (lf 981897974504865820) (lf 14966513807) (lf 14966513807)) (node (lf 1564735) (lf 126452159529056) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 7010555458514021908492) (lf 1859779) (lf 1859779)) (lf 3342673))) (node (node (node (lf 1646737) (lf 125353386082332) (lf 1646737) (lf 1646737)) (node (lf 15637881001) (lf 810743598894448686) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 1022413882503069718) (lf 14027399365) (lf 14027399365)) (node (lf 7584211023) (lf 8560136008302017871892) (lf 7584211023) (lf 7584211023))) (node (node (lf 7674638256168252850316) (lf 102263507877946) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 96218744414351) (lf 981883683269722164) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396644407632502259728) (lf 1022418281623388198) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389566525) (lf 7010510433512864399392) (lf 8389566525) (lf 8389566525))) (node (node (lf 10404368996933625331722) (lf 1026915279751708700) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1515577) (lf 8043744299713359953998) (lf 1515577) (lf 1515577)) (node (lf 52232909840411) (lf 1022439175163199568) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375405) (lf 7231970450385677025328) (lf 3375405) (lf 3375405))) (node (node (lf 1297089471455625232) (lf 119855089664028) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564849) (lf 1130484879725854732) (lf 1564849) (lf 1564849)) (node (lf 108203214782563847118798918) (lf 7969930265536739541004) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795))))) (node (node (node (node (node (lf 90119) (lf 3424615) (lf 90119) (lf 90119)) (node (lf 11208532131) (lf 8322285596) (lf 11208532131) (lf 11208532131)) (node (lf 12685025441) (lf 1130491476795719692) (lf 12685025441) (lf 12685025441)) (node (lf 135805324288199) (lf 7305586271203111387150) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1138699) (lf 9060614172) (lf 1138699) (lf 1138699)) (node (lf 3959808043) (lf 95665028251694) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 1130507970141470742) (lf 15638143177) (lf 15638143177)) (node (lf 8523735119) (lf 7969930269934786052116) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812127763) (lf 113258758144078) (lf 1812127763) (lf 1812127763)) (node (lf 8781442908838841073806) (lf 98964503003188) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448465) (lf 1022425978204897318) (lf 14027448465) (lf 14027448465)) (node (lf 14093884496544902529118) (lf 6936768493214165762080) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12550627467) (lf 810743593928343580) (lf 12550627467) (lf 12550627467)) (node (lf 11511025036863824265240) (lf 981897974907617358) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126021967331868874) (lf 1044959923018727518) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178801) (lf 8560136023695180660784) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 783720901618548780) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459221259681832964) (lf 1130485979371716622) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 13282160193960348811304) (lf 6936768483318561112078) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1155085) (lf 94566456066055) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 927837189072076846) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027366541) (lf 1022421579353014298) (lf 14027366541) (lf 14027366541)) (node (lf 974931) (lf 8191102048734865047574) (lf 974931) (lf 974931))) (node (node (lf 10268876947) (lf 117656804884566) (lf 10268876947) (lf 10268876947)) (node (lf 11879686313) (lf 117654187327542) (lf 11879686313) (lf 11879686313)) (node (lf 14564237461) (lf 1022439173015715888) (lf 14564237461) (lf 14564237461)) (node (lf 3293449) (lf 7969849211738563002400) (lf 3293449) (lf 3293449))) (node (node (lf 18143888187405) (lf 981883680853491740) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124558541550600218) (lf 117655261151318) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701903) (lf 8559955859918876213260) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359035) (lf 7969930289725995352120) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 8043744281021662281772) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007083520195) (lf 1022431474152505358) (lf 127007083520195) (lf 127007083520195)) (node (lf 1941731) (lf 5903651739295679725588) (lf 1941731) (lf 1941731))) (node (node (lf 11745239183) (lf 1026919680013271092) (lf 11745239183) (lf 11745239183)) (node (lf 103915728511117) (lf 1026916381008625710) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 1130504672277626912) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 8191291199919214952470) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 8926494816) (lf 1253401) (lf 1253401)) (node (lf 33538930286629) (lf 126452159529014) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804250415303) (lf 1022425979681292348) (lf 135804250415303) (lf 135804250415303)) (node (lf 3277077) (lf 8560081973902582349860) (lf 3277077) (lf 3277077))) (node (node (lf 14966595735) (lf 8456159260) (lf 14966595735) (lf 14966595735)) (node (lf 68723570860061) (lf 1026940570264436826) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332689952801) (lf 7969714092754625363980) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 8191327249606954909756) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014184452) (lf 9060139036) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 1035922480617537580) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 1022425976996937748) (lf 7047028807) (lf 7047028807)) (node (lf 8389533805) (lf 8191093040436098662420) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436088337) (lf 8321941511) (lf 5436088337) (lf 5436088337)) (node (lf 34637904994319) (lf 927840485727911988) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609439662223) (lf 1022413883442593828) (lf 122609439662223) (lf 122609439662223)) (node (lf 1908953) (lf 7010591495007622332442) (lf 1908953) (lf 1908953))) (node (node (lf 12416393365) (lf 8456634375) (lf 12416393365) (lf 12416393365)) (node (lf 846777897163571348) (lf 1035930175722487866) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1549291054346862616) (lf 1130531062570352702) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3326241) (lf 8191201136722760400934) (lf 3326241) (lf 3326241))) (node (node (lf 999903581619568790) (lf 113258019799068) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1432179320012849198) (lf 1035953266943115364) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 107598678076773038304280644) (lf 7010609501709550452748) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277145)))) (node (node (node (node (lf 155659) (lf 3260777) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 125352782102556) (lf 12013854883) (lf 12013854883)) (node (lf 1515697) (lf 1022418279878557708) (lf 1515697) (lf 1515697)) (node (lf 135805189808295) (lf 7010456380421731205134) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2885902347) (lf 9060712476) (lf 2885902347) (lf 2885902347)) (node (lf 11611234467) (lf 8043618181331607306286) (lf 11611234467) (lf 11611234467)) (node (lf 1663171) (lf 1022435872735952918) (lf 1663171) (lf 1663171)) (node (lf 16040911023) (lf 6789095455934860443670) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 113257214492679) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 1035926878664048692) (lf 1450033) (lf 1450033)) (node (lf 1761491) (lf 1022439172344627238) (lf 1761491) (lf 1761491)) (node (lf 115457101795695841518534718) (lf 8191147090228696973344) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 120409073868939) (lf 963865983540641820) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416622745) (lf 113257214640206) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 6936615359831718608908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309873) (lf 8191237171017337569328) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 810742499248603180) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646789) (lf 1022407284896333838) (lf 1646789) (lf 1646789)) (node (lf 15638241481) (lf 7969822180245194080270) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887652997285959254020) (lf 95666438012974) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 90673421184014633310388236) (lf 963865986091106350) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114362766885004) (lf 1130517866014703642) (lf 114362766885004) (lf 114362766885004)) (node (lf 2056439) (lf 6936804516513626652694) (lf 2056439) (lf 2056439))) (node (node (lf 1237015) (lf 1026940570734198874) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 119853210615862) (lf 3691421747) (lf 3691421747)) (node (lf 14094467220) (lf 1022421581366280248) (lf 14094467220) (lf 14094467220)) (node (lf 3244301) (lf 7969930276531855818784) (lf 3244301) (lf 3244301))) (node (node (lf 2214830093) (lf 98963563118620) (lf 2214830093) (lf 2214830093)) (node (lf 105015911211163) (lf 1026938371241181270) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364418639) (lf 7969669056758351577100) (lf 69825364418639) (lf 69825364418639)) (node (lf 3506491) (lf 7231979464182001549372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 581639) (lf 113258757996549) (lf 581639) (lf 581639)) (node (lf 1035920284480454790) (lf 981879283209945132) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127007486173379) (lf 1044959917650018318) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958115) (lf 8191048004439824875540) (lf 1958115) (lf 1958115))) (node (node (lf 113811198697611) (lf 98965107212340) (lf 113811198697611) (lf 113811198697611)) (node (lf 130303739076749) (lf 95665834033198) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945547) (lf 1130507970812559392) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523800631) (lf 6789122479731647971354) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893719) (lf 1035953267547095140) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593337380) (lf 8456732726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571270) (lf 1022439173821022268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211543) (lf 8191201135623248773156) (lf 3211543) (lf 3211543))) (node (node (lf 10403111055) (lf 102261024309276) (lf 10403111055) (lf 10403111055)) (node (lf 68723570745373) (lf 119855224062042) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332287299617) (lf 7010501415318493364236) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342663) (lf 8560226103384309628990) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1646727) (lf 117656804573212) (lf 1646727) (lf 1646727)) (node (lf 12416524455) (lf 94566456721452) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 1130525562193559572) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 7010555462912068419604) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456911) (lf 963872580610506757) (lf 11879456911) (lf 11879456911)) (node (lf 91277957943849737030778894) (lf 8043744285419708792884) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781587041621250719886) (lf 1022424878559035428) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 135255501242552) (lf 8191201130125690634266) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 14564139161) (lf 810742494416699420) (lf 14564139161) (lf 14564139161)) (node (lf 34638441930791) (lf 8486529196882861523002) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384921) (lf 1022439174357893188) (lf 14564384921) (lf 14564384921)) (node (lf 3260709) (lf 8191291208715307974694) (lf 3260709) (lf 3260709))) (node (node (lf 1318945) (lf 117655261069340) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 126452293828710) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 8560136003903971360780) (lf 128108474179749) (lf 128108474179749)) (lf 3391835)))) (node (node (node (node (lf 548883) (lf 3457387) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 8322416668) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 1022424876948422668) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 6936696425724523053070) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11476770955) (lf 963864884028997637) (lf 11476770955) (lf 11476770955)) (node (lf 12550791339) (lf 837765196524503086) (lf 12550791339) (lf 12550791339)) (node (lf 14698537163) (lf 1022405086678351898) (lf 14698537163) (lf 14698537163)) (node (lf 13577312605488510992464) (lf 6936696430122569564182) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 981902375571374166) (lf 12013756563) (lf 12013756563)) (node (lf 11215841098488869093392) (lf 98964503232564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 1130506872374657072) (lf 14698602707) (lf 14698602707)) (node (lf 3416479) (lf 7010609512704666730528) (lf 3416479) (lf 3416479))) (node (node (lf 33537319477275) (lf 1035923578652311580) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515689) (lf 113258154393678) (lf 1515689) (lf 1515689)) (node (lf 8389402653) (lf 6051198665889813790732) (lf 8389402653) (lf 8389402653)) (node (lf 3424567) (lf 8560289146082511536176) (lf 3424567) (lf 3424567)))) (node (node (node (lf 106501) (lf 3375485) (lf 106501) (lf 106501)) (node (lf 8412526040113757855876) (lf 94566321930284) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630151028807) (lf 1022418280012775438) (lf 56630151028807) (lf 56630151028807)) (node (lf 893003) (lf 7969849201842958352398) (lf 893003) (lf 893003))) (node (node (lf 774698310208405636) (lf 95666438127662) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511147) (lf 981880384734838830) (lf 103915728511147) (lf 103915728511147)) (node (lf 129756332327052) (lf 1130525562596212762) (lf 129756332327052) (lf 129756332327052)) (node (lf 2056419) (lf 7305757412386998288406) (lf 2056419) (lf 2056419))) (node (node (lf 84023517546404981246148614) (lf 119855089664007) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148170915) (lf 125351037239350) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 1022431476971077688) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211535) (lf 8560262115688654241824) (lf 3211535) (lf 3211535))) (node (node (lf 4093878293) (lf 113254932594716) (lf 4093878293) (lf 4093878293)) (node (lf 9224218816401005428890) (lf 117656200904790) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967070927) (lf 6936669403027247153164) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 8191210156016643063868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 94560953008133) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 981879285223211052) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 1022407285298987028) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859787) (lf 7010483405318030360596) (lf 1859787) (lf 1859787))) (node (node (lf 1140973581) (lf 119855693643830) (lf 1140973581) (lf 1140973581)) (node (lf 8707655931444491223180) (lf 98962489393204) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 1022431475360464928) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023655) (lf 8191075029336124031002) (lf 2023655) (lf 2023655))) (node (node (lf 3825475609) (lf 125353252077668) (lf 3825475609) (lf 3825475609)) (node (lf 101716973740181) (lf 963872581281824826) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061472918) (lf 1022425979815510078) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326231) (lf 6789194543922755797030) (lf 3326231) (lf 3326231))) (node (node (lf 14966546575) (lf 102262903357468) (lf 14966546575) (lf 14966546575)) (node (lf 103916399665325) (lf 125352647884896) (lf 103916399665325) (lf 103916399665325)) (node (lf 843875) (lf 8191093036038052151308) (lf 843875) (lf 843875)) (node (lf 3178833) (lf 8560262142076933308496) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1646725) (lf 6442680327) (lf 1646725) (lf 1646725)) (node (lf 15637749925) (lf 8043591159733843034158) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 1130491477466808342) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 8560117993903508357140) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 1035930177802911802) (lf 14026940557) (lf 14026940557)) (node (lf 97318524477583) (lf 981883681256456244) (lf 97318524477583) (lf 97318524477583)) (node (lf 1712209) (lf 1022439172210409508) (lf 1712209) (lf 1712209)) (node (lf 1007675) (lf 7010501426313609642016) (lf 1007675) (lf 1007675))) (node (node (lf 50031738724379) (lf 963864884028997660) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730989123407855654) (lf 102262903799866) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376087579) (lf 1022439174492110918) (lf 6376087579) (lf 6376087579)) (node (lf 3227943) (lf 8191183127821809025072) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164750401552) (lf 1026940568519524380) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12819308721) (lf 127558583541864) (lf 12819308721) (lf 12819308721)) (node (lf 1062975421309026468) (lf 8191237151226128269324) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 6862972516317008347180) (lf 95119098552483) (lf 95119098552483)) (node (lf 8338874188302428700867) (lf 1022439170599796748) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273498665) (lf 8191075022739054264334) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624270987) (lf 1035922479140667399) (lf 13624270987) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 927837187193028654) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027415749) (lf 1022413882771505178) (lf 14027415749) (lf 14027415749)) (node (lf 958563) (lf 8191093041535610290198) (lf 958563) (lf 958563))) (node (node (lf 83417800140907063963435012) (lf 117655261069319) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 102263037575222) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 1022425978875985968) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 8191201133424225517600) (lf 3178761) (lf 3178761))) (node (node (lf 1946378261) (lf 98959670804508) (lf 1946378261) (lf 1946378261)) (node (lf 33539064422427) (lf 981902374833176662) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332690034767) (lf 7010429357724455305228) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227961) (lf 8560136028093227171896) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1155205) (lf 3473789) (lf 1155205) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 837764096207568940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98530627489893313900199942) (lf 1022421578547707918) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811051) (lf 5903633724897170210836) (lf 811051) (lf 811051))) (node (node (lf 9961593089371192508422) (lf 927840488345157684) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915460059277) (lf 95665833902126) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523106831) (lf 1130494776672829472) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859763) (lf 7674701301061115166742) (lf 1859763) (lf 1859763))) (node (node (lf 118207768879251) (lf 126452763508832) (lf 118207768879251) (lf 118207768879251)) (node (lf 837768498751226002) (lf 8456503350) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232641372183) (lf 1044959920468590648) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 6789194542823244169252) (lf 3326223) (lf 3326223))) (node (node (lf 12819112091) (lf 125351036895260) (lf 12819112091) (lf 12819112091)) (node (lf 33539064504349) (lf 119855223930970) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338129) (lf 6936696424625011425292) (lf 6510338129) (lf 6510338129)) (node (lf 3227973) (lf 7969885255928744820796) (lf 3227973) (lf 3227973)))) (node (node (node (lf 204817) (lf 95666571690012) (lf 204817) (lf 204817)) (node (lf 3288670245) (lf 94566322274348) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 1022418280415428628) (lf 1646665) (lf 1646665)) (node (lf 1663147) (lf 8191075026037589147668) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 8926396470) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 837768493180338228) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 1022439171941974048) (lf 122609439695047) (lf 122609439695047)) (node (lf 2023641) (lf 8191102050933888303130) (lf 2023641) (lf 2023641))) (node (node (lf 10805780631) (lf 126452763705446) (lf 10805780631) (lf 10805780631)) (node (lf 103916265447573) (lf 981886980865081402) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210438467608) (lf 1130522266477199422) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178785) (lf 6936804525309719674918) (lf 3178785) (lf 3178785))) (node (node (lf 14966841495) (lf 113256140750876) (lf 14966841495) (lf 14966841495)) (node (lf 34638576148527) (lf 126452293746784) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859747) (lf 8191147079233580695564) (lf 1859747) (lf 1859747)) (lf 3424599))) (node (node (node (lf 1384601) (lf 126450682527751) (lf 1384601) (lf 1384601)) (node (lf 8560118009301034123428) (lf 837765192095285294) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270277) (lf 1022418280549646358) (lf 14564270277) (lf 14564270277)) (node (lf 7584210991) (lf 7305766418486741418004) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 963883578881130574) (lf 1204243) (lf 1204243)) (node (lf 105015105872015) (lf 1026919677798645812) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716465226540187664) (lf 1022420480646676518) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389500989) (lf 7674593220167616217120) (lf 8389500989) (lf 8389500989))) (node (node (lf 10404369013426366930962) (lf 1035922479140667420) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 31339772813353) (lf 963883576398102606) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825607806998102042) (lf 1044959922079203408) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3440941) (lf 7305757426680649449520) (lf 3440941) (lf 3440941))) (node (node (lf 10625756950164750401552) (lf 119855223881756) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1564833) (lf 1022399588180606988) (lf 1564833) (lf 1564833)) (node (lf 108203214782563847118798886) (lf 8191327223218675843084) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p35251 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x201c41887d0a2670e441b451318ad2153a39ac825100502fe02488330e6a02fa897c049017d44b634085fc8fb707f43ed881b0ec91c8e417872300cd439e3ee81f70f6e1d9a280c50121ce019a895c6c50cd617541b48367042a0eec2f4870122532004418883c85eb0bd4126510583fa44142b251278fc21d36419874c905320ec41486aca24b12fc29d8900a24707dc881d1030ea144863f18743906a1d0a88fc3c11479447651883c11485446e87f8720a2331d8c0ff51178f1e1fd439e5115820204d25c2d1150b3a167c2d08b84a22b44545c985a9175544562d585ad16fd2e865c385af17312e2e5d085a317152df62d285a716f9444e37c911197ca41565de85ab17511cb682a872ca21f116427a510d87ca2a5a87bcb1d21ee2d3a56cc33106662b623cbc8310f2d442e364882b906220ac35647e5905e1f92884c75f220f20cc39a51058fca440e4178762a2030f7c5a750ff906a1cb287ec333167943ee1b99060a1f30f8487bc3e3151143d607c8084a1e71cb441a874ea1e316845cd4b818b5616b45c050ef9fd61e52876c5670e4b019c39287e6a1cf439c39150eb88de05642e785670a0643a63f290e7905e1f624acc05106191db6417876c92af255c4ac8084a1cb03c404250e382de0212800c6890d9a4002870c285078a0e9a86fc25f0431437620e84190a51436e19e833b212d436637b83e10ff51f7e41887de8ffb1ff43ea50d781f6021286ac7b90f6120264128808a0e31bdc1f09070908321043d387098de61c2435483a2a1a7404441b50d1a122198283ac5d720e9433e36586810e0d433632b86bd0b19432e21e85fca1930cec29484290069431e24684aca18b12040424fdb8df61fa41db8fdb06760cf484d475990661d62861c7651fb31c9403347e98df6197c14d829d1fb11e7e3b1882f0f3d1e8e3f4877d8fea1e8a38ec71d0ef9430633d8706902f205c32150998df61b0419d833d2132163a41cc6fb0b121b041dc47178e2e20e285fc71d106e1c0285ec6fb052e0fa41da50bb81a213c285cc433095942de360852a8fdb210c3f6470d8de61c3285ac6fb053a063c1db50b38d0e1c323fdc6cf0e151c6638c87faa0bf019c82f838aa16319ec3678706a15f06846fa50ad8a26145401a508f8df6423a855c6fb031642322abc30f0d3515462ab86b30aa142a634486f30d9e0f9438444958932125401a50a78de61b2c34087088c03175c30050a58bb61a3422986db0c2d428e2469086a14309c413585f2a13f176c2ef824c902b205438348138e3a204c321509d8c8620dc42188128fe31c643f847ef90761fba84dc49d2133126c01a50978926123c01a5009a0121fba84ac61b0bfd424e83d8846a12317742ef8034a11f0fac1dc508d8a2e16d42c7508b8d9a16bc38350899fbe2072843c6752085421633d90838de61c22840c20f04a541fe068829707de0c2283ec3110d351e1683588408e371c6c3c2507b9062201a83cc28705d941de141831105d941d621e8600a0e71c3c83482eca0031bd414383e302ee4004387507186660e8a837c28706660eaa383c6f30e0d41b625684f70d2d41ae42188368f0720943c150698f062094424506784961a3c127506580aa092c3478402a0c700fc828812ca0c30e24033905f8f421c9640d8724a0bb106422b505b808609ac1038232816f00fc16380b6a0b30544081811f03f2415e3a19055906a1d820c0c5170b1105fe0c0800f02fd414e06f81f4a0a3043c08686c29e5b0cd41d84f2b9e563cb42318f2e9e5711942378f2aa09f01040b38084a06b182c23d9034a09b176c3068660a097081c118504980ae106c2468454a08f09b413582d4a08b334c2318cd689bf137c822845b08b2134c20c84aca08b11d423b84ac89bf137c22e50438df60a4433050418d1a1234330503580aa40d281fc05504de021281ec10b025940ee1328382a073042c0b3812ca06f0a3433a84910cc140d6127803308b140ce23b84d30a1140c602b847b010940be1669028a05b042c1b0812ca05740a433a82d4a05300fc05b476b906a1daa813c055204d100e13590288003004400082190cda08721fcc3f9081a100c7bd502980aa081c127502585ea4092813c24f00420212812c05504da0942811c013000e0004033843f0e3e1f1e41987c6a0430e5c1cc8084a03f1214042501d905620c43d5501b831640661f59004a02f1a4427a50158db215b42a75013830a062401a501190861e9a805c6f306661b3c1d58fed0e1128468058a10a01f1244806c6f90a22161a805c59717d9402638b88448a3f147c2c75007889a00d27f4c6f91fd1401637d829107aa0ed2801c6f307c61a24143870d20033fb41d34fff866a0daa2f8c5d90be13ff62888ffb8df212442c64ff987220d9a7fbcfdf0ff13fd621580349fe708a40424fe78df23f9a2d9c6f90a2e16cc24b858e9fe3176421985f69fdf1b1c33783cb0e013fa6288858c9fc71bcc7f747a98de63fa438e88371fc61ea438b88451fdf1c2c386869d0c6a1c027f1c3a50d463f8a7f6c8451fd720ec3d44fe98de61e9c42083a50d521c2a7f3c517092e16cc2c34fe586620e8a7f1c3a70c721c023ebc73510661f5a40ac643108a20ec40a4fe18676093a7efc84310813f7638c884a9fb7163436083b69fb3163428fc51d0a3e00d222ec41b08b9) (ReplayFast.packedGroup 6 0x47061f491c0a39b08b42f951cba126453a8e4c5d70da620aa8e3c29d0769471630c8612a38708b42fb51c1852e46728dfc727106d430e86181f4a37b1c8c39c51bb8cbe0b628dcc33307492b865708b13077e2dda570c3cd078e2b82868c26f04a128b651683cd079229aa516cb13079e28b21d7c18f031a0ebc86851b7885214a28dac33506cd46ce11691b18ce617da8d7c6910cc143268648b3aa35b14447fe818f20e546ae14883b0a3530cd43614b319676164459851a7852246728d2c29b23470a7485651a1812e40a28cfc22305a9428636b90a0a33b0f4c796519b8c5244528ccc3e922f14646015833ea14318a430886150c8a1a3c85091910495465e2888528a32b1e1438051938d1e18428c8c2070be5463e20c8454a31b143c294518b84e2092a8c4c20f0495461e21187c500cd4616288842f0a5110c633884310be1460e4148844a3030a5c186517f84fa18ca8bec30906160a54127517b82ce04b28bcc29707614566828812ca2af03948a0c7210f1e0c6289ac26904b620d2896c511086614a2895c7130e6d42e633890b8a2370c941918084a22b19c421985f0a21f09cc11b50eb84f618ca870c329064e021218dc7210f1e0c6a86fc5170b0d432e14383aaa193165c4e147d18fa21f7c2a044ed8ca613b283bc41908b141ce19e90c8a0df00dc88d50638de244aa82cc6f320e540b6012910ea01705948314fe58326416228fc6f90a3d3f7607390ea90871b4486544df80ae137a41dc3e1201520d62eb8fdc90671be48ab48318df644d2417c1a9228120b637b8fe4904f012c88a48258bae44b217ac05505e9208e36c915890371bdc87048198076437a40bc67f20ed20461ef906e8ff71bcc3fd480f82ce40b21d3c6f7074d179e2ea85e6823f00e408f45fd8bae17f210dc03b0435087601d821c843300ec10c4423807a108a212c03d084902b601b80ac815f00dc05740a9806e02a2055c037015502c601b80b0826f012c09b4135809604d209dc04b027504e602581388267012c09941238072048a05ec0490179030602480c0818b012406240c38092030a11fc04d047d09060268240847b013411e412580720492213c03d084d090e0268242824300e40904441809e1102221c04f088510fe027843e888b013c222470b8de61c2a2ffc5d70bfd1ffe41d87fe8e4f210c39347c190361f023bcc81b0ef11dbe40d876e8e63206c398480d9036203a3c6c81b0f191cee40d873a8f97206c3e547bf905e20323dcc82f0f7d1dde41787768ea320bc3a84745905e1d123ccc7b90f31200641288168fef2094411479190621e423fac83110011ede3db87f68fe71edc3f947c58f6e1f123f5c7b70fd51f763db87dc8f9f1edc3e747bd8fea20423dac7f50f691ece3fa87b28f1f1fd43c7477b8fea1dea3b8c7f50ee11c4e41a87128ee720d43de475b906a1d6a388c8330e211ca641987728d5b20b43564727904e1ab2321c8190c85019e39480668e431c9c033471f8e42019a38ac71f00cd006e38a801a8e271c4c00d5177842a17aa84ac6790bae4252859c6f321650e8e37b83a287571bdc1d543a58dee0e921d4c6f707511c3e379870e8aff1bd42bf45e98baa17a22f5c5d50bd5459e02b9166a2b717748ad508180aa4202832c26b20c9419e02a9066816f03d405b50a18bb2428282ec05720b941fe348907ea1171a1c845508d8df242320c0c6f903013cb637d8f2ca09709ac8255039808240e281ac271206940f6020903ca2eb0254817424b80aa092a126c0550499093e02a824e84a70154129445980ae116222bc05708ad115602b845488b7015c22d445d80ae1172128c05504a108c602182309fc301547f0458b8df2162a2c4c6f90b110ee637d83b88b1f1be42c745878df2161a2c6c6f90b19084e2ef8212883f177420f412d808204b2069c05101a5185e2ed8616828b014c0a245f38bb217ca2fac5d90be918562ed86148c27176c30946118bb61842117c043045d08de02182368467010c1194235808608d21d8c6fb07610ece37d83b2876b1bec1da43b78df60eda7f7c6f11fdd17de2ec85f6a2c31bc48b050cd8df2433284fc055213d1c46388801aa2e705348305171813e19828b7c6c3023645aa8b6c659053a0a6c36185198a32146c01a516b8cb2195c0529090a2d33d647b983731d513f7634085fe8fab1bcc34384c70e1e3f743ea51678836115a8b2c05100aa0c1a8b1c66d042e0ab28b0c6f50de62f428afc6cb0d9a2ec28aed15d0b4e16945c1515d972216bc5d4510f805a1264887515b88f211fc20f51598ade15528abc5110d8545560d581af1b49454e6e081b51cad45467918e19097e3c92401c39106d91ec63d887b9100542fe37890bea29f175c34286d3229d45361f1914ca29f08ec2ff514d8d12210637888408f4f054c830471d8e3a1e9a8a5c6c50cd61c0637887008f0320943c051498336325a8a3c04100863184675834b1a5941ae02080431ffd3f961438fe490831c0483588409f5f3ebc7dc47d3904a1f4a7d7c5e31f5d45162d58706a28745046df819b1da145060c981a71b6d42fe85f87a6a27f01040219132a27b0cfc361513b8dee0a1c1ef83a2900721348534793900620943c9477f900220c43bf51398f061eb280ed01d0d5944de12b8d10a26b0bcc17c83b8a237019c88d80b0900f)) (q (ReplayFast.packedGroup 6 0x29dc55850b58852107a835c83315271b5c3494a23944641ac1e783cd078e29cc54986e1143d41b635a8364a0d7150c33387010b2a1b1c53c8ab11572176428886f908664454338912d0bee14bc1ae927c9447150c3338a2307761c0436383d314f12ace21986710bee0d8c2974a238a86199c2ca8a230e021b1c53c8ab3066a10cc33891c31562124485a84b5095a03dc8144ab394ee2aca511c595079e0f3453c906b1446406c559506b8ce210cc8e18a20955708b433982d4951b1ffc40f46e1845a19cc7f845438a861b841dd8a8c90bb19c425684b50be203dc318862f01091b8637085430b22165c42f885d1316264453f91850a223ff48a585290a564a241e08429021619d44c383910256438437e80b50166021401a821f152b0cdc1b246fd85ba0b64111829300691b8633386e1152a150c2cb85910dfa261c7f7885f10ba26444b68a7f0a223ff424891ad031a063c294858723ba4244210859b07ba20cc4c487fb0dae21244cb87350c36179a54ac7010b2e1b1c4c346e18a861b84546d14b0b2e164453fc995225a2642370c59707761b842c88aaa8dc3150c33d86e11092420c53ac6cf13111b8619a839106ca08541b3885f20d6199c33d87350fee1b844ca86c50bd617a421086190a5220d635986ee8dc304a421991150ce2089c30c909720d9150e53a85690cf61b848bb86a10d3a1b142a183e10b2e26222a1c55b151a2a4c2d2919b222a1c1c54a86191092211c40487df106a150c1ba8a7ea2ef199c53a86e10e02165c2c8928707760f7494489910ae215cc2888ffd0922161c42f885d130e43841c881c108292a6e36383c10e011b862c885970dc129de0c58ffc8dc329d41ee857314ee15a4333898715561c048a5869d0cce19ec54d86e11fe742243834aab866a0f741dd83b30316264253bc3411fde165c2c88aab132214447fe852f031e0634022842910be25b401a833b23b929d62c885970cf615a454d870d10921fdc7f9866714ea1c048a586c70dc329dc3704a758b22165c33d856915361c3442487351fe615c42b9866707761bf453a83411fde2aac4c885110a5e0114210843310be25b44ca90e1052219d42f5821505a92aae4c8903d1ff929d637e83bb0b22165c33d856915361c3442487f70e6a3fcc37d866714ea29dc4c3906b066a45dc094885f132242d48488aaaa2ef14bc7ff842122ed29de288899094eb1b8436085230a222acc53b911511531bb41b346e18dc24a0c29746e1932a149c02086fb0bb2445433886190dc249f42fb869720a20cd410584f709f222a453a849509592aae36f86c29537166c2d285a70b422a6c555849720194a0e21989949fe7199c33d85970b224a0c7f9928993160f144b64ff393223fcc943c3c113153fce4c5867b1ffa05cc1dd85710ae63fcc140883b13113fce33a885f10ba261c87082d905aa02d47f952838e021a743519083108a3fac941898aa50b10cc2975283874a05cc7fe8990a39b19cc8e64f2d8df63cb25edd0890d2d28465088bdaa503453c11d880b0f320dea8c4c62d2312185a93fc113022a49f637086c2a4f7068c90c5279805e00a409f91f8a4ef0bac11e527581b207d2939c34b043147be22c8455209247ba938c14524df045408986c2a4db123434891d6a4d710fc3e7873ea4d30a5412492678d1e0c12932d2570e29473e0808122896f473c31944af896e192c25750e781ce439c27e526386760a6c1db52618efa1d22920c461082e04849208422a4bf1dc43e1525d8bf608fa92dc0e7223149661ba85fb0481495e3a68132a4ab00dc07187148a8f181c2a38458a4a7037c01b804b02021c7c3a1924ea4a3193432f84b2a49f069c090524d8206064c090524b8f9e1d5a279c417084513b627684f29d8b013c0258ec4a49303dc28440158266005411e524788f6116a922c6b30a55490e32286530965475e33a91d6a4831f143a5523f810601ec28440bf811a02fa91ec4670e4548ee325865f05a948e61c68414a46f12842548660a46b098401d804b029a3f62919c155020214ec09b52318dae1b0a290c5210d8548b60a48101024248b4897522f89ae034a916c7450e7148ae08b86c2a45304040905227824247c44135225841608ca911c35d02594886135824aa43f15240a2521d8206066c090521b8aee1d7290cc089225e02ac87f8736a42f047c8f88134a1e743cc0555215811203023aec10702fa04d43a8875c8e133f7c8088708a427420c908cfed0745483e24b85b70b1d401e28c91f90a9e050c803520d84e608ca905c49523dd48260a59201020e1ce43a88134a18b011486240179fb2019c3a987cf026e005c21f4bfd807200dc5fe52078b4a16ac5dc5129a252179a902c6a90745480e06d80d91e154806046912ea3ff039c06e8e12a3fb11bc6bf51fb9aea342c2fd8d84a3f314642a948258d96429c8498824a0ef11d483b51f7840a0862878c2c304612ebe5d790f1174547d60169028a3e70a441da51f18e861d3a8f7c68d0cc147b6344870ea3d7098c7ec51e98e621d1a8f3c689157941663449058a3cb1a3436d84530c21478e10b86c90bd1478632083aaa3bf0f0441651dd87aa46aa8edc28d05b147661468308a3af0a34330516d842e0d3a796c33522da3cb28eac5e10849474e36d86c2a3a3024c01a51cf8dae185a564c6891591) (q (ReplayFast.packedGroup 6 0x3d0412d8f5904aa08cc12793c51ee609a43148f86a78b4f147c382631e8200bc12a93cb222a08ca9e5c255005e4f147c3825d1eb2093c013801f005242b468a8d17067248c29e2cd151a2e4f1473686ed023a4f26013801f005e00a49e3d0ad0a551826304824ea78b1b8c82853c387f63dea9e0c60b049d4efe2e785c51f023e1423b84d308a94ef61258f58a777066c9d453b988f61162988d31103e94ede013801f08fa43d29dac537038e3e129d9c1931e0d4e669cc8e26a76303cc81453af88223c1a9d6c76103e94eae1278f58a753022c055535382a24d4a9d3c4111ee54e96231843ea247052c8918134a7470534134813307124e863be8754a67705249ab933aa73f3e0426b8e26a73b192c27a539b88fe02129ccc2ff1ef54e5e0b7903ea72b11e422a53938ec207fa9a9c10126a54e460888144a71f105c29f843ea71b0254815538b809e48f29c4c01f004e02129c3c20b067d007600e8025010949869308124a70b012c86153838906134c2a28454a7031b6436b8458a30f013c20b9186a6ff106483b845526fb1a34309524d82a249329bdc1190a22064204cc35f2071025e04b80990cc1002601c81ff0ec21d8c3a18723001204823d1c7a307154de6260912ea6ef0bac05e52b584d64ad29bac4bf225d4cde01c9336a6e700e40aa846f266d4dc64e889ab078228329b7c4170bf61102056c08901594db60759028a6d700fc079808489a3134426e8660a6d3118420b843f08461dcc3e444e98b6e161a270c4e109d219829b3c103033e4902279c45f0f7613ca9b2c53b02694d8e081834b023d4d8615380aca657096c995535f88f6182c8b351eb8076053c025847323d54d7613083710705139e2738454a6b7095c102821ca6b3143c2b4852ca6af47c409053558f963f64002843ea577039495d42f3813a0bcc069535383564d460fb90570241407e07d901ea69f0bdc126802b01a54d3624291d50c654d2e01e846b1fb14d2604680bc905f20bc6c981971b394d1e29d8c948fff17a43ff8804870b055c1c2482593da280c4ef843d10494d1604d9090a5c74b8c50048259412280450192e3104943ee0ab90faa6874cb46748d2d069a317a9a0c0d9188d4cfe34a8cd695d317ec574533d8692054c08f533b820204ca995c36f070544de995913719f14ce61a691f6a66f3f643a38120a66b010c01f82daa663196435f85d90bbe0b6416a92d126614cce2ec85df24194cc61b38232a65f0dc41b98d00a65b4cb4630834718ad4cb61a4834b19d54cae131825d19c94ca601e803b19dd4c9e99381a9032e314a993cc610326328a992c0df01ce306a991c36125b14c8604980d2a63f4c7c69582591a214c7e133825d19f54be623c92f8a63b4c6c66d8cdf0b86335a98dd31b1af617146be531b8b9e171c6c04c6b8296054464792bd18d5449e09a91270abd4c663f38566a62f40f403592d0a57b057495e5315a20e02f2989c72d03ed4c4692b875ea5b317642ef92d89943328464d834b18a54c3e26b8456a61b178c668530b829604d2984c7c10ea54c1e027804b19154c16014812ca6071ac435e85db0bba15542a984d308ad4c0606484f0a5ff17342e58d7aa5fb17642ef827704654bee3de8720a5f3176c2ee854508b12186430886301094bde1b98c74a5a3010496852f599f231c41a58d3ea5e7019c3e28426a5e317642ed89af135a186c4d552ef908a3fac1d252ed8bb2176c037806d0c651ec61f187b110594bae671819903564b4c65c8c7125d301ac81e52e7835606bc5fd52e599d2178c69952e39406186c50252d383324b4a95dc72325754b760b7808504f24b72970c23b13794b7e82d8304a5bb09d416b52db8312061484852d984ea08ca5d0cb8517414b5e6628cbb0696315296acd771b0214ec64852d3997206ac0d78c7118424b46085809521214b3e2ec85db259b020403f8632a5971214964c0fb0a114b1e2d585a116ad2d565aa85a516b91c96392855ea58b1c843be903aa58719143268308a583416c95a92bf8ce617c290fc163243d4af6084812ca5771d8c0fe52b984de093a95bc10902ba051295ac207045d4ace07a9028a5630cec14d83b0a55f185c8c586109db317dc13b85f09cc73b646e6819b1cc53cee33a82da9d3b3d3479d83751d394ab60b4903ca55737b47a782a71f094aa607984b2a54f014c02881eca54b062c84c851ea54712442c5451f8316147c1dc50998d82426228fc65f05360a7428f52a18d9e420a94fc5db0db64a7628786c2a537465438345438a86266294bd2971321210e2eb8842a5331b042c187e907714a5e2c8899aa52b16444c95291907e1fdc34b45438a86267284cc58f093a42622a1c5431325451622986db0a9d42ae366914494eb1c8c88c498fa156062c32f83b88a8729d433d898f0e0e211438b85431335263e2d29291131d4a4e0c583b2a52316842d38991131a145c94650418bb64102947d0d5109a420a946c18b241d4a2e0708317015243fc3c45289867241441b55287a10618f41d152838c521bba8d6c43d211616bc42487d3098926564c98995133929fe14283a2932b46b4422899b0d8a26548cd8997219e16942d0898f0ad229fa4b6c28512d9470e30c830f0d3146b638b899b0a8626628d1c619222945de360926323460eda511c5431446452c1e385951522) (ReplayFast.packedGroup 6 0x430c78352799cda05ac08c8f07015a3e1c07380390c124e2c3b181191e0e039c0b585cd03f949567ac916920470dd49e1411982d602b47c38e6d007218243718f8102323dfc8118f8523ab07040e58ee11c4e037404684bf27161ce4897502382323dfc8ea8ea9015a3e1c3718f8108e205b40b58e6d0a7e12f4811847f1efa105c21f87cf0eae209a811c4bd0a7e012c3048027003e4dac0428ddb01aa03b492a90231c4e441c9ba4119a3aa3aa402580ad1f0e1b8c7c0847102da05ac73680390c12009c00f80311a2a345c23c936b010a376c06a80ed24aa1c7c713910721fe022493c8ee10232045c93f93791f0949fe23c85450e6d49e6044819b015547560188d151a2e045408991d51efe11e43e251d582223b840568f8702da05ac73680390c12009c00f91d51efa11fc919936b010a376c06a808b23df4e2c39780aaa3ab04449b346e3890647ba0b5ce6d02a63dcc0a893ae815b39b401391d5015a05440aa8f070dc63e0a056c16b015a3d04736860901fe04843a4877d24f23e0c3768f7306960e2a93cc55b279147567368d151a2e47540a4815524fe3aa28eacddb02d639b407f8027003e00c4090935d01aa037c07180d71e0e3e04713848523de02147c1815f23aa3dfc26b93b324f147568ea8ea8a4f3009c00f803109ae11540e59278a6bb376c0b58e6d015a3d049e880ff0c124cdc22f81210e921df43a38731004e007c0188d151a2e02ac04580891dc2389c0888119022e3aa436193731f06151c7bf84631f0203c4042816f1ee60d2c9ae81d51ef54dce07f8609266e117c090803126e647547c08f7f09ae4ece3038456a4831d243be838a8dc7121c9e7416b9cda05ac0d58f0682d739b437192331d5202b40b582dd836a376a169c2d30c9a0b720b5c1491e82182407f8029004e00bc9b580f3205205ac81582a11ee60a341a581230e8e1dbc8fb93bca467009c0888ee10326066c7838ddb02be4daa371c45f08f6121424384811efe3e047c18f7d02aa48cc75481110dc64ecc7705233890e3e0c0aa847b1efe03fc45493c48dc700e430481c32466389a056ce6d015a3aa40888ee1033e1b8a919c0dd230d1b8e73680ad1d524f549e893c71e0e057c919860901fe007c37193371efa035481892411efd4f5668a8d1702aa49fe93f8f82a7a300bc9ea46e39a2a345c37153c7815a3aa4013801f278e4f447c08485027b04f404253d5809e01347bf93c11eb14f460568ea902223b8473693d327a23e0a9e9c0e70326054407f93d2a78f39b40568ea902223b840c98151246603fc06a93c71f024f447c193d38b9e4d429e8c0ad279b3aa468a8d1724fd4f1e06a81111dc2064c0a8860901fe03c47138049266d48ce0568ea9022604540188d151a2e117c9198f7f0dc63df42358f830f8b152439bd23108b102b6736860901fe00a400f80311a2a345c09781490f8a3dfc23d86e31efa02b423584691f063e049c18f8523de3c1c39b903102de4f443aa877b278e389c26b845701a617e430582df1eb245a412153c7829211ac7c1801f01fe00c42348f8127063e1423d91ef1e0e1cdc81893d10ea61cec2a380631a2a345c9e384b924023b84915c11924554f1e23d85088e6f11a47c08063029203c407b8e271bb6069c04493c70ec21cdc3a781f7225e168c98553c7834e018c9ccd0ff015547be0b680f9271102b63e28f7f08f639b40a4804b00721824013802f23de4e6403c80d50e2a1c8c3a6872f0dda4f1c783936b01da376c71380ad05424f3411753998292012c01c8609003e40c49e8875327323f629e8c16d1e0e05bc9e3c0ff025e4c2c0998533206a45a29ccc16d1e0e11ec07380d91f02389c917c4d70a1147be68b8d150f8a3dfc3718f7d1cda00bc7c193990bc24f1c11793d10bda178423d8149009600e430480290062345468b84270ee61f8c38f922f057a47bc2998562a45f376c16c80e301ae0a347c0922f1c4d4f460a4804b0072182406a92f2a78f4e642f08e6d1a2e34543718f7d02920d048e787470f82109a9ccc7c51efe39b40a4804b00721824017823306820ce48e787471fb20d9c00f80d5206200bc1ca82328dc700a4013801f005e17bc856823306720d9c37186c28f8b00a4013801f005e1f149e35309829203fc017841723aa473c1a082330bc2109445487baa3ab03fc3a088a98e9a4d923e2d23323aa39b4017848711523df49a687c5261208ca9a6c12f004e007c01780d5010a05bc0b68f7322d23c1c1b8824b01b24e623e2c5e1082e052402580390c12019c3e28424a46711942308f8311523df28eace6d0292012c01c860924663e0c24388a91efa105c9a6853f1f0a4f4403387c523aa00bc9e98232a7a3009c00f80d5010a05b478380d91c4e075c9b3d3671dc14d3620b84870096182407f8027003e04dc9e8874f0ea617e43b98fd901aa02140b68f0701ce4d347c053d39cda48cc9848f82a7a304dc9e5d24b08854c2619c8029004e007c0178d151a2e42b493e48a9805e17bc1198339115148ce0a480ff005e48cc3a7874326123df42f782330682048a984d2330e9e1d0c0a49309239e17841a08232a78b12042798f7c8c134f147b982691f0e096c7ac8255005e345468b93cb0c124142984c41724664c2421253cf82da4daa9e5d3c527964f3619c8366a79700bc9e28f7304c2)))) (q (q (ReplayFast.packedGroup 6 0x17bc09482328a8f11ec07f8609015a042c77081091d5200147838031021a043c08c84f31bb6039c0a58027005e441c3a68133026a14cc9e0845522d212e4827920101d6389a08cc45f08e2118c7c381191efd13ce0ca803701ce04fe0a593848233345468b846f09e63e0a002c0ad021e043401380311a2a345c0b2813f1f0200149c4936b1bb60464238846f08c63e1c7c18f7f09e7151c361411982163b840768e2701aa04647bf84bf24f504660858ee102123aa401b804b0c1203fc01881191f06053c38a91070e9a480409a84b90a66115208cc10b1dc2043c08680311a2a345c93f8f85098249ea002c0051f0611e47bf84871f0e02b40848ea9005e15ac08c814d274d05ae3729050823300147c184791efe11fc7be8417007a121c7c3845f027e3e0405681091d52182407f91d51f0a14fc221924b0269001622f813f1f0202b40848ea90096042c7708609005e00c40a780051efe11d47be803d023214cc29c8f850f8a1c5488381cb039a389c7bd934905be092c04693771eb1046601e81091d52053c025860901fe04d43a987571fb21fac0b54005815a0424754814f027e3e0407f8119000a22a40848ea90a76053c22f804b0c121f8438a816ba45a3e142e18564823302b409f8f8102d63df42408f8702123aa429d814f08be04643f082dd8b9215920b5c1091d52053c22f80ff1152105c01e81091d5214ec0a7804b0c1203fc38a922d1f0a12f49b2924b274904fe056816502123aa4013801f0dc603e49db8f83010a3df422f848508ee3e1c7bf853b082e046409ec7bb0845046601787c7267502b616e81111dc239b40cf82dd027a057c27980ad1f0e04647c1847302d639b430480ff004e007c99b8121009e012400687471efe389c3e080ed010a11d42118f7c827b13cc16e81111dc202b47c381191f0611cc0b58e6d0c123c1c0c9813d1f02173c004413d9cda0b740888ee11e0e064c27980ad1f0e04647c1847302d600e4304813d1bb6022c919847d027e4e6438f413f804e007c018804f00923dfc71384d701e2115409f8084a4670b7408a81190a5904f673682dd02223b84783819309e602b47c381191f0611cc0b5860901fe009c00f80f7266e013c7bf84770279448606c81dd1c4d13ce92a8f7f01aa0b740568f8702323e0c239816b1cda03fc013801f09e60214919815f1e0e03648908e270a6e07747c244f385ba489c92a8f7f015a3e1c08c8f8308e600bc23e8f7d082e13cc3e39309267715ac221530982323e0c16e92551efe14dc7c2927983ba389c06c81c71e0d489e7c080e701ba489c783525585ba050c16e81111dc204647c18e6d0062495478393d301b23e04713847709ae115292ac2dd01aa057c9c484771f020374913c1c31c4d0b760568f8702323e0c239816b1cda182407f80311d52012c16e9337244e14cc29c853b1f0a3dfc3e2c7c508ee49e47c05121824244842b150f39ef60dc47b947e3a2d20dd41fc456b8bf217ec9d542dd9d5204647c1856b1efe14ec3f182dd1ef91f8e08c8f830a7602b47c3847302d639b420b93091e82178c21287730fc6158a16ece6d21e63e0425382dca1e702b47c381191f0605ac73684730c1243ca2b5cea9015a3e1c08c8f8308e605ac73686090ad611dc23a8f811efa43cc29c8f8524aa49e6073922d1e0d495608c8f831cda012c0568f8708e605ac01c8609005e3f6438f87470ee6473c21383410bc2178c1198f40a1e7012c01c90f31e0e49e47c285c30abe49543f050f381ce43ca93cc04b007248b438a92558e9a209a916c0dd0396389a879c5cf0e4915ae2b585331d5202b47c381191f0611cc0b580ff026a1d5c3f585628ad73aa42b58031009602b47c381191f0611cc0b58e6d007218243a987571fb21fac3e28f850a72158a3e2c45509a6139c7c080dd1c4d15ae018845509723aa402580ad1f0e04647c1847302d639b401c860901fe00bc09a81330a723e1426984e71f02389c06e8715220e030c16f824b24a904660b580ad1f0e39b401c860901fe00bc01881191e0e49e47bf84790ad63e0407384710f8a48cc754804b0e2a441c3a68135026614cc22a845909721a34879824b05be030c0688e26a1e745a437286128f8b02b47c3856b1f0211c408c8f0701ce49e47bf847902d639b401c860900621f1422a84b921e63aa408881631dc24e240648e27009246f68de9200a1e7039c30480ff00964cda3e2c0e70a9215147548f850b8e012c53a456ba4f23dfc23c856b01e248ba2b5ce6d02323c1c93c8f7f08f205ac0568f87004e007c71387c5010a058c7838e2701b2012401893831cda07940b781631d5206ac23c860901fe00c468a8d17022e15ac99b933b08b211b48b48f7d0c1e14823e2cd171a2a1f1475480f71bb6022406c8031035611e407f922d0972115429990f326151f1623c8031022a044c3e2527982323c1c0b580ad1f0e39b430480ff009e119c93c8f81090606ac9a68ea902c64e2406a9336a69b39b408c8f0724f23e040d5848302d602b47c3860901fe009c00f802f1a2a345c9ae80d501be4d3406c80851bb604cc713816f0eaa1d3c7b9877b0e86047c1a0834b1e8212a411782bd09a24c8416f923706024dca9aec1191e0e39b40d5935ca6e73d642fd8242a6cf1b7c937535d809e18240568f8708ce05ac73680390232) (ReplayFast.packedGroup 6 0x3d6209dc0890275090e7b980ad0a723e1429d8f7f00620014041853308aa134c7c0846f0c12012c3e282411dc2042c73680391fb21d4c07f813306e207647bd4241815a14e47c2853b1efe00c400280830a6611542698f8108de139c71384b90f8a012c097860901fe480439c87510e4604cc01d8f4104ea09ac8b4410f8ce23fc2056c10f1ee605340568f070c1203fc09a87550efa09040e68f7b06e20e22120c0ff021e3dcc0a68005015a3c1c09a87530e761d543be877b0482389c09780830c1200c47c2845f1cda0fe477081bf1ef60dc41c1834b1e8209ac7ac927705d6004406282430972130c2fc84571efd0fe609780ad1e0e09040b983f888bf042c1fcc3ff03d909060878f73029a02b4783860901fe072409a8f7b0eaa0dc43be83888277035c055410f815a3c1c1fc800504de3d6413a8f41040a09f47c3810f01061824018837502761d543bd824124b249dc2fc8f7f261e389a09dc0ff0275043e0568f07000a03fc7c0810f00ca05240a6814f1cda3dcc7c1826f1eb2117c1fc83750275117e002827d1f0e09d47a0874f0ee6149c7be85e3084d0b7633885f2821f012c30480ff006211a4736810d021e046425081350ea61d5c22f87eb1efa149c16e8f82897b0af433044a188d239b40858ee1015a3c1c002807b01fe00a407180dd1bb6389c91690291f0a19d409a87570f6e12847ac9047051a12f406944a181fe037471380e31bb611a473680ad1e0e04d43ab87b70eaa1dec0e48f7b245a3e140858ee106ea128425ec4b90b611286002807b005240a4041860900624c8416f828d048640ac2fc827708ae13ca234c0ad1e0e001403d80830c1203fc01884690eba038c06e8ddb1c4e4c840de81cb03920b7c09a8ee11f0a3dec3aa874f0ea61dec3a187cb09423d641ba8243047a17e400c84571efe12f49d2475d8072012c002860901fe1d743f1826f04d609c47b98f411f0e0d2c2388fd90e8e048a3aec74f0ea61d0c01c86090eba3f623f1cf59015a3c1c09780ff0fc604da3aec00501fe11c445444698072012c002860901fe11a43ae88271fb21d3c238874311533e1c13b827d1e823dcc1a581228ebb02b478380dd1c4e1d740de8ee08ebb037471384b9015a3c1c07f81350eae1edc0e58f850b6316fc2bb85b08a8f0d2c8fb82a120511286002826f04d63dcc7a0819f26c511a63a98826815b02b4770810b1cda052c07f81ab26ae4c2a056c14b01fe4c2c3a987cb015a389c0cc84691f02128403185470972136c26b8f851efe10fc009921a8e6f081411e4547a47e0012279cf7f0bf63e1a250c4691f02012c0a580ff26161d4c0cc80ad1c4e1d3c87f80050c1212847be803d1fb211847bf84d7247d128625393a91bb511a607f819901ce1734891445f807a11a47ec40ad8332036490484b901fe4c2c3a9873b0e9e1dcc87f8005010600c4891875d1f0a02b47bf84550a8a172c7c140ad811a15947c080ab1bb6129c7be841708c2108a002c609015a042c084810d021e3b8475480051e0e052c2798f8108be389c06c808d0a8e3e0c3f080f71bb606542508f7f01ee376c01b8d151a2e49f48f78f868943001478380ad02163b842798f810a8e3e0c3f080f71bb60654250845f1c4e0424754810f021a03fc0188d151a2e4e0c7c2875d0a661cda3aec08d01b2052c904875d0b3e448a2a3c4a1000a3c1c22f8e27015a0424754810b1dc2151c7bf80d9029603fc01881990b9607dc891875f0a66441c22a84b92401151e0028f0708be389c06c84f31f0202b40848ea90296012c30480ff26ca11943a98fd9269600dc7be8ddb01ee151a250c0051e0e117c71380d909e63e0405681091d52052c025860901fe11dc241847d1efe3e0c7be936526961d4a22fc4f31f0202b468a8d1701e2151c7be87e11f06117c6ed88a90e9e1dcc2508f7f082e11ac21144a181e200a4018847709ae115c99084a10d1e475c81448a9815a13cc7c080f10fc23e0c0848ea9000a3c1c0a580ff006204d49b285330a723dfc7c2847709cd117e05684f31f021f847c185471efa042475480051e0e052c0858ee10096182407f803101be065422f81f726961d4c09a93650a664efc7bf47e1804e007c0b484830109117e2a38f7d007a02b40848ea9000a3c1c0a5804b0c121d8c3b287232696117c7c181692711151e2798f81015a042475480051e0e052c0858ee10a8e3e0c0cc85cb094e376c06f808b0ad74c4c0554547804e007c0b4939a89e713cc0028f07015a042c77081990b9a21d2279c031015a04340878119000a3c1c07381091d52052c0858ee10096182407f87151fb2441c3a68765026a14cc2a38f7f09e6389c90084b908aa11e47c185cf03f913ce05681091d520014783814b009600c4086810f0232039c30487150a8e3dfc0858ee109e6376c013801f01d615ac7c181690dc711e4042456b8c1202b40858ee102123aa40028f070062043408781190296012c0738fd90eca173c0cc81f68a8f02b40848ea901fe0014783814b02163b843a681350266441c2a380e7005e10d49b2853f1f063e142b28e2703c23dec1b883751ee63d64833824f0dca18422b2c08d26e9151e01880ad021a043c08c80051e0e039c0848ea90296012c30480ff1a2a345c2b287150e9a151c7bf936524fa3e0a2b2c0ad005e00f401d8f7d1e82)) (q (ReplayFast.packedGroup 6 0x48263679208a247041c891527d8b824d4a5aad2c716a949ee06b927aa4a7052c929527582ae49d28d6c687235949e636992809fcb00e47f251d78666475a93bc67b25413e0e2398f829eb3054c7ac47b780a61eda939c15326c5159606e8564a4df03849b0526b88da4dba92fc47526fd49760a79364a4b3095c99c4c6b82b231aa92ac0ef269d493e0a8924ea433035c90c524184ba4972919c26124e5408e23d90228bdf09dc2f74469892611a2916c271278113a624b84e8a3ef095c8fb48438d06210a90ac0d7242943c613990f0a407037490151ff81d247fa89ac6cb2269209e0a4882685eb09b417a48118dee2042407c041101d48a606d8319262a1e1a4c5c5431315489e049936c85e703bc179522181d64c828c7c475231d41961039064a0bb11d482e504b8086412a90dc69101a20c32904c3e1251e41c28ebc28507c20e8a3f1c3390fc547568ca92a0a24340441d146358c6a18e490950e3892202b22b0c27921c515762ae80650ac104de23685e320520a84213925f2241005e29286c28007005c9aa80030ea604da8dec0830102092c0178144a353012c0a78722a2d317c4118512184ba178c102821aa1eb03bc06982f322e143be2dc8550a1bf0a641809170a047182c22b501f8d2213ba2f7c5ef04653fde0818155033e04827f8c15b0e453e0e0ad85668f7300f43dc8723001b00342114f8181ea13323ebc7d709f93df632a865f09e93d661a581249e83191432a82d48f1b1e343b24d1784f6407a454c0a301421982406c0fb04f60caa3f1c33700691f1610392208f6f057c87a477186660dec87783a28ebb1bec8d447578bba176c35e86b10a9e0c2e23b845686070c2c32a83028e7721343864609908a3fac8dc46078d8e4a6a2f0c33507a63fe22d8c6f9095202548668096870f0e1c2564547878a273a28fd09108321b0c19d803489e743047fb85d089cf03cc266c0952051128636092990a3d11ae3338a9a88d302cc22fc29301491116143883a87f345745f243878cea40a425742418d6605ae20886ee823316340e08586815b16d486f4019829248a2002cd151a2e02b4754800526ce3e0a002c00508ca04647bf4005803205ac0568ea9021239b430480ff000a3dfc02785371f0a0fe499b9121276a3c1a002c16b015a3aa40848e6d0c1203fc12080051c4e01241fc9336800b00c40028083003214cc22a816b015a3aa40848e6d01fe135c2738f811f0a170c1c381210e961fac2b34387815a3aa40848e6d02223b840c981c31e0d09060568ea9244e00c40028083003214cc22a82411bb602b475484590bf21a340b581091cda044c30480ff005e345468b84cd09ae389c1c38f87088a09d41fc84a9024219843a382bd06ce203411a85e10c4911160568ea9070e0364783800502d60424736860901fe3d04222826f09423dca222c005082209fa1c3c031015a3aa40028083003214cc22c8d151a2e181c937424181c6035c9cf401980323dfc0568ea9000a020c0188d151a2e4e049374119815a3aa40898005010600c468a8d1702323e1c239846d1f063df49c08520823300c40568ea9022a044c08c8f8100c605ac0848e6d02223b8400280ff04ee09f47a08f73069609047c181230e8e1cc49dd846b1bb6129c7be4241815a4f3200cc0ad1d52044c08a8d151a2e006423284671f0649f47c34019815a3aa40848e6d02223b840cf80ad1d520424736800500323d641378f7304d63d04027816b00720444770860926c61d043a387c71fb211147c2845f087e105c7be8241070d117e2618386888b02b475481091cda00e4304804f02d6001400c8f5904d63d041378f7302223b849b1874724f23f6200cc019070f389c0568ea903ba050c0e180ad1d52044477081091cda3c1c0c98f85022a1624062c57713d500660568ea902223b84046844501b23c1c0e381c51f0a3dec26182eb070e031400c926a888b02b475481111dc20234027816b021239b401c86090e461ce4900937709863dec0ef8f8487f302b475481091cda04440cf8ee0870f013c0b580ad1d520424736803902223b84002807b0c1200a41c38445087e17ec20b8f871efa09dc13e8f411ee609047ec87210e8e1dc49b185470336376a120c0dd01ae09021c3c0ad1d520444770808d009e05ac0848e6d0072182407f87c90f8e1c4c38a841701ba035c7be82419f02129c6ed416b815a3aa40848e6d1a2a345c0aa81531f063dcc372926e815b345468b80ad029205340a78e6d1ee605ac7c140ad84823e0c36f83f91ee60014097860901fe345468b80ad04e209dc8b48f4120a239b41a5838724ae1e6a056c3f91ee602b42998005010600a4013801f005e00c468a8d1708be090c1358f4109e63e142348ee120a24a2485685891cda15dc0cf834b134d13ce0028031010602b4299845f048609ac7a0803b08aa12e47c382411f06012c30493830f8a139c2348f811c4e3b8423891bc88bf0fe47b980050c1203fc68a8d1708be09ac7a090511cda12861a59241024511a668a8d172455117e7bf8d151a2e18549158f871eb217ec1fc812f22d23b8468a8d1720a239b40cf89c087f309043758f82848711549be8458848302b4299804b000a020c30480ff006214ec29c8f7f1f0a11543e284d31f0211bc1208ee1021639b401c8fd90ea604cc121826f2046) (q (ReplayFast.packedGroup 6 0x1b3c3874faf9f5e3d329d7c37b086a4eba949c3d3252552de33d870ca96b186c42154818c365202957c44f255d52ce21a941aa9631b3ca25529387d64a4aa57c3d3076552b633e867f15514bee97d8626a95713aca54c47908b1529e36c86ee97b719ec5ed90c0a94b108429453d7821e1e049eb4497892e521a5bac5a516cf1b3486049d396ea2d9c2cb89d2a947143c2b48552a94300ac0178190a93f03442dc84972026113480b549d81a213ba178c26d041a0bc412540158ea21ddc00a549b811202f2a4cc2c71f01525e23f804500a203bc2b0549582ca40f2729cdbd036a394aa49c0f5095d46be14b91aea92314442745057a0ae0492a32c101266d504635f9410884b11b421253c38df24f0a93ac19724e950a61ec9428a8af1b34a2b541b8d96506a8f1c66d23c5499602692648a3f015c28f4acb863e5192553caaf159610f455353fba7f603bc0f55155a2aa397c0da8dc892db0a1c4b6548f87b23bb2a46c3bd14dd522e30c9482a913083412954279012509aa43c0d1202d52163fb94838cfa13e434b54818cf21a5aa3fc3df14f944ee199913aa42f040490b547d850e0e8a8f0cfeb0fde4782a3dd1cd17ad41f627c907ca8f313e434d54778cf61a5a8e9c5b523a540de37c85db0d1e40daa3ac59b201d51ce2c98ab48f1b1e340fa51c3863e0fb420a5127829e449a562c31115892aae8e691c31555519e294852b085e519aa38c1a5088951be2338a74a81b0b5416c8223006a503404a858ca3c347842bf546da8ba1112a21c65309691eaea2187aaa28b16e48a2546b837206c46e0546988fe14baa33c12b0109519614682d4a8c703441f6831f28c31a448ec545fa37251760b98ffc8fe3435442687af0fe214342d5870f0c7718ec2bf545b87da0c12a2cc65f060d514e1429452a8af1a1c2d7870ea8ab0fb40f3544b86660f8431a870128965132a29c67b24111c7615a82c50cc10ac638e82b0a8a3069441d544f83ca079c1f69220888b1a2422254338cba0c22215c671212e10ac01a51d38a2e1be436d91d32866153a215c42b0959513631a9194a89720dc31e901120e10abe1418311055d474e2ed91d2a893194c846544786660eaaa22cac1251e2c1a8eac67b23a9510e3c8834ea88328f47f78adea87f1914921943d896a11f4284543b84f2413aa1cc40f06cd50de33d8687171d50d6029805103c550a618f9428a8670cdc84d84512025474e28b91d2a8630f0c8eb41fb850a48220fcc1f900be07eaa17c78521154cee14a933aa85b0c0c138917ca8570f2c8ca5429851a2aaaa13d3ab229d42661388250931f062c2da9099131d402680490aaa84b22a40c8477f8cca0c448f1877f22c51e4e10b91e30f260d4a909c3e30d120a1c909542381a21a4485d94218cbe0c22345c48b0d15407680e83a8a83f03440f5541d8caa0b62990c51d2642161aa0dc6810c0145361e282850cde4532a0cc28707514b1613292c4a37f0cc48df8a9aa82f19944005415818e0c0a92ac26d24a9504e136832aa82317648258364a81f416c183540d8cbe126c24e93350069502e24b85b70b1550261ac86c2a80f010c020836aa80b114c36d868d255d500e0688302a803062c9a653ff8d12420a9fec7ab108e4a1a9fdc1eb03ce026c06953f9905a2afa9fbc48d09613e462e68f90a77b22a49de53f5836636ca9f9d361255d4fc69d284b4a7df011402185f6a7db01a401a53eb8cae1b0a84dc33721354fa63689094a7cf1f8c36153e5a39a283a9f1c6951fa54cee124933aa7c319c425844258bc610929efc4710e454f760c583b494cb299430d8a68a7b71b5c30853d98d6a1bba345c68b10014f5e10a82ac897712ec40053d580aa015c30b53d38cbe0b5a9e8c23d0ef21d4a126c08304994f3e11d8816a79b41dc2755109a21207da2b5c08b01be06542b553b38bae4eca9e4c031006644f29e3c66d0bcd4f1628b86c2a7871a4424b8660a78302540c853bf81ce448a9ded22b03214ede951851d20254ed65468696a7671b4441553af825e15628e2c7830fee0bb434c823923894eae30c91cca6130cdc98453a78e46496a984c28f26114e96325865f05b54e7e021803f05a54e6e24684b2a7330a4419a83d7076d4e16245857ea7070a5c1da44a3894612ac330537f89ee1fdc34d5379951a1a629b2c6450ca612b29b1d36303564d929bbc67f0d314dd631493738dae184a7fac6710be23fd42f9536da6da3c1a9b7cecd034236ea9b6cddb032a3b829b3c62905b94d969b1819f1d99454e8a981ab035e367a9b1ce49033239429b0c05708a200d29aec0f709994d5e30d8bf0a6ab13dc25740a381460254259535180a601440f548399072197c2c54ff5844e3fd29a7c5f71db208ba85dc69121754d3614b83ef0771467e147919ea6971cd43fb85e9054a1a6299dc68f060a470c3095339842a4cc633586c50bd1426e36083392136163a990c49d0069147628e849b0b0d4c5633a84b4a613088c10952c78506458a890c8370c7a4482950c47b08a9483633a8f3b241a0b623ffc6650c361ffc9445195a32a420a947ca9b21a6477a944c61b229d29fe19883bd14fd00260a88008a417176c90540038096000a803c5b9200d0ebe37d83aea0e71b0483951d58cce4752940c15126a1461e2309186a463176c918527f8c8e4cc28c4c6b52311) (ReplayFast.packedGroup 6 0x49d68a78a1b078a26128a7c5db15161afc1b28403042a0d9ca6b864f0cb2191c2ef85dd0452258416c927f076e2fa41838093025200d25f4cad315320f1c4ce49618bb2176c187831f158e2b4c56895630cd6547c4b04b498bb6100c32786590bb2177c0368051117608c418f830694d34bdc65e4961a6f24cc2405c5db17e20eac566880b07da3502405c5db0d7e4664aa389d2900b085c67443af8afa42721d5c3ab0bb6177c16f82530bb20ebc11d8d0107fa0fd41f58b7316f6548c36282150ffe2de2342d2d100d213321d7c3ab0bb6193c32b86590d7e191c4b0895f13a62fc41d786848fdb320c1b98cfe8d0b176c2ec8be90cb21afc2ef919d23ba2c4453482350fd90ebe1fa83b7075e28542ca8bca875753445a482870666176c2ef82df04a62a2c342823b24f2453c6888cfd1a02201440583fd07fe0fd47f5871b19f632f467f83ab05de03940839275011a1d7c883874d225e4c2c25c843d299e341aa68c3330bb617645f48bf12ad25344a3e55698bb6551e1e38a14aa47339454586590d7e17643238cff05aa0d94a914b4985be176cab28b4904762f7c2cb951a9693176c2ef8253151633f4680826907fa0ffc1fa8cfb197a33fc072815707820f1c5a2c38b0f3e07d2545d54d07f62d14545956907be2d246804a8b95161afc202865907f60ec42ec85db17df2dcc4e98b4d8c362de25a4cb450d7e101432c83fb0762193c207954d060a176cab4956b1a8255a45a2823b0bb6193c20786592a9a0fec18286bf080a0ec4aa28a8b17de0e44aa383c12a392d1654585d90bb62d145a4861b169955ae1ef9544aad32a2c327840f0cb255341fd83052ac555164e9823b15312a2e35f84050cb20fec1d8864f081e553418284110dd2176c6888d531a56338c6b288eb05c62a6454588b7073a0dd465c8c950222424404a95451339559ea9d8984aacb551c5f955638bb2176c5668ad10c362b1aab0d2bd1929557e66f8c6d183e494c648555d9a56330464f8c0d032a546aaadcbd92ab3186c5f15551aaa235caaa7d54f19a5555e25c905caaab09e432b86bd0c8e12cc29580f5209d47f68fe847308e235ea8fed1fd1b09554e23384651b0955466bf85fb1a11553e65e85fb19c555362ed85df2571552e6b485e319e15526aa1934c91d723ac4b0823b1175546ea8d8a18aa8f17642ed9356aa8b06b4610530da61a338aaa1c183030e4242a3fd47f15c955065a78adb07822c7aa9fc5d90bb612148bf553daa7629bc4c283c7148554eea9d8b7b079e2762a9dc3c50786286aa9cc01d205145268a481a7032a314aa87c5d90bbe543aa91d11d2a462c5a88ed11d07960f145725537980a33041538cbaa7db177c2ee807127d954d61728cbcaa67326c64f82a7180154c665d8cc5068e33228a4d14918a954be6898ce9054e303a673c26104ca339a631cced1a5e0d2c631552d99fa17ec69a552b8b9a35caa94c5db0bba152422c552799ca178c68255258cae191c256530da61a32ea9abd35717d5548e5f5821714dd54762ec85db2a39548601d826114e9547e33f867915995476586861b1621546e2ec85db142a186c50754a590421fd435e86c5294a179aa8cc0eb01090d3e19883c1069d545e138909eaa2b17642ed951380fa01ec31954cf8bb61774a674a658bb2176c5324bc78b3a2f1aa88c10922d50b062ec85df0582543e1398230a67f338c99f8cc0a49f003c927550d99e235e42f18d68a68b04449a2550b890614223bfc2830efd3cb6a038f2ca1cb120c872541ba19e424ca0d55098ce618a42f9539d8c8a4e72a83c66b219e186ca428848aa0b11e424184eaaa0742eca7894869dcf0f34a734ecf88f2487c2a4803108a93a3e7478ecf038a3b9a949c33525252e765ce85a50b562eea5cecba70b422e72a80c05300ae1562a7fc31f05ad4ebe365823b21520f94424884710121e5c9d7941aa9fb170c79254fb8b72079a371c0570dc552be19a94ae856721147f588470f2221243c087350cda0a1419883bd0d92085c8f19071055a0d3c15983530bd611b413387a6a9f3177c1298d0e85db1a1417654f78d122102a7ac3cb253553ce1e387a89d3b085c74e51e1834e379a3f8c5ab0a1a1fc48f083ab108a18f438754f188ee11629f5c6a30e0141d63689074a7cf1be432b849d27cd163e37c93eb0b1d53be365870ea9db126406684f4a82f1754a0b509d8baa19ac84e914aa17f42fc1d4521186ba14ba420c84129da1a8c90854eda1061a7442054eb878a475aa74c3e124ed539e33387008f5f212c3d7833325431b3c94351df8d460ea289cc6170c26106c95042ed87be44ec11d913905d91eae19891df07821b1c3d554e584ee08c2a71c1290235538619d829b0771537e216852e8fdb085c676463b9fbe1fb428685ab0c7642aa83ac68320e9537633d929aa9b7126c20f544d812a00d29e2c6f92789132ea0d88070995448631a944d22421c02a6cc1e7013607aaa6bc04300820da2980c50726012e2e5c28b8aa9ab171c7e554d384be0c5c3c5876d0e46002c10c53f18cea4fc240dc3c510365346869914aa99f11ec22b54cd8cbe12b2a65c3bb229553267ef90a8a98f062c7fd42b38566038415654c582ae07fc3cf8382a9870f0c51b54c18cea12b2a5fc7850e1952f61f1870ca97712242c652058e1a1c2c31e9204a973))))) (q (q (q (ReplayFast.packedGroup 6 0x94c17485d905c208d43f6837f07ba2a2c32c86bf19fa33941b88c7b00a618741dc92bd2a8631641a588d28c3b51fc3d2821714850b8617487ed06fe0f7454586bf0bb6177c8ee861d04a651fc45b8a992a8a33f41b88c7b05c2258467283471177102467f48b786fe1fb430e85db0bbe094c54583df116e22ec5328d1514fa09ec19492cf218a345ca924a7d86fe0ba43f6861d15160f7c53285db0bbe094c68a92fd0cb2191c16a8a8b06fe1fb42ed85df0c3a094c1ef8a651a2a0ba41ee86bf23ba51fc56983c10bb21e943358acd0da6193c32b840b22962b0441f88090fee1b9c568951f212a520c34b85fd06ea0dbc55484f7086a31fc27781dd2639299630e95628f4b2dcc1ef8ac68c3b0dfc1ee82e90c9e19642ec86470bb6177c2ee83af0c3a0c7ca3191d9060a0b5c065824f11a200fc01a808308ae1e945328beb141e165c5ec47a585d21fb41bf8a8b0bb62c4457687a51a7e35e41b8843d192a050c57a47a585d21e92532c5db0c9e0dfc1ee8659060a234417483af0fda2a2c996951b2aca165caac8bde91730dfc1ee82e9075e1fb454585d90bb62b944e98b73169a4cb245acb0d14f91e96a8e8b148c3b193c32c805100aa0c321d7c64f0cb2176c201933306090ba62ed85df14ca094c54587ed06fe0f7432c85d9233a1e945f4837106de31ec4b08cfb05c22b3445a8ac711722b4c1748a650bb6177c129865906fe0f748ce87ed17d20dbc1b88c7b0f4a014c4b082e1229e33fa174c2650d7e0d8c2058c5920c632f40a9861d0c36455a170ccfb17ea1fb41bf83dd15161ac435e86bf0bb20f7c17082e905ce2dec5b98c31039e07740e18c9d0b1e343c20a8b6307760eba4b0c2150fda0dfc2ec85db2a1e25841ef8b7b13a62dcc5bc86c50ffd2fa653285db0cb20dfc1ee919d0fda177c1298a8b19fa55ac5f495631a292fa62ed8a650bbe094c5458cfd0cb20dfc1ee919d0fda55ac3d285d929ca0f645f48d2c8f4b19641bf83dd233a176c2ef8a6504a62a2c35f94d70fda17641b2836907b22fbc30c8c630f4a33f4ab5825706ea23ac5638a2715a631fc335810902ba051484880870ad22b0469c8409081652948a08cc52a3e173c34b51419a2654bc9149227186d1e96545837f0fda2fbc30c8c630d7e0d941b485db0bbe2994129834106e20dbc1308c7b021205740a285330ad2342c205815b197a0e2c3d287eb0b9615725f7ca8b0d7e0da432c837f07ba46742ed85df14ca094c3f686b122820dc41b78c7b021205745f78144a2832a2c1bf87ed0bb6177c1298d150d6233f4ab58375159a31fca96810902ba05142a486ee94cb0dfc1ee8a8b0c9e196435f85db0bbe0b7c8a09165060a0c24127840311a209541b2836907b2451c913840b0fda0dfc545955d2516546c5329537033254ca532ca6514d94a2e6318cb91842338c04582a7032a4a2a8a0c37f07ba2a2c18f840922814cb669f92f506e2558297bc37518fd201652185d916e62a2c2ef8235100a2b928a0c64f0cb21afca0883652a1e0c1268acd3f06de3442631cce919f20dbc4688ce497df15a4377437f86fe1fb659f8b4f0b2e271a1bfc7ed08120dfa4acc5db0bbe09b412743ab875601544ac4a6994d233124acc64f0cb20fbc4ac83aa96932d2467d43ab8d7e55221bfc37f1a2a1fb41d58a8b0c9e19642ed85df0bba0fb493c8d2f061234648a0824f080603440418ced08ae102c01d8d57199a119c0ab80e529a60a8491385db07da49e468c8c1508060a9c676437f8fda0fd4631817306fe345432c86bf0bb2176c8a083b917dd318e32c864f1a2a459454585db07da0c141848ca70806318c8a3c0410bbe177404d810b00690dfe68a87ed06fe0fd48a0c64f0cb20c144688d6486ff0e6c3f6834107b60a8468a83ab1516193c32c85db0bbe17741fa840b1a5e0c1468c8ccd06fe0e04127840301ca020c03f8c6319da0c5c95e812d00761e2c64280ff0ea24e2c09a8d570a66116268ac3ab15a62b042cb899c96930dcc63e4b0d958e085c51348d18bb6177c405c271049d1fb61d5880b169235045458d2d0fda196435f88d1076e2c348a39542961b2a2c58686bf233229f2586c6bf0cb20edc69687ed29ae550a468ca8b1a5a1fb4358864f0d7a196435f85db11a2320c68a94d706ca0d9c201810903a207140ed81df2122328c2c78cc918762c34043815701b20c1c05e8a99156e441c0bb90258ebe07d268ad2f707da29f2586c6bf0bb2177ca6b836506ce43c4a8848d1a5ee2a2c69686bf0bb2176c2ef804b06e6053467f824f04a60bfc812840304aa09c461d8d1506ca354c06d88d1161a547430e9140a5ef176c2ef92f719fe0fb412952f7951634b41c083410bb2177c1b98c83291a4bdc03f815d04664cb2a46c341151634b42ec85db0bbe1774084932d25fa08cc6a980830bf6351c0a18458a5ef07440e281db1946332461d80d92692441c3af81f5025a4c9a3f6c05300aa1fb25a4cb4907561afc97b919928b74de458b8ae5078e26ca9bcd379079a0efc5bd537994360f044ec52f795a629f41e6899ca4eb1afc88e9199144e150c1e48a7ca23b44745bd948d162d2d261d58a8b0d7e0d945a4914fa29e49d497b8a27079e2b4a97bca8b0d7e0d94a8785db080649e293ac6bf24ea27648cc899ca4ff31ec64a85fb191549e6327865928b5) (ReplayFast.packedGroup 6 0x6fa27fc1c109fd1d5e2ec85db21d513fe00180490cae191c62a8cd701ba1d5c97c81d3208a334c63a84b3014606dc25f81490202332405b8cc112061f6427f86e7267d240e01c85d90bbe1d14391812304aa097c1a0823319751d5e00184078d7a14aa0dfcc5502bb06d46024003817e011432385270216057400181bf0382101c0519090880f335c66d80b90c9e195c0298057117631d4277912519a506fe00186570d7a337c2c38165207a042c32b86470966028c3428191037e469a001c5270092176c23e84a7000641743ab8d81183e337c6bb80370112035c0dc816508ca353c81e809906c634ec67b815b04c21c8c397926f080e349a3abc1c119b6301466980d7037233243ab87e780f214223abc1c1013233140ad8465207a074c1b18c75197614ec91a87e70ac5000e2538527017212e43ab84d303821ac466d8c0519a600dc04480d70372332404c8003259e1bba001c099198a056c23280490bb6177c81e81d306c631d465d853b04c21c8c001873906e6030465e82df04a51d5e29386b10c9e195c35e85db19be13d40dd855320ed05762cd80bf0d62193c32b86bd0b0e057496880572a02129c27588eb1202240c2d582e082bb02fc48b847d0a4e176c0ae905d0eae130c66980f90a11057623e859b0a4e012405c80450d62193c32b86bd0cb2191c2ed84f50a0e015c83b85330aa6057495e808504aa06ec66d8c050b7a00dc06b81b9199202641b18cc502b61c942398ce31a2e234466082d72a6e0c1c65e82e514411d5e2cd86570d7a161c3ab8a8b15a32e841704a8b8b36195c35e858712c3165c2c98b88922f195c32384b291d713042618d7291771ac435e805300ae155243ac05123a102fe43a80bf117623ac63286570d7a176c2c68ac71886012448b8cd101b225842e58d6d25f2074c37386eb1ad232246b88d330296119c1348a8b25a2015444085fb1a092a2e60b8037218525864758c65017e1af432b858d10ea01042ef85dd10f2404a48bc0bf10ef1af432b811890eb02fc32b86bd0b1a21d408c8cd090eb23ac63281b1035e351460b868510cb0f6498b47eda3d64c62390c6bd0a5110e60849090817f1c8417088bb017e1b9c37487ed1ada34cc668815b08720ffc20981c71ad6355468e8c8908de0dc413280e90096219483040bf817e17642ed8d7125c616445068a130c36285a438c39d06ea26d23f6c8bb0b36176c37386e91ada34cc0ad84391ad611bc07385cf10ee21d453a8a03226a424c86747218e4235c405f85d90bb6164c2ca8bdd17ae186c5f04779829a0dcc3f683890ef21e82390c6e70dd235b469995250873056c967951525da22ec4758c65008217642ed84852066345c4b085090c6635a468e84db04e209dc02784651886341499480db0e4241843be83730716322421bc341257902fe05f892d13ea22ec4758c650c9e195c32c8647096a4b446548199034a33446a283f3080e072c6aa8d1d0612310c1738ab0817f195c3238ad111d6319445d864f0cb2305c05f859712724b446548199034a33446a283f3080e072c6aa8d1d0612310c1738ab4817f305c45d86bd0a524be46b488eb18ca193c32c86bf10e64b4465480bf19a207340e58d550772310c4e6839d1a8a101c68e830905ce264205fc6bd0a52191c32b84ad090621cc4758c65008205a460b80f7010a09542ed89f910e2177c2ee80bf016600d407f81091912052c4758c650082438468e80e5027e07d421c8a8a817f095460b88eb18ca21cc9688ca90bb627e4438804f244e245c62180d9071a34cc0ab81f521861d7c21b80be922f25e42ec89f70bbe269c11a821719dd22ee32b8647096a35bc48b8ca90aee195c35e858711d6319402086b10c8e176c2ef85dd15da01440498035095a042464488bb1622156423b930e96232e644f58597173d2bb63278657162213c427a847715da1af458ad5290a512c466218d6f0d7a2bb42948b110982130c6b58d69090654a2588cd6f122e32a42bb86570d7a161c5c389dd0b2e2e22576c91703da0ffc0f249178cae1af42c38d6f11d63194358864f158e2bb460b92d100a6015ca808c8909ea22ec5c28916961b195c32384b495db195c3238ad1814e12d2563c051228d2a662ed85dd29e12a2e881930a94fb177c2ee803f2899299613682f7213d25862ec85db04aa09a46b884850c65257e133938a91d70474469c6bd0a5d22ee29985db0bba14e429f8d6d295235a245cc04d04ba1c7a45bc6bf05820d9c99948b5859a489a402c093016d1fb612d837304791e36072878d062d1e9606c80e5186918762ec85db00ee18ca1bfc5a72a0d0ba663e810918b50b862ed85df0c3a22d41bf82e10f4a093c4688075075622e2170c61d05be0b8417483bb24e90dfe45a861d05c20ba43f6837f07ba2a2c32786590d7e08e41ba836f061a201463f81cf077122d630e82e105d21fb41bf83dd1516193c32c839b223a22d411c836f060a102469648b585d20b841cd8a8b06fe1fb488e87a512b2193c30e865907ba0c241ed83dd082a34b40e1837119051e9630e837f07ba193c32c88bb060918762ef82e90bb20b8411a87ed06fe176c12987a519ca18741cd83df161a51fa3d2c5df05d2176417082350fda0dfc545836f19d222d42ed88eb0fda0dfc1ee86590d7e55ac11d83b912be550a30ec5db0bbe)) (q (ReplayFast.packedGroup 6 0xd340db8375133d2df632786570bb607740a193cc8247338c5528cbb04c600ec66b847116fa1c7c3a180510bba177c0228093006a03fc62a840702461bac96b4b7d8d7a013c0258cd318ea2a9e23a95290a552a9667180510cae191c5528aa7198a09a45be8c55116e00e40a984b301d62e2466d847f19ae3304074933f19c611c402285db0ad215cc83b808519a609ac027954f25f52e26358855b0ddd2df65538b4d8d62149c3774aa799c62a9413a9323080e014402286570c8e11fc0b7951909652a9602880450d7a11f40788aa504ea4b64042816f28cd2a962ed875119a6119c2538c05006e17642ef8cc5154a0a84a878235209633041a08cbd01c20aa4664836318aa05740a981250e8622e2552ccc504d2176c3a88cd308ce013c2538c05015e149c62a88b702ba054c660856381c241ba057c4a7180a1af42ed8cdb0a5611cc0ad8ac7192e068c04580af0e5e1f947c185630b7a14cc66f907719a614ec0ee8c749547149c62a8c05008a2a8c3a387310ede02c405780e100223304919949719892a8e62a80510cb2191c2ed80191eb231d4662952902c64b7481f954f12fd2a8613e904e93c30d8c97e49078bb2177c15094e52a6d23ae32b864701f24aa2261c5df0bba014404984c28ea3135c82e44c3806a0fce35e86bf038606f408d4003817e000c1f984c30bb602fc25c905d0d62195c35e875111d6241c4f08527038e046455349e18d7a14ac2ed84b920ba23ac48386570d7a07042c685690b75276e6bf84bf1af11f5e1f082e08ea302fc23e80f90e7b12e428444c38bb612e482e804519a612fc2618cd719be129c602813b0e5e1d143f2873d0a4e336c232875118ea14ec0a785628ea302e4029810903a645aa39ec6bd18aa14ac00c8c7503a6325c90e81530dd633121f9c003017e0fcc39e8cd31712176c82e80570172193c32b86bd19ae13c497c8cdb08de245c29592d10b92130464b473d817e1cf42538751243230623a8c47d0bb6417483b84a701722df40dd856926051cf605c80bf0e7a195c32780b909de02fc3a887d7017e1204436c5d90bb618ca3ebc0b90c9e196413d82711a3e341c18382e513191d4605c864f0cae17642ed873d09de35e44f189e10c36279239ec64f0cae176c5a643f3800602fc1f98ba10fae1cf432b84350c9e02e427786590bb60ffc6ac875112b25544684830d05d62a8a3a8cd591afe02e432786590bb2176c690830905ce2a84551861b15491cf690c84a7009202e461084670826303406d82670e7a06ec2538bff0ea22fec3dbc14928c91d462538bff08fa10d432786570a4e3074981853b13b6070427a473d81b611f4253804518021cf45ff92010e721d143a88bee8e7b3004046826701b6119c07c80490172014c3db815f22d603fc0848bfb266e054c607903f04ea302c60482e5040a0304920877b0e791f5e21a848110da035c06d87d7094e1d5c606486d890210d4436872f0e7204ec3eb84a70eae303406182df05ca545c60547d7890202e432786570fad21b62408435009202e4327865724322fa43ebc4ef18362a2c436936b04f609c43eb8d2105ca34225f7c019020e2fec92e8bee97d3129c3a285d90902176c319917f04aa09dc6078c0900763d645f48bfb17df149c60e47d78902193c32b865909de306c4368a8b131a1f5c9b54be988ca3fc25d0ccd71713129c90c8c0487e710d42318003017e0fcc5c48657086a193c05c84f709de1af45d0858d13ba277c2c889e69743195c21a864f017213bc4f386570d7a07042c389dd0b22277a5c4c6570c9e02e427b84ef01ba01242ec85db192e2e2427f8c7513c2278c43692d114fa315407f8149080e11fc99b82550c3e18cc6714b8989ee245a1f9c657086a193c05c84f709de1af40b9858d07e62e242c889dc9713195c21a864f017213dc27789e68faf09c418343f388c603743eb4003817e000c1f98c971712129c66b80dd033e31542938cdb0b9211bc2608cd3097e1f5a260c0dd0bb6417425c84c09713325c0d18c0487e7000c1f9840b171230040dc8ca2971306940d18c109517011435e807f00d601e40b68a8a970f164c5884b7d8cb2195c05280450d621af435f86b70bb6177c02b907722d6050c803852722dd0fce05c80bf0c9e195c2ed84a707e62d3682e90770b7213c21f9c003017e195c253864f017213bc1f986bd0b1a2bb64b08b870b2a2e42553c5550b752a2ea3386bd085e14ac0b2938902591f5e3eb856489831f5c06e920087e7129c1f98cad034a102c6a443f38bb612e482e84bf195606942058d46837f0dc49d14003817202fc32786570bb6000c0df84c1169a129c278905d15162d3427f86bd0bb602fc32786570172129c278905d0b0e2bb435884ff0d7a15646368d77036e353ca4c83f31a4e02e432786590bb6358418482e7154e165454e4aed817e1af432b858715d92dce1f182e0969b2d345fd81b9081631825a6c1b5036e102c6084aed85c21ac435e85db20ba15645c28ad196fa2e82545c8eb120f35f425f8d7692074b5448185370a72322a481cd750a7e323a260c1bf000602e405f864f0cae337c62a815d09e2335c26085db20ba31540ae8cd719be195c35e8587036a16fc4818c0489ff014c27f49038d621af456889070ab213fe0888a7c82bb129c0ae41bf800602fc27f84a70382) (q (ReplayFast.packedGroup 6 0x2b1c27f92d100ae22ec277872300ce313c07689db1201019e02b84ff154647f497f80670fba1fac2b38d7b189235d425f84fc80cf195c327805709de015402384ff154647f42ed8765263e019c427885310a2241caa8476589fe2a8c2ec85df21e2526489b8067036200ec67547239176015c02a85d90bb6220443e886f23f65544076861b1fb9048e05f84a70abe47f400192ff17124c8c3b28c6b257a1fb409187251971048e05f84a723fa000c09191190fca159c6478cf5009600ec13187228fdb000c63591fd25fe1fb2392c5db1962326c639803b04c6012c39285330a7641dc6554b7d83322df23b2c391171110e60298438824702fc25391fd000601142ef85dd1b0a048c0ac805302121d9401a8093189d2e262af843696fb06c46514123800602fc2ed8c950246448c29990768fdb07bc05f804525d606646588c9b0fda31ca3c9c6c90f25157e05f84070006129c97f85db16fa05645c4805720ba41dc96884b90a6616cc2af8cad0332448c4fa8c8d0aee15346be455f88de13f4874855e9713000c5be8159017e120420384a725fe2e246b9846f10da01b412a827104ee4b446838cf11956013401d819914e92e265be85d9017e12042038003094e4bfc2ed8b890c661194027815900da095413b827b25a2327c64d803b25752e265be8003017e129c97f819908ca013c00181590bb202fc24084a70bb62e6c319825504ee2e246794b9b800611940ac85670fca496a5bec5d9017e12042038003094e4bfc32b86bd0bb635ec97692d10b1a32c40cc8b7d1aea013c231863322fe095413b88ab19ea2e2601d8a7496fb000c0cc80bf0bb641dc29989f5224615dc647854d1b012d360018159017e12043ab8b490bb61d4460c804f08ca29d2374cbf9183a2ffc60c8ac70b9614ec3748c009693039406f8c0c95bb2a8c53a871f21fe02ac553c5cb18392a96aa98d7508e635e2551c1590296323a545c877260e313c6248c2f17f23094622847302b2172c13180df14a314ec39249078d2a30d425f8d1e91d7013c0268d06915705640ab8d3890ef00ec01b8c088ecb012400180bf0bb621dc0fb82df0ebe1d948839201097241744558fd9007633cc2b28cf09157095484f913690ef44249a447d981ce4d02261cc2318ce31a41f9c4bf21cd05ae01c803b18ad05763278657244207842754123997235fc64a93bf01db36149a38d78815f33f497b8d2e800702fc0578123000603b402880450d7e176c2ef85dd1516102c0ae852708fe104c042841107e60d9c01a816b0196094c13f416b8cb2176432385df046a130c16c4003824602bc00180bf02d6308c35f8877082230dc2058c3b06ce06dc1a489b10ac726a42c889a682d7149c0aec6b102d5048e0578003017e048c0ae83ff0ac51ba608391268ac7120447581650eae30d43748c370c9e19643238c3f0612545c61882e306de22ac862840b131209dc5418c3b05aa30bc2cb82a51449048e05f80af008a195c32381230ac6130c259456381da014424087570cae19643238165218a12cc913827708160b52091c0af01da02fc24087570bb21ba430c86b10c9e195c35e86590c8e176c25387510a1218cc26d827104ee1b9c2c3854f05ae14ac0e18ac71206048ca97856317662cb45a48311155e0ffc18245638bb2158c5cd85911745158e32c86bf0d8a4f1c3fa883d22963fbc1dd83c5076e0d9456e41239492291c2c88a4a815f02fc0018c2b024602bc0aec6bd0dce14aa091c5dd015e014402286570c8e177c2938cdb0246335c259846f01d6024c01a80ff0212049c0948c75218a4bf40a7825504fa09c413d8cbb198a32f4660803b06e603a493241238bb202bc5638c970a4e336c24085db094e1d443748757180a18cc6698cc51982241c0d18255009e11940ad8562815f0144091847d01e202bc0ae943b169910de35886ee82bb2a9409180af19c61af435f8c550a560574a4b92d706d24bc2057c47d01e2129c5528cbb0d7a54dc0578c550a56057455140af894e301466080e10cb2191c55282d72a6e338c2ed875119a6119c027847d01e232ec13180450cae1af42938ac719b602bc64b858d198a068c0b3906f207e053caa78c7514a215dc0ee8cde8247338c5528cbb04c600ec02880450bb6177c66b84710246149c66d8aa719824cfc5c480e90fb21db48d48c75021242440499537257232f421b91f68fb303a43ec852719b617242814aa78246149c0aac6b1081e1bba091cce319ae11c462a8123180a038c5538b7d02a60554662949719b52df65528cbb14ca32f40268ce304c600ec022871f21fe2df49dd8c9696fb299465e80510bbe177404d9345006a31d407f926506ea07546664aa799ae048c60280e318aa338c2388aa51976098c01d8051008a19643238cc1267e54dc16b88a3154e4d1463a814906352a9e60291491301048e62a812302a6055466286eb19b5048e02885dd0bbe0114049803501fe315466b8ce3154a32ec35e812301d233045328cbd040a2df416f82f917424d1464b819f17d2047c3a0872924822a9c6694be9881e4b5a5d0cccd1976299465e80ff18aa1af432c86bf18ea046c1ba949924ae33241b583b10e821da41a69259023e0f0c56a4b7d94ca32f402885dd0bbe0114049803518aa32ec35e86bf24422df463a811b29320754664836b199a) (ReplayFast.packedGroup 6 0x19c23f8527008a1af435f80510126299484880ff0236058ca94808511d654ac12a827b02d64cdc23184671afd05ae0018151086e02fc0338051008a024c84880ff02421d243be949700ca177c2ec90f1094e039c3748cf3069634da032c36b293202fc253843700ce149c00180450d7a1afc03280e70fb231a4656805101264934848874b02361fcc2cc857703ba35f2032c36b293202fc253843700ce149c00183f318d2314c0b58c2304ae1cfc88387dd0ebe07dc03284fd098212fc6334257817e019c29385db0aca4804aab8c6682d7177c2ec90f1017e019c29383f318ae129c634836b293205ac21b847f0006011435e86bf00a2024c53294972122316462f811b009a095c0ab952918ce118c9d343f3817e10dc001804507e60144049909101fe4a021f9c36b293203d42ef85d921e202fc253843700ce11fc001804507e615843cd84c30abe31cc2ef85d921e202fc033852701ea011423f856106d6526465084a7195a1afc1b4864f0cae176c0b19529010a13bc13d826d193a32ac65c84bf15d1157e08192808987000c0a880bf00ce11fc61b8c29188e30bc61282612a523114027846301810fce001815100a6015c396855f0006322c612846307e50dae07a85df0bb243c405f84a7086e019c23f85270006011432786570d7e0dac261861f292e15843ec805300ae13bc392872d0f36322c6128c79190612fc1a688be8f37000c2afc1510abe0062396c0030fb24d4c64647258cae193c02b84ef00a6000c0a880bf00ce149c35f836b0bb654ac3928cf31a9232341a69217119610f445f47258b9a000a30fc0030c3e173400184c302a2177c2ec90f1017e019c2939343086e04943a4877d0c3e1ba43a3816b094e11fc69b8cf30b8209846be92f90eae25644758d731afe119c7ec46e9817e129c033800300c2039c3ec8d3714ca0e0c2e08d0906de35f46ac92f905f2057230fc0bf00ce130c21b800302a2177c2ec90f10a4e4d0c09285678e861d840fc455f8e864e4a261c0bf00ce149c2ef85d921e205ac07a84a7086e11fc001804518d2173407384c300a6058ca948561010a319c62f8255009e118c0ab8a748987000c05f80670a4e129c63480e70b9a177c2ec90f118ae10dc62884c32686317c4ac826118b20dcca6244c38006052c05f80670a4e129c63485cd01ea10dc23f8045292e158402b8c6708c6130a21bc0bf00ce149c00192e7080e526421b81b118c110de0d58002880f02fc03385270abe000a1afc5d90bbe4c7c878913681db06549d440c18326040c99b408b811600dc8f740678006019c07680c1035e2a9a060c0ed000606bc07686bd017e101c23e852b0bba019c00180450bb6177c60e8159033206c46008c11158e042c04c8bf9181e012406c84370eae23444f0886d181a302c43b8ce700da01fc1728035207a021c1a090ed071611943cd8c19220e417425c80c081db02fc203847d0bb2019c2ed835f01da23442b38633017e11f400185cb181601343ab8c0d04b22d240ac827710ee2d3453a8bf908ca0b9430f8c188acf000c0338407017e11f4076875711a20d7c2ec85db0c66095413b85cb0cb2191c16b85db0dd2159c50146e999f63394153897a8acf00dc0018b4902b202fc02690ed08ca159c970861f8c9e19642ed8751060e264a2b3cd1f19e20a9c0ff872d016103b61af840700ce000c2ed85df01da01ec07d80f10fca093c30f856681db1ac4076954d0ddd03b6076835f0d7a02fc203847d0a56019c00186b10bb6187c6108c0d0ace11cc02880b90ea21bbc374904f07264af230fd31f0006019c5a4835f02b2176405f840708fa1af429580450bb6177c01b87eb260641dc55288eb0e3e41bc87f82a1015604ec043808b0c3e4244094810b046a54ca30fc5d90bbe01b40288231151503b61af80670bb2176c4ac87ed00a6015c45d888110fa21bc93f80ed0a76187c3928c188fdb1af405f840708fa14ac358943b0ddd1c964ac800306be056405f840708fa1af429580670bb600dc06f87eb260641dc55288eb0e3e41bc87f82a1015604eca87808b15162b1c65c85cb0e491fae00180df02b202fc0228439010e02ac87f87610b9607da3f2c5d90bb603ec69585cb25c51d962ec85db25c51c8e2ec85db009221ec43f8c4f0c36221211ec0110479159e32c864f061e0c1c5fc8c0b0b960b944c9435f817e101c23e86bd0a56019c0018c1d01be1d94395910706be1d5c69185671892037c4688d0b05ca526a2b3c407017e0d7c35e852b00ce307400180df0eca43fc3b0805101e2159c0a388ab04fa43122b3d05300050d7e35e84070a56019c60e800301be1d9487f8567006e36143918aa523f6342c1af88b88ecb02ac09d808b18922b1c658435f983a196432385db18d622ac1af932305b6352c67a82ab12fd1c8e2038067183a159c5528d851aea013c00180df006e02fc35e852b008a01543b28c4901e22b1c5328cb11a46022c13380ab15ba1cbc95e872328cd1d9606f80370bb6177c09d872f049e1c8e12a826f11564e2a2b3c0bf0bb641743a884b924323122203c91700cf000c05f8045094e019c06a80e701ca1f646908051012642442038051094e1ac421795550ddd101e203827b024e4312033c6bd00ce14aa2afc1990356314a091c1ab18d1019e2af80bf094e000c32786570246)))) (q (q (ReplayFast.packedGroup 6 0x177c2ec90f1007e018406a837506e633b4697820504f254fc0b3823f010a359423b85fb1aad03063da877b01da030467687371a0103b667f873719d503061ce83e6817f4f4409940658ea61f2c21f400981ca2d243d280510116039c6908009007e024c84880ff0006108432b86bd0a5e14a4968858d017e019469340bf8126017c03180d50006193c32c84db25f2034c68f81e1060a105c68c954d0846344c2dd87bb06e214cc3a68138811706ac0cc8c5b25a2327a032c5c103f21d7c3a6930b0a6614fc54c8d1e8013014401f809321220ba463e84ff193e064c00485672499002663e81dd0b82349a001c0bf000601940048b49094e05ba033ccb9189e075c6c340098012000c0458151035607d2004c00301161d840d580bf0116000c3a1924d0012030400c8067094e03b427f85cd191903b600480030b9a32b2033c009000630045ff85c103a6307a004c0030116054401c8065017e019c2938009094e2d24973812301da05ac3b08763018230344af8c1882d7000c05f80670a4e002425392e700ca2d24045815103fd03b605f80670bb603b2091c003017e019c2938009094e4b9c0328b49011605440b581232726000c05f80670a4e4b9c0328b49011605443a180c1024a303c1a0834b25fa3022091c003017e019c2938009094e4b9c0328b4901160544091416b800602fc03385270012129c97380651692022c0a886ed024730849c980c1a1fe1d0c92780aa8013019432b8647096605bc12b836b001235fc69580c104ca34fa004c36b00ca048c004826904ce344a091c0bf0bb611c423381231ae61d8c02b816b20b900260fb816f0116002400141f7800606ac04540c18116000c0fb81ab009e118c001808b02a203043db8cb909fe32520fbc08b017e019c23f80031af24be4a9481f686d71bac03342578dce019a091c16f0006022c0a880bf00ce149c09181fe82df019400180e701ca34820b5c7450c8e02fc03386570966000c0458151008a193c97c84f10126424407f81ab0241022e05f80670bb6022c076c56920ed022e00180bf00ce149c323865718ce022c259816b080e13fc628814b00ca316c0728c6908c6173407687db0a0505ae05f80670a4e000c0328c5b01ca319c0458c6908c6173407685030fba1d9c0fc40ed80ca02fc033852718b61a543738c708117000c03280bf00ce149c62d80e50bb2177c25392e717f6022c63886ed18be055c07681ff0ec243fc05882a1054e539462b40ed817e019c2938003094e4b9c5fd86ed18be055c0768c232a2a11fc2e08c6d09b61422076c00300ca02fc033852718b6039409d90ff2759022e05f80670a4e129c5fd800325ce019462d80e501da317caa6808b18b203c4611813b05ca1cac883949a81db119c03280bf00ce149c62d8267094e2fec01b800325ce013c0728157271629d439785c1027603b46368c2303ae314a045c065017e019c2938c5b094e2fec00192e708fe011432c86470bb605bc81f8c590bf6022c611805121ca4b7413a8c57054e25fa045c0bf00ce149c23f816f008a40fc62c85fb17f6000c973806518b6193c32c85db017204ec17283070e5e22b43bb8085248209d41028c5680cb02fc033852708fe011432b864700ca12cc07d875704ae31c40b58c67011609a412e8c5f272e31620b5c065017e019c293825717f6191c32b84b3086e176c82e8751097205aa045c00304ae02fc033852706d6317c0ab806517f6037c01b847f0eae31c40458437009e51ba1b5c00300ca02fc033852704ae2fec06f803708fe191c32b84b30eae31c407d8437008a525c2b08c2300a6011c02b813b18a2319c397814b2479095e04580bf00ce11fc32385270cae0194259875700061afc2ed825701be03646108bf90ea22994a4b8c19181622dc1b48c0f0bf630241a58b0084af10dc12b800302a2022c9894257811610dc3b280bf00ce11fc0328757086e000c0228c21098204ec65c8c4f00a2075c9a281f79b0e49f464a408b817e019c23f86470a4e195c03284b30eae000c0f780450bb6170412b80510ea22994a4b88b7226e022c0eb93451b0e35dc233955e811702fc033847f0c8e149c32b806509661d5c12b8a65292e22dc89b85db0ea2000c2e081f702a203ec21b850909b6361c65a8c1f1aee037c0454257800607dc032806707e64be41b5825717f230a4260c0df249a47a40764257817e191c033865700ca12cc21b847f0eae000c39181f702a203ec02280d904ae014c0b1916b010a03fc12a8121266e1d1c398813b1842119c60c43f3800617040fb8647017e019c32b8065096603ec21b847f0c9e312c60f813b0a121cbc27a87452a520064648436b83ee02fc033847f0c8e195c03284b30eae03ec001804525f2074c12b8bf9189e3114612846724a609a412e8c37272e30c212bc1f7017e019c23f86470cae0194259875701f610dc00180d904ae1cf490c4257a60e308460c8bff08ce1edc12e8959181507de32380bf00ce149c32b8065096603ec21b847f00062fec2e08c6d0a1212e426d816ba432308a032c0bf00ce149c00184a700ca05ac2e68c6882d7019400185cd000602fc253816b0fb20544032836b2932177c2ec90f100ce11fc6798c47195a17040248d7d25f21d5ca958d7f04c6119c060416b80060544032836b293203d405f84a7086e) (ReplayFast.packedGroup 6 0x2462ed839d13a617ec06680c11831023e5328c0b00ca308402885db03b630541ce886913a642442fd814315323062000c00901ce017c00185d90bbe00fc87880010fb220146798051012629946a490911a1203fc04785e31afe03b40918cad024210e40ed809118d235643a4834d0efa3f9499581dd1a6e1bb498d41238bbe17648788cf325a231a492c82a11f0104860738001191a002400185df0bb243c4679808f0bc635fc3ec8a651a12014401f8093212220146a480d50d7a196435f8cad076e046c0cb811f10e2356208fc27b007e1ac435e85db0bba0be40ae81e1277240c40b4855281db039c00085df001217648788cf30fb229946848051007e024c84880ff100a017c3b4876f0e8e0244646925701da0dcc6ac83f71a6d02466a4803f023d023e07385df00121764878800119e61f645328d0900a200fc049909101fe20146a4805f011e356404887690ede1d1c0768c8d023f13fc21c932718d20d3408f40ed80be0dd492b4091840a018410d82a12565023e00483f70002039c00487d914ca34244028d490bbe17648788cf300be018435f85db1a6e0d941a38b0926b61dac3ce8383265608ec6ac82f914f50006000800900ca0552000c0d90002023c62280030012019462785df0bb243c461785e3007e03542ed8483012230944ac8c310bf625442b08c3706e62d02048c48300060364000808f188a105c0048065189e177c2ec90f1185e178c01f80d500a6058c042826d186217ec04887c30849024603180610f7a1892047c0030012019406c8001189e177c2ec90f1185e178c06a8a9908ee03042698c4b00ae000c21086bd0b822c5401f86b10d7a176461285530ac230dc4ac8c3106e62cda000c00100cf135c060400180120004a4c800300a24b4435e81d709fe05cc01f8093212203fc53280650bbe176487880d900be1ac42ed8559011e12e4033809118a231b462b8c5918ce178c2fd853f1759024602f8063000606ac09087410e8e1f1c3e0842700061084aa5926b2a4d019e64a8cf900ce31c46a992d31af214fc1a69216811f002404980d501a60c7c7c040138d9e0ccc3f8400180a200fc04990910012299403285df0bb243c402c80d50d7e176c009800101a60b7c17c8831011e0304076809119ca326c6788ced0bf6274c1ce840919d503b607f80030cae1af42ed8c7318f231ec645927f040a105c92089d30b1a03b43ba40c18bb6177418540918006023c2f1809300020024028803f2122299435886bd0d7e17642ed843903ba050c2c78a9905c203040488c6d18b2048c633409181261ac417086bf0d7a163c00185e300a200fc84880ff14ca17642ed8091069a20146a78cff1a8e048e5c085fb1781030605b93268123017c03085d9023e1d043a387590ede4d6c10e8c9d1a1e00445c0817c811f002404980d50002034c17c82df0026014401f909101fe299403285df0bb243c402f8061192a344465c8cf91aca10e46388193026a047c3a087290e6e103c68a40018026014401f8093212203fc0048a6500ca177c2ec90f100b2017c0318061000600f42e984b909b6135c06081231af232546888cb919f22fdc20b843903b608146388d6503260b843818705026a047c3a087470f8e1d64388876f087e0244047800126b614f42d588010bca05fc1d086ac826b31c42ef85d921e233e41a692f50802354a091c5df0012176487880130972135c0918a650006196435f85db193a326c6398cab24d608140ed85fb0f9a0ee465389d30ef60b841f192408247177c00485d921e201940498051007e424407f80130972136c26b80c10d7e1ac435e858f14ca04d40ed8122826b000c2ec85db18f249fc2f185771781048e06885df0012176487880650126014401f909101fe004c25c84db09ae030435f86b10d7a163c53281ef00be000c210865903ce0ee417084390246319c6838cf12a96064c09c876f0e8e047c939834d026904e69ad834d069604d66a384011a69048e028803f0126424407f800914ca177c2ec90f100b2017c03180030842105c0918c592a4e064c09a87410f8e481c21f413594ca177c2ec90f119ca014401f8093212203fc08f9273069a33f42008cfe8247000c20b85db0bf649ac4e987c901da33b41f183e1150903b6001803d0bb2176c10285e30e2605e45e040c18d7e1ac435e858f0012299402c8003007a19642ec85db1a1e33dc65a8c911aee361c10284170bc617ec9358bc10f92076c38983b902f22dba032c4850ead004e004809300a200fc84880ff14ca017c03180d50006004c06984b909b6135c0608d0f1a0e105c29f80650269030635e86bf025e046c07f800900be0354060930b0266240c1b987e104f234ec29f8d348183002403187530e9a1f2c3af80c1033203b46bb85c103f103b60978003082e10fc935853f1206361c24187568183000c65a938f1955004e2ef80090bb243c40498051007e424435e86bf025e046c532806105be0be4060875500261dec64e8c9b01da1cda060c0ff00122994028805f01aa4c2c0998533153203041ba83731aae34bc92e827902ce43946ae40c181fe3404683837124ba33f468582790fc1004e0cc800905f20b7c04980b700a200fc84880ff14ca177c2ec90f100c6018400187550e9e1dec3ad8773018203b46808cff073a05ec009842281db)) (q (ReplayFast.packedGroup 6 0x3a9c762824b04a21f14106860b1d3e0b5c76582a70016228a04fc0491c1201347538ec51926324405d809f09c20834062824a8017002c34a8eac818b3b140268ea7018a182c7658c930092382405d809f08a63244270828109ae3b1c1368ead0d2a22c448f88e10daa259c024804d07ca1a2417790690e1d0316762804d1d4e02ec64980491c12027c648948909c1027e069802d0056027404f904d049a115a05dc0491c1201347538ec51926324417e82f705fe0c0486f84e11d5a3b04330935f1d9602ec762841b0912011c42a890f018a035422e824911c200d44b383e111f6060c19e934c81ab0124026804f0896256c4b386830995031642a841b008e459c22a860f048e092404291f926c223844b3816d07c2079c0c188fa817701247048ec50d2a3b1c054c477245d002e0268ea7009238246488c931d8a002c17880ba8017013475380491c120bdc13680ef0656002c2078eb280170b2c6d882c91d76012470482a1000e016402d800b0eda1cbc05481ad08263a6a005c04d1d4e3b140058c9319220a8406a80bb056e0ad406240d585420b2416280c59d763a7c1a3821881770bdc27092550c1a43d2057c2e5062d019e03d807f260a40a2031c14b2621018629186c280bf0d2c73e401b8006108435e801b0dce14a200dc001003631d402f8c8d01d2104c63e405f8002006c63a811f02da023c01f86590c8e176c209840b08220ffc63e8c8318fe321406d8c2500a2019c91390e5037a411c6398c7b24fe06941b789c08037047c37380d50036047c0478065015e489c05d9029005203142b480d502da120c02f806300c2000c21086bd1532048429785090816105c211812d09721f0c3dd834128221df43e3838b088254b469f40af818a019400d808f007e000c21086bd0d7e17642ef811f090605b429780af21e20b1c870836501ff009c09640af8006108435e852f0036047c0b680c500ca017c03180610ad22a6409b8121082e02bc07f812d0682108c3e1877d0716344c06d8c368243347c06d8c44815f031400d805f00c6000c32c86470bb61b9c20583ff02420b5420b840308461eec3a68133265e02ba09bc065023e15a454c801b01aa120c062808f0006176c07681cb039203fc28484b901a21b9c09093690a7e34eca7c8d8702470dcc9d141219af2355c0df8d34823f000c2108720818b104400d40bb8826006a032c6470cae000c21084ac8037000c21086570c8e12b40008121192e041c08f808f01aa195c35e86bf0036009c014811b205216340328cc101b630ac06280bb090a2a84000808f023e048464b810700361af435f811b01aa00a481486570b1a019466080db1856031405d88d10006019c669841700be018c5349257027902ee000800308424c3405d40c580ce0b3466481a5018a136c91081e102520eba062ccd30d621af466f85590a7e031205dc6bd0cae16342ec80bb0b2e03062ca8bb88177176405bc9f70b222802032c029192e000c21086590d7e17642ef90f100ca02dc9868cc9076e069409493708037000464b808f0bb2177c0768c2b01b6023466090f100ca32ec4ac80c100060004669841719c60164030803d197a553c102801b0e261f3c3ba926b017608fa090c08f0002000c21085d90bb6177c0908cd7024629f4076805500ae30ac06d8cc121e20194986954f12a1048e001810b024504d600181238842234a090c08f0002017c2ec85df01ba03a46158cc101da2b1c87881d51741047e047811f0006108435e8121021614ba090c0010bb629f4076806f00aa015c4ae8c2b2a9e036c3ab8cc0823f023c0008003084217642ef811f024603b461580db198243c4032930d00ca0484060c1e509a60302091c6bd0cae023c08f80290d7e046c2c6800101aa40a40138c97000610842ec852902521f8409a8123059a4c8c82d8cc914d206944e2412381aa023c81481070002017c03180030842048c1638cc101b630ac0338cd3082e108c3dd930d0dda09c45349256826b17645068bc50b262f5a091c48301aa00fc0008659205633240328561034a338ca9892f0823f000464b808f01aa000c35e86590d7e17642ef8cd701ba03a46158cc10126299407690f1100a32f408d8cbb19920edc09b8ce3023e33341ba839d163904862ec85db0bbe2f9c0f182f52a9d03b601f85df0bba21d2048c0030842178ca9392e506e631e2047c00300131084586400180c6035400180df01b20024000932517f201945328c211816019c60c84170bf6023c5ff80911802041c076844324964c2a076c067183214fc29d8c1f183a136ca8540918006019c60c8417158e075c5fd8c1f0a7e4f2c413408f81be0004004932500ca308406c8bf914ca302c0338c190bf602440289345011d024600185d90bb6010c048894e811f000406f800901b22fe45328c0b264a01946108067183217ec32c86bf0bb630040478c11076e274c1ce80ec8123178c604408f811e010421c800101be002406c8bf914ca302c99280651842019c60c85fb00060b0460485e307e2196435f85d90bb630541dc89d301962dcc561408f81be000400480d917f22994605932500ca30840338c190bf6000c32c86bf0bb2176c04782c11812178c0ed8c150772274c3eb8b40811f30045fd819314ca302c0328c210cb21afc60883b7011e0244076c1db1829) (q (ReplayFast.packedGroup 6 0x44ea03ac6450caa0b6a039c65f096101c618892c68017002c0ae405f8cce01161ef928e80870a1c17640418d9245b201fc05f1f3e0d3473b401f9cde37740d38f088017002c038803f008601d4020830f065610249d2807312c604f4344803f008a007c4aa816f0cca207434d84f70cea12c2020c07312c604f4020803f013e0c44452939f07ea102c1ea888b11fa0f8c8a9409f80e6027c4a3416f80e605bc09e409f80e6258c09e8689008200fc022935912462dd442487f702f22554332809e82f3010c02285f527de1864331802082df5324472416b8662484a09ec00b00e622ca02fc34700bd04861e08076813f4d5434d407787c604f2039c041008a01cc2cd900f26b205f2039c045007e12bc27b80730cce010429793590a22027ca3b861900ed027e039881d1fbe2d9c48c8591122901de02280410a5e1444360807100e600fc03b84af0a12123425a86750c8a12e4021810f024214c40b5809f0c3605bc308903309ae375c7338e21036a48620b5c16b013e01cc038803f008a186c2f1816f1bee40cc308416b80e601c40208045013e186c2f1816f0c2240cc0b58e8482df24fc2c8893082d701c40058075065601147c786eb054e44fc7d2834b1125027e49e8591125d01ce04f80730082010c02288cd1142043c33a89530cd605bc0b586cd26b224720b7c00b115e0f9446f416b8d8e002c4578689251e465447c83bb05224cd209ec28729ed027e0398041008622841ec880280e7002c021809f115e043c4a986c5229a01cc47c4137878a210204fc66f0016237c36788af119a0f9434486c7285501ce020804307a63ffa02ec32f02a9016672f8e890b9e3a2a011c8490fee51da010c67b0d31007e02180452361002e09e800b0086043c46e400b80e6007c022804126b2051409e815d00e2008c021807500ee002c49189550bea17dc30c862912c6191432686630ce6409c22c867b114a008447e83e9060a0c3c34c881d1fbe42ac0b58934804319eca7481fb10920f0c3fb809f0d31002e0ae86cf027a008402c889b026e002c1ec88f50776231c363944a80b3010c0874021827a008402c8845008a01049ac804300ba254c31485f480b305747f5871729d60722010c66f00e6007c022804126b2051409e815d0046010c03b867b004201641e783c502de17d4314861908b2027c34c881d1fbe017204fc041007e010c0228313062a0a941548dd11b52365c6e9846100961eda02cc15d0cf6010c0fd810f02dd00860ae867b0cde0a84367804500824d640398071008601d403b83411fde0f2c363883f2536512c8ea87f707ba00840bc85f51236027c47a817f00b105e60ae867b00ea186430e86970d3213dc187817880430084022864d052e4d3c47a417982ba01cc0388021008a01d403b8179269e246c04f93c300b105e62cd807300e2008403a80770c8a192c182824f245a18a42758059123504f60bc8041008a04f446c852f0a22235c2c888e4827b01140209359027a0574367852f0a2205f40bd88450e0e19ec4a1417b808a010429786c10a16057436785d50de6251c362914b10520eec1979407118904f60ae86cf0de605ec42281f7008201140ff813d126907fe2c9888a83ef175402080450d8a452c2c883bb0a5e142c36085111052501c19788c282f70574022804126b207dc0ae86cf21b21c1c860868702f6072647c896323823fbc466417b921a518c450417982ba05ec3678179008a01049ac88371fbe072433d870703ef166c807817c8393057436788371fbe20fc3c0891d1286422c2d2890d21b21c1c47c863d20fe0c3c8e088cd22c60f24441405d82ba01cc038802300ea01dc81384590392166c0be849700b907260ae86cf0e0e433c0e48687121505f60be89190b4224520e4c15d0d9e436438590cf07ba23dc14b921a82ff1444946417d8b4a16ac495417b808a01049ac88371fbe05ec0ae4179808a01049ac88371fbe05740bc817b91aa237c33d90ab02d6235a0bcc83720223f7c0ae86cf02f20f84a748333250e0eec00588a082f30574022804126b220dc7ef8179112a23c4845946311d905e60ae86cf008a010441e85d50de604dc8e08893065e1b24415850b0a5d05be46391c111e905ae02080450279059e343929a82bb0104022813d02ba24ea06ac0d5096905764a5859112d105562ea910a827b1444297413985523d1209bc3d50015048602080450d6614ba06ac48d0a1103166ce8e55032a392a04fc91b0b5624ba02ec05d11fe1694482405d8b4e16bc48c405992ae16bc484400b863e4e7a003c04d00923b147538e09013e001c02c8db100ba19c4825805b1d3e3b2c0628ead054e228c44e800b0bc63b1c2528ec2818b03bca09405d8cea027a02cc09f0cea016202dc27108f6182c31940598092489c7044007809238240268ea705ee027c326805d0806031400382d301d6024c8154007818a027c1688db105420134753805d08063a7c0248e0905ee3ab416f800700b2016c18b878921fe49ba062c04d1d4e01742018e9f0092382417b8ead018a0a9c9138db0818b017444f88a7009a013ca0d405d9d8a0134753860b1d96012470485f905ee3ab402e86951d8e02ee07880a880bb0b7c02c805d00b60c643c587bf0c4d027e0248e09013e031c0248e09013e03c476380eb1b6203bc756807b009a) (ReplayFast.packedGroup 6 0x16444dd485d8b22273242ac19129b600d21d1c3c5050a19bc9f583a290a7108c8434851851a213e2ec86730cc104de1428136906340447ef833307c24a82414c67b10330a141e29208900f472c8544805841208ba401c6c10a511fce328865b09dd1fc631580848fdb121428447eb8de246fa3f4c4a1298d1cb63e282710e591f968d686950d151f8e34793748f5f1a44a4e475b8d221eba3acc7590eb5093e107824e8fc30f7c4e347dda0721b9429547db9c363bfc1728f0a8fb3054c0ab8e3e8f131f343c447d786620ccc56d4739810204b439c47898f12293a3e8c9ed0b5627d23e7caad0b562ac23e6c7cd0b42169452347cd94ae167452647cb8d9e1b2c3668b288f93078c0f380d10b751ede19887b68eb71d6c52147c796b616745b147c3840205c23cdd22b0f351f06a6c81908f7f1efc6d2819f1b711efe0d181b51c9d115e2b4850f0db2528c2aa85b908ad1ef6246868d09dd1eee14392088f6f0cbc58d47b580aa09c404247af81a245f2105c20b04691e9691586c30f3746440c84793850a511a3c4c5ab14911d4e3a985a10b4a2bba3a9caf70b562bc23a2cb0715fa167457a4139a55604e415282ab1bbd04e609c8dd683671d146e08f170366395a3a2c75303521d12162c5bb03960b123bec3e513151dee6f68e7b034e3c7a3bcc9ff139a0f844dd4777877a0f0c4d983e1133d1dd62f1874e8ee31b64a51476f81a24b0a3b6cb2107c22e4a102cf6f1f523d541028ec68eb7287c1f28a328eb31d643ad476b8ed62db459f83df15811dae3b58a9107ca2c6a3b5c3e307c22a0a11bd2b5046e0c8c182476586220a0c8e243778d9e0dda2a5cb850ec9115e2a58457299e4f223b4c01d271206423b3c1e528aa034a3b2cad117162efa1d7cb1f065e2b92102c205075d1d7e30c834e8eb728e41ef8a268eb30f8c1f08a1c8eaf1b1c1e094b08eab0efc0b5434b9e9a3e641a58e788ea7478473c474f94c61d3c52c475187660ed414e8436874f0a1c1f183a68c3b126c30e474f8b2e25f2304c60929d11d3630d91e28e97113c20f4749867a060c1d947479cf60d2c7a747459cae06b46cf43458ee214fc300427d84ee09f41b4434386860d1473d47418662055239fc5a50b422e7a39ec5a50b562ef239cd4690a551cde26985ba8e631a0433d8ac88023036c3c587870eda441c40c801101791cbea3f83e107ca29ca396c365066e092a080c10126790b2e1e082ca874327441e28a0c817f0f4c1d040158ce617ca007c259002a1ce405e800f002202fa392c3e323d91c8e13983648e27168442587130e151c5636b837d07320e5c1bb82390c2e184c186830501de101a389c5a110961c3434386cf0b42212ca5b8b230e4616844258713296e284436b867727aa1b3436787148e47168442594b70d121b3c54345458a8a16ea228c6d70ad21144390c55503a6086238ac1c916551c4e34094ee8e23032410181ea8e0b080c10080848e0741dc27746fd86224dda356c03b006e1ab46e6889711de0ef446046ed891e107a374c41b083d018e1b98062855f19a415746e38c361a2a356c0370076374c6ea853b1b511a2e42190932115189e07a832a8c4b516480f43f787ca0fda2d4c1731fd10abe01b803b055d04ce0a6837102664e8481d43ab8da210f434185a9091614343e884c48017002c1d5461f8016550a30ec00b27cd183e00586e28c17002c9db45fb8016527a2fcc00b28cd1796005940c8ba7002c9f945998016474a215c00b085515de00592a48acf002c809456580164c822b0c00b131d157e0058ff48ab3002c84d454980161f8a28fc00b0a3d128600584a08a33002c68b450380164b4a27ec00b25b5138600592988997002c37e44c380164692260c00b22ed125e005885c892b002c905447f8016401a232c00b23f1117600585188887002c88d44418016438221fc00b21b510e600587e8886f002c839442780163f6a212c00b0929108e00590968837002c8564417801640fa203c00b206100d60058034810b002c042414f829e29421fbc23b07ed100651d8a45078e25d21fbd0752126515a1f9c5d50d920cbc41443f1a97e539a1f3c00b0906435a099c14d02650ede2049438856319bc15840af81b602ba031c10700c50ebe12d877887430cd479643838de242721b5c6cd0fe10d3e3368792839316e40e443198df646ba189c6c7069d0c2e1f087ae8603194c89c42ff8d8e3b9a17ec48d2601029624c80a4827b11e409e42f98cf652b2160c50f0581001e025800685eb19949a542ed8ca650fa174c6f50d150b6e01e918685870b0c7c042d1879e0f2c4d942cb8e2e3fac1988a9b0c720e8a164c00b086614548569097016612d2163c50f0ad214aa162c6450c9613ba160c05700a615a415bc6d90aa90ad62e48f3085630a141e291df0e010ab61568dfd08ca37e2156c46308de37ea12bc5bb03ae3ff2126c4b5096611f40788508847f002c810421d806e035c38a421b894e14c210cc50f0db244c20ffc5fd100e13120fbc0d10d220fbc8c041c980161a4436d84530c2e521ca768249092a14640a1855882ff0c7c8ec830320ca3d020bec66905060c44156417b82ee0ea20bcc02d006206420b7c675052602cc16b40cf813606440eb900e814b0a6406780a482bb1a3c9ba92b526cd04f62a4921f0062116204fc2850562)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116a290c521095d24d60b49158926302549bd44b38cea12ca497c1ab035e369a00ec0fd003924ae9c881ea924706d46dd491f836a372a48ec3030612015432f829505321ba248cc9191f9d246e27c8b5292333eac1b88ec8922f43cc75444bd9d5e3e641ba8f5e859f0b3c25e49158c964f4a487d08104fd1ba63748034921b058c9c8490b958a1d3a484c66725222412483c9d316b24fa45b849058d8e539a45fc04f009a01247114897809e22fa128c25504a2225a105c2610415240e4818fa11d7e0dcc7b4490392063ac41b78ea492070dc41ba8f6091ff0dc41ba8efa91fb1934a6648fb8bba4f2247cc20f006923be02588ee83eb03940fa48f191e2396a47bc36f1d2123160fa80e911890986133825f04ca23d47a5420b91ea0982091c20b046a177c3614107820e048a47ac2552582225a130c26104d23d1a478ce510d2a39822f1c03b0bc611b4979421d843a441c90a48ef809e013475148ed89f63f62475c26104d23be2136c05504da0212239c26908e52396114838d06d9238626b88b891b3236470980d71b75038e47088e501c603746c548e59b8a035c70d48e181be039c06c8d9082a709a40a940eb80a203ac04241f5a40647fc714415182a2415c0fa48df8b963e4246ec27304f20da246cc0df01b2363246bcabf0622297a46ac6490cb612ca469d14b0d8a44a2468cfe90b751f660a687d8919b1a3c9ea409d80a20274104841a82a7054c930838a918f0a648b88306918b036c70d48c38b9a172c7eb48c1854e1d3a45fc0491c0d22ee06d80e11b1522e68c7845511671074297414f8096053a3cec16127211dce89791072049003601e838b0f3a1e843b9800d1fb111ce239905e9163055c5a248af85c60b9c70048ad8dde15cc2b481448267041c09948ab883200d2453c5910b2e27fa452c423092d1d4e2d2859d13fd1d163a987448033209c8f8801891471ae4357848708f6153a450c65b0c9212b244fc1390eb1227637c86fb0b42227458c83e5151d22761f083e31501226e1ae86c2912f225c44d826704b23d8a44dc8971eae09747bc489784b609a41328f5c869b0d241a68f48912b055ca90489384d24f7a445c60f090e464a43fc26d049520be8e380348ecb3ddc7d486951f59166606281ad105d159636d855486b32cec1f28abc86ab0fac95841a1833a06846ca40c5a2860312007c2e5001d0a7e2d089ea83930cd44eb8335139e0cd40e489d10d82043c219921083930cd43608337028226d44ec81c9108a1c5c4ea867b053e212443583390d6a1b148a58591139a0e441ac897305ea186437785710ad215cc4e5844307da21fa192c42900690a7e3608335066e05044da89d9039221243fb898b053e27444ea866723461bf43708972853f262c19a86c1066e05044da89d90392211438b8849101221ac19c86b5229616441928355077627342c285651116274c2cc864d0caa028430b8613006a0a7c23d85b70bcb10a425684b5016a14222ccc335028226d44ec86c1066e072442488091116274c3358591139a0ce44228717064a0d542c2914b07761a243fb886b0d6a1664322868d0eca27544e4897309f2520c34d861907220c3c3778f410bca0b642b9915b045202d4042488ba51227523b2c68d13aa41f44e4459990121afc35a86bb0cc2275433a928912e61d944e94565866e092c13681d9038248e21acc6bf0d7649b481b89d513920dfc4e941c98d9e4ffc3fd898b0b4a07244e543558b223ff44e6432590d616442b289cc82830cd41aa89b50282262c1f289d88393276443585a70b4227244e685fb241d050619a835513aa26d443583dd066e0ce4360839113b2275c4e7832511161b9c44989cb02820d644e88599039227222ccc86b0b220dfc4e6859913a5050609581410f85224e30c89d70cce27645ba887f10921b143fb89d1290618a4318875b1391222e19a835513aa275c1c883dd066e0ce436086b50dde15a44e5887f0d8a44544e8487f96ea211438b886b29ce16441dd89cd082a108c08c432593ae276443586b5061e0c94191887f0dde22162b988838ae2110a43fc6670cf6186434c881d1fbe42c45ba859b13960864a5188778282101a43ac821290521c62c889f090df27141ef899a90db10b42fa435590da0f844388a1b07be267444883dd066e102443b83550c320d6450786c510dd072634880d1039250b21acc62f0c5218c4405941501090d56438886d07c20f741ef899d06aa286c204835911221ad437788750d8a283c2fa85f3085a4b0c065854890eb21dc43683e107ba0f7c4ce887107760f644c28a1b0cde21d4142833706721b0419690bf02e615a4448814503c61f2406580350936163243bc87106aa1ad443b85730ddd21de438886d07c2286c1ac861910de1b140878a0e90df21b41f0887107760f644c28a1b0cde28641428a09066a1b0419694e7217e20fc0b987f7290627a4907886e90eb102c438c86d07c2282450d833510e2224419b83390d82108c2c881190ef121c643683e1066a0f7c4ce83dd0722105418f89852a76286c50c8667061e2824196887102e60cd450d8ffd10dd21c614290bf07521b143d693d7141d21b643689c690df16443bc486d938a0e444de83e31312219c1ee833706721b04211859113763ff408c8567085214bc401835b025615c4221841490d3) (ReplayFast.packedGroup 6 0x277c50086cd0d0e19ac94d4bafa25a2d921cac395175d16fe9ec8364856b16fc15a4c31986e30c261acc350b9617347e14c43851e00d215acc43056a3cd22dfc5bd0b8216fc7974c438b9617347ea4c3f8d8a4a6a61dd39903b2469a61bc5bd0b823c7261acf1d0b923c6a618cf1f0b963f1a617cbbf0b2a2822614c63b106d30965aa8b6c8ac30fbc2b045e38006178c16d8cf08c3f196435f861f211d308e569910116f530868aa84cd1575307e2ca8be4983b02cc1924c1b90ba275a60bc597182b164c5e64195832a397c6e4819b1dad30467c98f6f05c63f32607cc0f05c60b9c7054c0f9c1e0b9476e48af915e39ac1728e02832b303c72781951b49303e0d381931b7103068a580c0981b2cf45ee8807157d302e338934e98130fac0f34469a7f22c1210fc469043d30163378bfa87471c2c4228feb0e2e300460282cb074628aa602cb0514fe297a600d44116d51f5e5b587d716c92ffe5f287d717b12fee14290be81bf039406f8dde97f3099c1328fac88db13749214461800611b42308d7897ef1dac6b04bf5845202125f7c33316751cee86a873a97d3358c3614be780a2015c2764a9d953a3c225e3c6f30d96460c8674bc196d62afc2228b3c975f0e4c0424bad9fda1c923d8c7b1157d2e865bb83e116952aa691381e28f4b2aa43d24b9b8cb64ef25c5c66700ed2e262cf8a9e970b50249c34b819c0a0b947484b73a44e13340f64b6f865a07240a083a48f632f945b58b050f622f7253ac0030842492458645fba44e4e6a1f8c67b07e116ce2fd85b2948f434452348d3830629d23ebc66b11a50ebe3eb83ae8dfb19a437e4b638cce520a057c259015d05260a491ce91cb144ca6f463187b22392115c63104551a0e33f91c48ba70a34a7f41ff8d0607fa28fc6db0ba506fe37d851e8207040c0df4b5b93a6186c5b84b4d83d64d4408880349693149c2574b458ca2196c27a43178c92196c25a40c381b6030c88b831691eb03c4a85420b91ea082a3cdc6c302821e6a554c6fb075a187c3614a9d9b820a9c77b459f8b3e169c2d08a9c8b3f2adc2cf8aa8843b0b9c233821c96832d045a289e90b4227725a2c59f0b4e27fa5a0ca0913be16b44fa4b2b9b7a486470a473f8b2e164c39f8bd0965312341c34b238d761afc4b34b1f94c20c44560445f88be0a3c1924b198d22508480f45e9a76a17a258ac7890f9a2982584c057006a106c20c852e92bf06ac4af407b859a40bc03d823095fb35f469386951b0d2bd65d79207178e2f62577d08521120082574c5dd0bb6195c32794aa95bb3f349f18f8c95b73ce478786951e612b4656880e701ca3e4a568cf0f01d23cc2090ca070cce04823e8c59728e51d4e3a98199035e36e23a9ced703463722190d2b703c90c76190831d01090a7e14f8a090ea627ca14fc7d10ea60a7a564cead1d8e1a547654a3b947606940d88ed694773c7c0cc8eee836f2b240db8a3b034a391a564c1b714763952562ce711d1a1a547444ac39f0a3f2434a8fc48023004418b4abb95763b5c0cf8e5e957706640d58e4e954f248c50e8695128d2a9606c80df1b1d2a560d881991949291e3e28a9504a5248e4918a4693c34ad44f082349547042c9568335032108469c3833f04220b52381c7bd0e0529967c0893c934f269c2c889b08a07140c671495f835e368224cca65093236cc0da8e468933068c0cf8d9488bf126422f495980aa083c19248f1912e236434a88f103562562478c89711b21a544af88f0954330b490c8c0694e729cc9ae422b845600523d3c0390f4d23e602b937d089e23e2547c67b0f962a2e7f9869a950f1994334874e824328244c98a07139e04844d4486f8e9252bc096420d8056083481547798ef2164443789d6950b40148d083b48e0712349218703095d2a0e085819094fb403c0c8492f81f2542a2fbc2250bed247e5b583bf1609087e192821f05ad2366497891f1cc122ee45d88d894f71d3c30d8a6694b329647554a75830e0cec01a41b7836e28ec0cf8ed094e719d415f86608dd348dc04b91a1051e1ba2534d5351855022e0458cc094cb06ac0cc81af1b2522ee07288ba918b19d416c42d78cea0a3c16b46458c8a510a0fac1f51189298e25680f7096929661b983751ee929461c88364948f37140dc8f1a8b33291c2cc8e5a949b11041ed4a47835606647264a438c5a0212290c1350a4128ee0d581b10332392a51cc12d22b200a48148b0c944f1d7449a4a1fa34248da50eca1d036206e46dd4a1d9e0e06bc6ed49e18066090a007c14d001d01ce326807292d306c44b449db834a06e46d9498f8806093c1b44923836206bc6f44897924606bc0d58d98864b108c19286e8905f4ac43a4882e8b33067c76942638a920d9a007c373001d098602588968417082c1308f3f04c63de20d0d043277903162cc80c503424fd4723497d877e0f3458e4969835e06646db496780c20d6c49a49639352281c1e089ce92bf06d46e2495d9992069464b495b891a4c524acc1af1b45248e4918e5092af02cc05a838692ab0b4c4a7894a87572a7c5568abb07562ac24a9c15720bd254604a84ae929f191c32c82d8929705a4828922300c1251e4a381af036237ba4a3cdcb03723c824a1c64b237524fe322941c927b24fc49e81b70372365249fc1b1035606bc6ce493d9b7e06d472a493b88f2)) (q (ReplayFast.packedGroup 6 0x1b5c83b418f8f8a123427787bd1e82291c4d3417195c2318c9b894b70802199442486950e6a323209dc0150b761364267873709ee0fb41f581e107ba12e42cd80890a0e063c0c682af151a05c44ad84b50a52559c2af8663027620d20b8c3eb07da16ec0c782af0a0e14140f0873704c213dc1ee84b90b361294219821f02e214940d042af8b26165c60b87d117a22ccc5b0867f050e514490441a1917612e45468777165606844d395670abe0d04a5b86771092008c3c0847310ae0abc42d4171836e05c4546421f886612940f088bb0b760fac0c785070a0a1cdc27b83ed0972166c4b485cb151a05c429281a1134e0d042fc825511623ba46f1927b1c5d068616c865d08be0434094923118c62b84398840082e314ac0b886c10a2a02141b3821f134d063625384a90a521ae428a86e8827718640114111901a1f6c2e685c91c3a0b9478040b18d2a230a044c0150162074c15a811103a206340e792b7127a0a7c15a88df152614c406b8089243204ec23e84b90e56441c05e82e725921bfa088c111012a4d740c884a705221bec1aa81d1039e4e4491b83b1169a0204360924909aa1bb2058c3d1056a00540d08ad50162042c0dcd4d903220d543d98b5481630ad461880b10e7e06e446f40b183aa0ff445d829f11be1bfc15480b10e661e3c1f583ed29422a4c90c80af097248fc1258f030b963dc256ac10b012a4d740c88a7187d610dc8ee49e3825629c23cdc95b1e760c9c29284330bf208ca397c10b04991c0e085809504990f460d0810b002a075c0ec85bb049a00b40c3809507a230d463084af11aa1c0c292842f270231a43cd43d18b76042c1268095030e075c0ec83d10b261cbc2cb8bd116c20f8459943d1923612e44f18a8d18360c3c27b83d10abe559c33b867b0d3620747ef8c8487a3518c3bc424d83b206441aa8b55086e0c9421483b10e6e23f20d0cad5056a00540d0824d01f6312a126c2b50a62129c252849f123609340f541a1856a14c4253893d053e237c54784a5093e491427b8c3107ba0fec1fe81d50dfe22ec154852b0d8220d47fc86190342269c1cd83d0834324fc0d04ad5802a16ec25c81d703b22b54623893d151a315c928852b0d823fe41d889a698af141c48d8c4b881e05c44be4c478a6210a404a8b55126214aa4d3cc1b134e0f042d84b5586aa1d2401a4ad5802a14c421785bb091a12e40eb81d928c6295c56a84b3127a13644f190a30ef12b5621780b5047d295e20a817108811f1e5aa87c68f67106c8db46ff9f2a172c78743d181621ccc3d983d10b221bfc52b802314a52a4e70f85cb1c792a3e6c185cb19c12a3654685cb1bd648647194a8d9b7e486470b4a718a32021413985be900b4ad4402921a93c7278c2e58e19243237024f1ce37243237ca4bec531248a10bc377827b0109246e0c7841491bf37242e58dfe8eef371c90c8e1c8b7b0f8c86545b193ae26c41de89828abf275450b83c5130114762d89028802b00547fe44018f96212442287f70e2e10049b88a0d120a26aa200c66528ee186c4e98a13153626b20c7c5070a0a08fa00ac015072240e45bc418d8b7a312a00ac8df13c600540c7818d2562315c01a401593c6005446f84151f02147463082b50b0630d437c897d031206142db855f080213e44918a6d2acd157e2af892307860f3c48d455f8eee050463d855e93c7313c00a88df082a3e04187851d18c20ad42c18c350df216dc4be89e3124613e420083c3079e2d4a4f1c2b50b36559c53683a10eee050463d86c311861b5c30d8a8f09f2278a3bbc77713420f2c4eb4a6d92e60f844b8497d94da25f45d083cf078e28fa46fc51d1905203646f8c7d1e15161e36686cf1371147600a8491188e1054538851d0c16161c41a92cb101a03443488c792a0529c620a80fb0b0616dc284847d0a5125f64e189d507c22862397d46b18d91c760ec900c8cef199c33489828857286c1688984802b1be46248415063e322415a85850cee06240c285b7002a18a4349884f051e10aa00ac71d002919de6248c89056a160c2c28c61186a105418f832706520c3c37c901b0b6e074c54986190cea12cc25682b90842120425190eb0cee18142fc8ae1151a25f4481872f09f20f341df8b5292fb55044be8ad507c629c2546d3710cca1a645468c8c95270ad42c286f927b219d425984ad057241ac251471d8dde2a4c38e4c8da6e2179c36486c5136132268078c49082a0ca42db850908fa465a572d37915ca0f1c58b4ad592fa2b52642d4e916ea26e2641c1d905691f6e3ed88df0b963db41728e3a98fb17247864c7b8dba1b0a570cae1135e285c1e089d496f314442954023804652da3e5c7cb0e0d29b65f98a6d078a2de2180c6d7060131e614a82490619318663085c90b963c92461c8c31e66172479b4a8f950e2a3a639cde31b5e0dcc6ec45c181b21dca2dec5bd0b823c9a239c15b08e531b678b85cb1f6931ae18f828d05a6213ca074c69924606c40dc85c91b8d319e1fb89d298cb40a4253802b22d1318e9bc89b2883f11f423b841e844308841b24c619f9617347934c5f84920c1a514c3cf1451316e3d483e12006262262cc3c50796268262bc42d232d315636686cf164d314e33d90090afd31460d78f16989f062c21347418dee1d02625cf290b963f42624cffd188f07648074c3793da) (q (ReplayFast.packedGroup 6 0x17aa0efc4d100ea0d5404a81df021640f456a8423064a00d403c8419070d077e04a807506aa14c42148183006907760ee84b303bd028e96484a50e9501d602f801500ea07e4951829f036e0c84612829f22220f1c051845e89c7138c50441f980ea017c00a8a3b0b0a3bbc7e38f1f254605640fc856b0ec237b43a18ff71cf617242ac92270641172695e81470241161600a807500be127c23685599476281c3788a0925461b8418642ed8ab20d9a03ac01502e6134403a8c2505da444458a8285053e0bc42ca8b9d0cf620ec59742ed802a13440518074824b2e745f140ab8f9e2b02051c54b28c6309414f9111078e0bc43e78b8b173901d6268805f002a01d41a080a308da3f1c78f82ed02b207e43b090ff0e86049473d810b0322033c0438095154a02ac6f640a380ea13441c8867502f252842c2810b0322108c04a80a3096a132c23e80fb13c5161685b8ff880eb13448b0817300be005424f8d4d05e201d41768a0713da273c4bd89f513521434366828506621b1c80e42ed9e3e06ac2928e7b046702545414075893e3544a50867505da14c4922852b0b0a10cc9de8931072e08cc03a42ed8cea5284085903d0322509403c80a1012a0bb43cd82d88b0b528429892450a561bbc9de89310bde01d204ec3330139151e7f790548a4b3c7c0d78dec89c727b42d789de89a3017c80744cfa86e1c1a25bc01317c912ce0ee83cd079e28aa236c46d0947128c1e783c71479128e52f83c316d5063625184b307ca063450444b393260f3453c44a3937a0f3456b449f92c6247c0d8c963078e0f3456f408d94c228d41f08a3c80bf005404681b100be127c1f58750893f0bc407181b7256e051c3b580130b2a2d745278bbb165e0f1ca29445fa44e25a4126405f85e245842dd859b2032518c3b5805f0dc20c34009859516ba2eec55883bd878e2e2a009cbbd17522dac59e817700250c3650389ed139e26f450289f514021434366833316ce1754362918285e330bc5f2405f82420bc42ca8b5d17762cbc558805f15ed0bc65de8b6b02ee0ef2126cdbf03463b420d8c08d1ff905c62348b6a829f1a349ba8bd6828f0fb43e4413b8ce617da046c08d189e061c0c1824c811b0bc40b9859b002a0234071845f185e16545ae8b2f07c253ca071ca07141225ec4e78a05105226f2046c17105e2075c0ec81d30b36160c0c481850b6e1be400a8b79011a04ac8cb918f225a0c948c283370d860e4420a92c908861dac36b813b073a06c40d78de6811b2de437c808d207a40e4040807f00f2051c20a92c90656038c8cb918f04c244b41769251221e0c34356895918f6127c491894708e2053c0fe81af0ec6224c6f0414f9d2e3c747888f1911d6053a24fca07141226a43638c3688db281c2a3897a813b0f8404e445f94be2dac142836196d62f945f08b3d0cf620ea178c17105e20d842dd81d903a6256c24684b3085e246c220838f0256295a1b0c58305e205c42958361064e0ca42fc436185a60d84200c1d908290bc60b882f10b76256c24684b30866136484394a1241a0284397937b0a550bc6627858502e20bc419485b70cea50f425943d1878e01da1deca0716d62c145f28abf077e400a178c5850df224fc17881d718d50bc61698215002a076420a837d101e24f44e78a07141226a44c983e30f55087e5b28ab9088a2cda0b8c17103b21c0c623417182e2087c7c082f0873b28244de92e31326201c50142f183b20aba167c1a117c9087e0b8858303b2087c157c3910829087e07a83270bf1077e4d483cb12f5077652f8a0707922c120b8c171099a01e481e8b7882e3313c0b841a197c22f74606861b17ad06361e68b0682e31be40eb85830b0a02540b9859b002a06142db81d303b244b40b089570842463c192828f09462de481c8415063e1a4c36b876b0dde186409d817117fe1f5c3d48bc082e306c44b1413b9e4e3a647919151027505862538528827714ec5bf41218242281204ecbbd06d62ea2046c09d011a0f2c88f409d960a2b7c1e28a2a811b297c1de8b6a81130b3c07b8a1e802b022404e808d056a00541fe81e9256e14c423e84a7093e4b24470846d02c10056044808d002a027409d854b056a2a3c95b8531248a11f4284807924e104ee15a84b902760fec48d413b882a076c95b81b7053e0ad454985312432129c46f408d813a022400a813b02e2103c2dd84b903be077495b8c61186a06dc298808d085220bc60d839d1da6172476a4171813a005439b85bb0276133c26c81618a0a03ec20792b712fa14c4922852b00fe129421986ef0d72198417884b6811b17342e58e3b1dea3e9c06c808d02ae1dca09dc09d03be105495b8161248a14ac35c9270813b022409d809d07fa079a09dc0150b76027404483fd0f92078c26d80ef019a31845948429105e1de42c985970fa22f441f18b60813b022409d81e702760fec1ee82b5011200540f280f118120fb41579297013a1d9c3f6923f0a1200a441a85f90e71027600a829f151e1bfc15a80f11862123406684d709ba063446f82a9034219d4169895b09a21084219828f013a0c94295810d025248c4570867f02e106864c1818f8b2225e209dc089002a16ec09d841503c6136c06480cd09c60e1c217823e827700542dd81e107d60fb409d83fb186a0abc94b8111031e40d441a86ef0a52) (ReplayFast.packedGroup 6 0x66c3618261030a2e1413f820f0c1509869a8851103361be493881e684a3175c41593b30d962eaa002c4110009066e35f84fd0b1d048e5d38be316762af45c783f7142103768c98967117102367e28ac31f8215ac71a400587fe001201fce351f3a3aec7c2800f1ecd00de1b98f6a800b104c06e848301f214242468005006e41fc01f81bd0306061c1d9808d09aa428c0b6860f00ae1bec20586e70dbe4ac488a841b006a1d74091819b0d85023624180f90a121bec8078f7d273a4104046411b824a02ac58a874515ea1dfc038858d0f0220fc2a3408d88161b9c9589115064a0e741678595125900fe37d848301f214240b692a70c3e00fc0f69271028a1ad436b8031077252a47be403fa9c2406424180f90a12070c06684d7244e0c9420d833d02360ee4293864d01a900de06e848301f214242468005201e05b401f81bd02f2023401b400f81b6003a01bc48301f2142424683b3201e06ec0b9840b0dce1b7c88a803709aa1dac10e8fb71ac611b433a93bc843b309414f812501562bd4143866506c20f1c03b82f0806f12e42468f7d273a13d41308b45208248ac1288191012a24fc236803701ae3edc7ce8e351f923aec6f68fc1029a087206bc12501560c4458a403784c23aa47c38ddb122e3dcc7138f7f08ce00dc06b9172811b500c80b9503048e183a044c2e705d63d6a01fc0dd090605b407c8005254e021412a85090972123420586df007e07b404483b3011a49c46a88d631a52313423682e70542030a1d9c64f153213d2046d00f184a0a7c373911515ea049433280ab0cfe02341c1c6df24e102361439113078e0e0c03b8ca50afa2efa044d403202e091c09e403f81ba05b437380f90816120c00292a7010a1424246900f0386034426b84dd27b600fc5fb80890ed6358a044d11501121dac1ce808d215e3bca01fd3db222a309414f812501562bd433283d1083a444c1e3803f07650f4617083d10341107688a8089076702341e382ce8113022491b948904fd037637380dc83732da45dd9001157903a62e48b6a81bb102c06e800517ce03a43a492b115d205b420986df037206f40c384ed006a10743ae903d161106e65f387492562109485d820302da20bc80c94af076a0ecc32686552a0a13ac04281b90337113c48740e9881603a2098cb8b177903a600280dd0dbe03a40de810da92213b423c8ae902f2090ca54860d09e2192c5cd40e98dbe104c00280dd17ce2ba4101816d0ae2021412a810d01d207b493886510cb613c2074c4b9038603443b58fb91ef63ecc7cc8eb508e21a54074804b029a250428040dd833603740c58187081606f400281bb0a96104c36f84c302620c6e2598a04831b16545dd41318df62bf40988aa300c104c63b28add236a2b140ee834902fe063458240dd833606ec0de840b000a104c2608007098611b4150817f0ed638e47e68fd31f1a2b7476080dd04ce11c44a08ba7167604c418d44c39f6e3e745618ebb06e22cea260c005201e152a0cdc40b040600140b6819b217a1d241da8145053a034c0f6434383be2d5c122c5af16a1077e3b694b10b5e2c9a0cdc413000a4a9c205820302da15c4042810d03364a8c2a5419b9f6e2b0c5f18b6907c22cea086c49f08da08a431882d32476149c4ab4073848a0c0a002c6e70b3607042058073090603e48198509020e13640e581c708260012083cffd0e92150c0ef4005890614247fe91150dbe4f6c0028107073a17341674107a7b6445401f808c82070d0c7bd408d873a1dac77681a31bcd00fe3b58d431a82041ca449236800b44547fe83030982518c052830900aa412c236865d0cb20a5420d832509c21b0c08680051cc600fc7768e790336379a01fc03f011a0a9c081407382da1b9c20581c103961b7c09985bb00e61d241da83b3053a21bc32a865f09de23e4261407382661b9c2098203081607040e3859b00e6161424f846d239a13843b582f1002617361e385c98b2a2d722c2c57102da150c042911509c21dac7768585033e149c73c458daab62f7a2c2cf7b020e3ee47d9826b0d2a3ebc5ea4073826616ec0b684130406072c181869109822c64184860f048e41dc03941039b3a37846db81031b5500fe01f8ef0826707047fe403f9f3e3e1c75e8f51007e04ca2b5c4bf171d041e7768f991d6a3ee40838f648ab31b145dc4543925a25242ca887889c345841868a0889a32efc0bb8b6c898752a483b88b28983518c34891a1061112ce5dd859517c11296270858c88bf253c44d82d2884f09d4117438f81021f9a1c6c851051a4b7a1a1cfaf1e9a23046f341dfa4c60ed414e832483734ad44f0925f0be101d624087b480bf047c00ac05f00ea00540dc842718120a7c95b81b6837301d40dc810b06aa08c20dcc07507d6061c298842916a9005603a805f002a06e42138a3b22c2282451d89ed084e27d485e85430d1226f41f286cd0e1e211428684c103be4adc60441dfa48a4a143ae8a0107e626a20dcc07503720d540ef810b0463061c0fcc41b236e00d20efc531236a3ffc295842f08660e341c784c3083608c42208095118906e603a805f002a13448b082f103be07e408592bd07d606e20fcc531216e24f421084290866466450389ed13ea150c4d48a010d9a143434486c70cd607e438783dd030e2d520fcc5d51092211c39a882b0686)))) (q (q (ReplayFast.packedGroup 6 0x3ee1dd82af093d027606e809d16790376801867b0e0e211438b8feb0b2a0ac45119463149d00fe0c5801d02e6166c01f8b5717522eac1e387a907c22c9a01fc189030a062c00e85b70ae215cc0eb81d902e6166c00280dd128a2f8c5b48be109fa1b341e380fb08862af401f872481f72da44a286f90dbe20cc19680ef157a0c0c10780350dbe1bac2678415108a259c38b88e522962f5206ec18b003a16dc2b885730b36156c06e830f01f623cc5b68b6b16a2110c22086f3286e1b345b3866701ae11b451e8849108e4a6c14187f70fbe1a8434f869b0976150207dc0dd003a16dc0b9859b01fa03ec5f28abf0d9a43f407740fd863e221444c894d050a50dc41d88da81f700742db857101ba4b242b9800501ae0f1c333840900ee25342208f811692299206ec511031206140c586f9003a07642cd80050dbe03744798b6d16d613f45b38833108a1c5c17f8adf0722152420a8b850dce0eec436914b16c90376002801d03b21b7c2db86f903ae05cc2cd80dd17ca252436684fd10660cb40778abf060608e45c886df0ae21bac373908b082a21244b38809117241d48c98bdc81df1c94073cfed0b790376002801d03b21b7c0c48185031616dc37c857103ae166c073830300aa13f4419820f01de0cfc1c884150dce0372077c93b0649039e1e386670a22062c0b980d70dd6039c801841514c20f6c5598bd90ed6206a073c6eb200610541ec8b070ed64a3a06bcac1153e50bc51140d38e8e3e72066d3ff007f3fb41d3403b8a962aec3a992b7289d007601d83fd0dce0072018d08524ee1b34593401d8062007401d83eb07da0f74002940b22c200fc06680d31412038c14f91cd0619034e25b8a3b184a02ac09283c7050e19fc333884105e1033624f8121037212dc51d86670e8a309494780aa807f0fd401d403182e6007401d83eb07da001436f83f506c200c429392ad0216524429181910142025450e803f0a4a11b422f864905b100fe10e92bf01ad00c601d83eb003a00c41fa8005007d02365e08be4807f24f425389310a5d00c601d86df03aa0fac086401d806215cc00e403180760fac1f6800509ee120c92488f5247e4454624854b09c200c419081948063152c27081d1294205e4125939507ba12dc2a5855b0dd61b7c1fa8615007e0eac1e38b5716da2c6c6338b50803b1bac01d83eb07da0014018801d289e0f7436f83f5019a11b4951808c819b0b4c49f87c50c26048c06691cd154e2092066c943093e162c046401d80760fac1f683f5003a11b4066401d80760fd40ea83eb000a0074956810b0ae231240c88025012a0b4c07e8bf4803b00ec1fa80d30c623fe408b8005007607541f58571201e064404a801c81a700ec1fa83eb07da127c066cc49011b152c56181b8806300ec1f5805303a2051495b81db1d9e00c4014811502260fd413186df093e163c2a5808c80771b9c01d404d96ae09145b6403b8ae600ec241819b01f6034c002935107ce09b4139900f009a03340f394d903d6060c26b832505360cec10940cd800a4d4430f86fb070501369a8844308821dac071804d03ce53645b98191022e042c46e8a4d036501369c88145256e00a4089804c80771bac01d40c59a8649c201dc57300761bec0698005018a079c0a2811502260ee491886550cbe04f427540c5800a4d4401d857701a6066c4868183030e507c3888ae90ae2110413680851f0209cc20492b10dbe00d420d937d10da1d741ce92ad03ba046c3bd403b8ae6034c0cd800526a200ec0f381e9028a4adc07780cd022615c4026c441010a038c81488dd149a031201dc0d3033600149a8890d283e1c443b58571088209b4042846d04aa09cc2048fb31e2e3d9475a8f4d1f723e6423880e7009a00ec87d40d38336081437580d2840b120c96440d38336001410281e703d2058c0a292b701de0bcc01481130772034c18f92270932038a01bcfa3006e3b02102c19b000a24340f580ef27f60c7c26682f706460bec16f94d908121b7c309893b11de09842a582cf2562470411792ad03ba08147a7877b1e3e3e747e080e708c62252167c19101c611b4085877a84c3066c2048005121a07ac07793fb063e13349a8857701c6220c0b4893c83371b9c375819a83fb07a43ce81ea833700140cd807903fa0324388939103d107f60cd8079000a1b7c16781e703d2098447a81fc859f066c03c8005059e03c449542cf800a403c2a5831b059e1d941348bf91f2d066e002841526a2066c241950b0712079c0f4816309ae137406880cd010a4f6c88a8145256e0e74017825304fe40bc24c4389800a105436f819b2a16403c246890d03d6507c26b84dd27b6001448694d907764d4488a839d07121bec30f83d507a6259c539811b22a90e260b9819126f61dac10e81171ac22fa21b0ca09132626f422289ce8337001436f857303360e240f381fd15d2508c93886fb0ed60d820dcca05174e2f8c09281b883fb152c18d8ad10eca2b6c57e815703fa1d8493892b70e8632dc9268c6e8713066c2b9800526a215c404282550dbe10541678ae928462434a6c83890df60f541d68967099a14821c4c76b032248ac1b0cd5b1ac6346c6b3869502490b3e2a5831b15ba1d941678371121a2b22167cad10eca2b6c0ab83890f3e07f20cdc573000a4d442b880850dbe105437c85770a22) (ReplayFast.packedGroup 6 0x98680780e881f719ec002803101f60916a31900f0b2a087e59781fb149d03ee33d80fb0d8a087c5938ba303f650a4524421f8cf6445459b8b8d07c207ec2d7874f07b23eda0efcb3917a607eca148a5a82bb05ac30c815c82d719ec09886c715be2bc456b8b0103f61a2c515946315cd057633d800502ba518c1ed816b16ae2c9c0fd8a4882d70574a31867b0cce3154378816b16362b7c4e98c010d8e1edc41f883d23aa4a6c8e488090a6a14f47cd836f0c0105ae0ae8691222a03740b594b11672186c59b415d8cf6199c62a814f15be0134303414f81f6445406e40fb8cf6199c62a919503be4a6a018c76b006203145d58b6d17c62b0459f8bdf0daa0ccc143867f28fa08ec02187ad163e20241ec83451f6d031662a80c516d2053c55e40c5831a31543b59083108a1c5c8a58667144601dc2ca8b65225a2d72018c76b018a199c018944516d900c63338c55031a00c48ca88450d8e3fac56f8a7922762b5a055c0ab01f60e4424f815d17c62f845b481b996762c0c36394b082bb0e4424f868f02ba2f945b58b3d18aa19ec56c83e124124ff414087970e2905761c8849f07320df4002815d17562db459f83af160e1b543638905107a1e441898351042a04740dc8bd90c5242842f985f5231e103c3b741b98f221a3c020874114c2142c18f9463051a47642968305018e463c03a93da82bb0e440dc862902ba4284a31918f257d06e61c8849f01ba19ec62a8667232a4a6c1a180d1082207f207dc0ab0d1e1b5c46680050372128c18f828d23b203ec18280c70dde080412387f08373001413681b917c62f845b48b3b17aa1b14a5841b9800a09b4055868f0dae1bbc30c821f02d606e45d5421f97ca2dac59e867b07c207ec009903714bd06e600286d70dde186413680ab0d1e1bc40b58b6d17fe2cfc5ec833308421b542ea86c5229620f4415850b0a5105ae3338c550cf604c436280dd16ca2cdc1f0883103f62bbc41b874f061e47641ec8415018206f47fe41318cf63154333919529ce4a6c1a1883f0fee008434b830f09ee508a06ec6c70d8a2bfa062c49f201e06e2055c16b01560e4424f83990ed61b5c2ed80dd0822101406281e681bb127c0b9919b043d02ae3b586d7000a02ac1dd84a3093e1bbc396930901ae2f94009808d02e608ba06bc3c711e616543058b5c81570014136821f02e61dac36b86ef045e06e406b80ab026212dc2688a8702360374612422f8dae176ca05858b1066194c180935f2311087e3b5808d043e2db45f18bd9167e199c3628333217e0a1c560421f98aa063410f866b045d05ae5d38ba917562d5c1de8aac81bb037403b9110826306e4055813101d102ae55f8ac10156046a098c16b09a205dc098416b85e21b341f1948f02d5035e2a580d7048a2db206bc54b01ae13440bb811b1779035e2a580d704c2400c5df426d8dae4a0a130c0d70aea152c60f9003048b046c5b5422f8d8a4652083d2b7020d084e0f184db03cd05ae801816b0e89041e9138498807f40641f594af03b9007689d8b3e800b156c00e803f000a15cc1098a07141227b436688790b3628145b38847108a1f7c38b8ffd0b7627d4286848d0a82043421a8a0122960eec23683eb020d08761f594ae8427001401f801d2032166c50489ed140e28145b388450e2e273c23589a91ffa081637084e083b71b54199882a800b001401f8ffd05e107567fe85ba83a31bec51341b38d9a1b2c5d2419b87c62eb4416414f97de484a09ec6b524e1044e42285950e2e044a08dc1b902361a7436683f116ae0f8c556411b8372063433385950ab24a6a002c03f003a166c002811b07d64064a5781dd1ffa16ec09e814f174e2ea45938aad15e206561f286c723a9053e0c686f30d9a04945f08bbd167a2afc5828a5f0a1a0f94197828306221c3482c8847047208ec0aa814f17b9063633d91e6824b04944228717031a051e482859515ed04965b383590e19046e00e859b024a16ec08d83dd07da12dc2e483c701b9046e00e81250b7615c42b9803f0b360014a1a811b027a03a406ec1b901ba05dc5de8b8b156104f6a1a8573028e1a4444280d106121b7c32e865924e103760dc80fd0d9a0372092c03f1ff9048e4228feb034a51f208dc46d088203ea06bc0d7157900fe01f89ed003a0764502811b0316060c0c389f50a1a282433d86cd10f205cc2cd855b0ae61c1c31d8847108a20dc3ef87ef0a8215fc21a8489021a0c945008a0729964ac208dc03f13da00740eb81d902e6166c00285730ae2273c43c8a09140e2d9c33388451fd61c5c1588a9b12f626a422083d901f605fc62d40d7957e027606b8aac807f00fc259803f05e200742cd8173007e03f433d800503b215cc2b885bb013a156c091811b07761b3438388470fbe04944a48bbd16d614340c1818706aa150421a8324824b0f3c2ca892d0882293a08dc01d0b3605cc01f800503b215cc2b885bb013a156c08d4123803a166c0b9803f000a07642b985710b7602742ad811b07761bac20a411b81fa45842a186cd0cf61c1c4238845091a1f7c38b810d01822ef45b58bd70a1a060c0c38541167a10d41f98325160a0f4c1aa4113a2962ee2086c433092d0276178809d0736043423683c712921102086c0fd0d9a150c22180dda006037455f409d81fa1b341cd80fb013903f65cc85951751)) (q (ReplayFast.packedGroup 6 0x4c018803f053e081201fcffd002600fc1dd81730062281c50489ed140a03045b388490e6a0d8433a828d28520c7c81b82d514024b8c99c40c587da05fa060c01302e6138ca318360807f004c4e7803f140902ae1f180cc807f004c5038a090cce01dc4c980310026281c50494632852138c50086c5186d00c60098a07141227b436689a90d8e02ac018803f203225ec33780c1053e537450240c18026281c4d480ab006200fc80c897b0cde1b1c50489ed0d9a502c0604031802600c407140c189c6059c4ef40ab8026281c4d48a0913da05cc055818b13ea03044bd8c291fdd030600980ab030e001443c8a70815705cc0098a0713521b1c4e781b1066200c4602897a8063004c5038a050cce004c50489ed140e26a40d886c70d9a2814090867b28c6138c94d40138062004c53b82f0813b144c8db4031802600c4949800507d60f4c8ce83550e920a742a181f88063027407e809d096600c404e80ab03ba004c33d83ef18aa1bcc0608b3d160a44445de87070a1a21141f987ef17ae10cc08791150bda302c76c94e1100a05cc9c28b90818319ec33380c10e0e1e140a340c18cf6166c2a587450f12151c246907f107e42ec187937e815731540ee86f3096602ac59e8b05157e2ef452f90a907ca0c442868669108a2bbc1f98619222a2f5a055c18d024a16ac3a287cf032a2cba04eca77002501360c588388063004c018803b87d6469a018c0130df600141f583d523ba1ad435f86c10a56456403582010029007621e81fe80270014018801317ca2db41e3803b17be0fb45f18be50cce0f74560928f003a2c1c5ec8b3f158244ec02187ad284e2c7a01dc3ed17ca2f8c3338b6d078e0f74560928f160e00740558bd8803b452c41b90110039004e018801316d616546248b5c802700c41ee8005009a0274251849f07da035c046801302e61b5c1c8803b045e1bba04ec03107ba01345f08ba90d9a42144228feb07da2afc89d8b3c809b0f1c01883ed000a0312018c031000a01345b68be50dee0f1c04e8b3f0666030489682f081832f7c5d5858d17b21b148a5883f107a202412888430a1a2e4c2db8bbe813b01345b68be5078e2f8c33386f705c22eac4a68031000a1b5c06080ab17b21754362914b107e20dc3fb9011167e0ccc36a913b013a1c9c560850d26762efc41983391ffa06240fc40c18dae01345b68be5078e2f8c3338bab006200145838331120a20fc41e88370fee1e44808809d167e0114560933b01822f6431490a104da0df42078313042a17d42f9876f231d03065838be516da2cfc36a83c7120a20f419886d70dee25340aa850b0a1a2efc37c88fb0ace3ff204ecb6d0c7a19f41d48b930b6e1342026c0310b360014026809d16d22d5c5b589d316ce212442288090e2e0bfc56f8b1b0182128c0688b652852473454880dd8c32201a068d289296a2a44a318b5081832dac8a58baf01d1027602680310b36001404e8be114220f1c8678595108a2eec38b914b225a2f5204ec04d036600c42cd867b0e0e21147f5809d17522f740608b3d07c250c40098a5f0b6e2e4434586190c3651ea060c04d006202745ee8ba90366166c33d870710921fdc4048735093e2c143d8833101822f5c0688619167a0f849048013074619042db92bf1722463c21e87e51f6210247c440d18b361c1c4228feb1092202434585ff172208e42db921b177a0a040bd40c18c3652d4332874d0d322e4452f830f01a2518204ec1b30b3619ec38388450e2e001433383c70b2a4a6c04e80c101ba1b8410f40dd800a44b2060c8450e2e0f1c8a58feb02262cdc1f0945e813b051c89680dc809b00c42cd80050bb600ec5b48b5711e62dac5b388450e2e0bfc56f80ab16ca452c1dd8595002a04cc5ae403b800a00ec5f08b3b078e52c436386c5160602ac5ea403b98aa166c002867b0e0e21147f5804d015600ec59e83e1066650c40098a5f206e02340918abe807731542cd867b0e0e0f1c04e803a81570e44136409d878e211438b914b166e044c40c90370e9d013662a859b0cf61c1c42287171fd6127c0268b3d07c2004c1d1903708d1013617f914b23362bfa01dc59b0cce046c03b85b7013900c6055803b072200c45b68be501f62c1a018c03b0722127c055803117522f845b58b3d17ba1ec433d83e1241207ec060864114be0fe45c887e5063e3e32018c03b18aa0e4424f80ab000a00c40609437026201345b48adf0cce181a098c1b902d618640a740c1872e03443ad840d03f900ee055803b093e03045b683c717c9030625180c117522f845b58b3d17ba53a4424880901ae518ca148b91296a2f5a06bc1a127563032060c3c716d22d5c4e980c128c650a45a886e316c903061dd8a472612035a01dc0ab00762ea45f28be116d62cf45ee86d50cf60f84199920903f6484c3208a5f157e0c7ca3183f917221f947c6403b8076307c06040fb97c62f7c2eb8667167e2eac36a86c70fd61434060d00f177d00ee00280ab006200ec5b48b3b142252c434086c70d8a07ec5818bd52852297201dc005015600c40ae80fb0c32098400280ab006204c436286a30cf6077c122867b0cce315414d83e110624824a7493fd15de20dc140884520f60c3c7f585ff237208e40b98305254e4a8c01d865301820804086429b964e1a2c59040fb81560014018815d01f6) (q (ReplayFast.packedGroup 6 0xc42cb8c170b260914485834f14a900c6018859511ae2f82075c2c70015016e00585690016016c0ce81b70db24af428787710aaa14a423a80eb0016143c2948433084216e4576859b236e1b6420a86ef07ba0fb41f581e10c32408c08981110fa1044e24f8bff216621140898feb02e103ae1fd8397073203ac0f1405b801615a41fa8405033a002c16392bd29f6016c0f1419d8462002c0ce82c68463002c1188233058d08c600586d9012a1bec0c183d5099a01e49f69159058d067681c823307d610520b7c19d1d99048648a867502de0b5c45584b08147048411880a2851315bc2b6808484c318ac52141fd830607f2128c8f71d2905660ac910480b71b64377850f0aaa11ec9139221057e4014166810f00b6499c182865108ad091e913831f244108de1a68e65068e39ca0cec19d1ca10836103820c845f15a428786d90e4207f60c381be82eb186c484416b982e12ca0afcf15034e37920aec095076206420a3c04f009238b2098cfc70a763aea08dc15f24e103060b29158802b41ec31b88748017001400a800b0b2e2bca005c01501a22c4c00a80d10016001457580c1162e422c2c98afb0df221243fb88cf0a223ff40c284fd0e72046c58786d7233620cc0ae8b0a8237422c42488090d1652d430c91151615030646783eb0b261fa457d40158236005406080d116b20efc198800b17062484492800522ba2ecc27c814722be2ec48608849108a1f4c3fb8feb165a1a1c07183e1241218d41d2864105160a2434d8175098a131c21d80db0261051e3438331077e038c5578bb3165a051c2c98b9e828f514c81b8a4a81c70f8c39d947c8183005408d800b000a165c0a3896102d607f48cd80c107da305434786d70d0e16945ba84f910921f4c3fb8593126624dc0718bc529061a6c1598619061e08dc52a40c18b4a1b3406087d083fb164c5b04147800a046c00a859703fa002c11783bf0662091c7fe81731742051a123c00b000a08bc1df833116ea13e44228feb048e3ff40b9814707520f8432091ad168d091e0028b75108a3fac42487f70fa613e42d2822f077e0cc434385db0dae20cc7fe8173030a06241d486390c82520c2628619086a256430a4237a326476421a80b9099108be5bb800516ea212411789d30d16186488a8b5a845f14443fb80050df2176c36b86c31ffa466c0c2873916e205760ae8665291507f60058005023600542cb8b53172a0efc1988b75108a3fac7fe8173074a0f845924015800a08bc00281b3001603445cb896b02362b94170800517e613e428881fd17e210f4624900f1ffa095c0c2818903a6070439c845b046e0f6c00a8fbd1e324ab49ae895e846f25ac19285110e723ff42488bf30df20b8433a828f0cc21a4c18f830300e6100c4ac8b4f021e174c41993570c6649243ee891883fb002c002811b01a2144437c8ae505c21b5c4198c49201e3ff48cd818503a61ce45f58b4f270e0cfc0ae820f0c3207f41ed8e9d14dd07f67fe8bf323362fac3328173172e2dec198903715a65064a4287ac82bb23ec19f8455041e185208dc00b000a046c0ae80d1170e0fac0c5892703f9057600280d102ba29dc128816b82d6305c27c868b235a186430d848b048d05ae2c98bc882bb034453b85bb04a200140b58c172116466c42487f70f021a1c36b85a507d613e454386970d361864187859314aa2f140ae8217052e1a3c11b919302aa3d5406384770a1105ae84588490fee1a1c2ed85a507d60f548f991ab06aa1d240c3859312722f3446984f901c61a6c187885302d60c9449f860d156a111c9248c1084a329dc57641fd89423fea08dc00514ee06ca068c5970009028e1e38a2880170014a488b87292207f40688005182e0014122800516ea211438b825105fe164c4228feb14aa24e408d800b20fe10240514251982e09145ba88450e2e21243fb878105fe164c0aeca550792295455a86fd00e20572123d115178903460fe9491000a305c00280d1048b165c2c98afa81a300145ba88450e2e518c12286cd05fe164c0684245a8c60f541f590190e92061c60b86fb0cea0a44820873107aa0d542c982450b2e2bea122c5930d9a169438388450e2e212440482ff156a2f245998939047652cc19240c385ca030a090c23102422b8a118c3c9077e0f34520411b96c250c459940d181a22d82051c3ed091a42f483f81f722f20c6419186c111a63f84227811b01461eba0b3c16705a20f34518422f8b2e2eda10fc62f0861081629b853f1d7107fe1f5804c83fb0014a4881b283bf19942f441b9956e2f2c11d8b348367165c2c98bd08363143462941ad80fe05120d5d18f095a124c824807d205106860d081af033236d20d0cecd034636ea0cace53035606bc6cd418da6de065c0d68db482f71a3c9ed416b8dae1a3c99d885282cf2c5c1e48a6e82bb468c5e241558d1e0c220a7c52b25d207e20a3d2ef28ad04ce2eb8bc6826344ac05e4125852a317a091d0f9184504861df83c3145d046e34684490c564f6a07ec2470c5a4dca07dc0b9025e07b2074cfc11f7e14e475b40e38cca466c5e240d7845a5422068cafb0eaa2ad2066c3c70cce421403b88450e2e288a060c3bf033500fe33a82c880632eec5588af7149e1dfc5dc40138d1a4dca002c013006200fc002887907d60f4c10e92b10e9208c201fc01301c6) (ReplayFast.packedGroup 6 0x23e84190a70d9e2702045c22f1be9020633d868713c901962d581b080c71a24071404f8736048a024c4a51071011e05a828e80230204008403d8d1e0492012c68f01f9006e53281b68023020c445400d8cde04da004c50f08a1000e4e9897f078a284a000c06500020024034802500de000c21086590c8e102c209808b01aa085481540098002047c0b6806501f2120c042855b09ee07bc00486570d7a176c08c841305c2003413592790e6215a4002829f002100360328001023e104c0a3816d001a191c07c800308421ac432c86bf0d6e0d9416a8a390269003620580018012000c01e86bf0bb2177c08f80490002051c373804f00a6011c02a805700360a6c006846100c60d94878950f054241bc8c38c1880c700240248001028e047c373804f00aa003402b8461000600f4023805300360a6c38f874300c601ac07f406380ae015402986bf0bb2176c45b8369268622f446488cb012249fc69f8d53020231c2027c001028e1afc024804f06ca17642ef90f1011d013e08f813502d2000403283e704aa0004999811f0dce051c95e829b009d0036006826904ba33f2006cd3f04b63442000c049023e002400184210c9e196435f85db0bba5494586848301ee051c031836706ca05a410a86e70ad204a4a5480ed011602141358307000208c4aa789968003000c2109525161a03dc08f80490d7e051c031836702d2120c1b2821500121b9c045808504aa04a407685690bb61774a54800d08c200f400090c3256e0a6a045c0090c9e19642ec85db22ca21f444788671102217c36287ff110d018e0a3800308422c3408f80090c9e195c35b85d90bb6177c2ee86e7041604d498b808b046a064c95e856900360a6c16d94a91a6a32ac6458d0700c6334a045c00308422c3409a811f02d2549407b80490c8e1ac432c86b705aa28e2027c01b0006176c2ee856905b652a46bc93070bc50126204811f0dd604d40018421161a022c0248065090629d425c8569057a013a045c5d90bbe0b340f8404f8012047c3738005053e0b8427b85db0bba52a42ad800308421764027808b0571013e00184210bb2013ca86887a8117047c2ed85dd29521b9c23086eb00124adc000829b01150af60018421161a141c32790cd10ca147215cccd3261a4da450586cd09e507c61b18234828f1bac08f408b800600f48614049857a339c12f8ce8801b013c0248c448013000c210864f0cae1afc32385db0bba047c2ad800903de003403284f700163fe420983ff05c224bc25a8569025252a400280ed123a13d4398859b002317443fc8fdf0f95003620580098006108432b8647096a002409a800d25a20b0409a8009023e003456392ad09fe006c34282a125a2015400186bf0bb61774a5486eb0dce0a6c1b2846106be1ee416d82c30f16311468380af1a3d00365be895c8013000c004811f026a01942b485db0bba52a400180f7001a4ab456392d10d0a13fc04c949922ea0d0402a82a107ae006c14d82b904660b6c6248cd3188a33c468f80111aad003608f86e70dd604d40b48065090615a42ed85dd2952002c1b1812901da00141a08461219a03dc327865908120f641fa9539286a0c2412a85030116051c00681f118563334167c2e70fa1051e0f980db1855003600185e3001a051a15cc2b905790b2687b812322190afe2d285a712010af66738d128573097c12c8ce4856f1a4431242b3952a32640d28cca85370a6c662814d18e90a6e0a5815718fd05268f8814881b3106c295401181b20b9c00841178d76045ca1242958d6a2c8a0c6c18d26d906d678983731df906a64af8e59036a370a0c9c2bd109e416a0b7c19302de065c0d48e4883273c1c73681931dc10a3e33a850727350a2e32e82d8849b114c2b2400f9a3631046988d03001e321a120c2412029091e4178187006908be74181a71e51060e0c1822f26b107860f084bd1d6a0dcc7b24245871e04b2118ca691981086e17187d083fb37cc7c582a71ea500c60188cc283c312f41b8836f1d4106765c4859f156216b45604171a57a1dc20afce431cd20dd4739415d82be39d20a7c50f0aa9044e7e48f4f1f7604e43ba40eb86de3a9a018cc77185a331c0078cbe804f43dc0918c2321522a5a005c02721c6002a013c0eb00164af408980310822080c0758165025a009c005850f257a1b642b485290aaa1bbc130905c82434a9c41783b5089a3df2054c55100ae119202dc4af0846255a018c00b0062016c090814f022215a407b92bd02ba154405481e482bb03dc95e85b920660e3c096851b056d053e95e814f07ea078c10988f4829f4af40a780f1015243bc1c78509025a11f428d8528829f4af41fa81e28243002c2b4803100b6086c24c41138b721dc202dc031001603ac95e903d0ee216e41c74031801600c402d8113022206dc95e83fd03c653ec1234113801615a4018840f00b6002c089893d257a40f4085850f0db2208c377852903fa4b3ca5088d52279044e01883fd00b6002c7c080950572044c163810b04660d540a741138d82146c0ae405b881200c6005805b006224f495e8111207210043b8411192d2276c1264031801615a4202800b0a1e14a4210800301d64af436c855521ba1dc42dc905d0582047402d86ef04da186481186030c5a494446a90510d860cb491281210f4a06841dd83f5060a))))) (q (q (q (ReplayFast.packedGroup 6 0x35637d86d90a1e0c342b482c7231a0fcc0f880d5257a45ec219842f00fe093431993d8829f406c0df81b514060fac5038a09234e26a48ee86c10d6a26f419786c70df627d40998235045e27b418093af0ad20b1c27292bd029d06fe0da83eb23ba0cf41ea92b1200a0a6c349817f03ae073c3b88004836b0fac8d391dd067a1b0435a83d5256206d433a86fb052241048cd920d016a02cc1d98359037e0e1a206c6870b4e131a18ec67b0cfa2e5a146c31d051a19d446282d5016a08a40374401a31a41740a743fb939a52444e4425d8ce209721fcc9f313de19ec4e583fb07f227c44bb881913710fee4d289cb13e21d5c4dc40ed8e9203b217bc38305ee20721fcc03b13e20f644e589ed137253a44228feb066616444f58ffd201e31240b981d70b7a05fc180422da36608b4555842d20da0bbe32e82ee85ef1bd424582f687e7145419e812284bb123412e43f1801627ea1f7cab10622293a1f3c4f90d96169c5ed43df952e0c042cb8a90826714342d5813286c302cc19540e781ce0d8215fc3d705ce0afa1ebc68d255d0f461448250879b2e745e7859d17690386005829e81bf037c78780e11b910d8634494bc80a301441b0422180a20882177c05105dd02fe02880be8633014418c42e780a20b9a076c05101d90bb602882ec81b3014406c426180a20982144c0510511016e028805a8793014438243bf80a22212086c051021901260288048877b01442b041f980a207e21d9c05118390e56028839480bf014402f431d80a20c72131c05104c50c9602883248537014414d43b180a221521d7c051114900fe028803e875b01441f343ab80a218721d3c0510c150e8e02885b2873b01442fc439b80a2159a1c7c0510a910cfe02885188657014426542c180a2431215fc05109290946028847e847f014422e41f780a2110a0eac051088106d6028843e81fb014421c40eb80a210da045c05108450216028841a806b014401a406f80a20212036c051047d01ae03588ff036901ae1288e9880d3022c0ae837101d5015e02b8fd10b9e3f3202bc5c529a9015643489c480a719a419f4051858200140ea800b00a2014c0ea859711d101460288057071e01a427682c1057e24a42d1891280a7014402b838f00d213b40ea80530b2e2442029c06b00d20e3c02a805309f20e4407e406b83aa01bc4b2406983aa002c160805500d60cd41ce806903ee50042dd406983aa002c0358c3b00da01a419583eb03aa002c157806a87330e44005406b80d60e6c160800518920e62035c39d03aa002c160800500d60e442cb83a2873b075416080050b2e0ffc20882c1000a0e742db83a3871e015402988e912ca244427c8902873b0b041cc800487370754037c2c101a101ae035806900a2014c036806f03c64d442db8768871f01a4037850903aa0e3c4a48593292224e21c7c06900de14240ea8597000a16e41c7439983aa164c49c42af87a60aba1cbc06106cd0e3e02b80530ad2154215fc2bf00090e3633d8a8a862716945ba831285ff1994a4042b7861e0ada0eac88f03aa0bfc435818b10e6164443c42ff85fe07540b98891110e19ec02888670eae2064222886310b2217c1ec817e85ff07540b9838d1121075644888870cf6199c035806900da01bc43386cf03aa0fac10e9019254e218442c859b0d8e53d20eac86710d60e3c44888870cf620643ab94e910b2218c424880905820e5c44081d528c60bfc94486e110f90e5e160805700aa1b5c30b86530d1a23421c7c05100a607941ff92a6871b0fac1f6886b05fe111443343898cde01dc17f43838cfa51e21bac7c103cd0d862a48122844300ac2a4839504410bbe14982e7026a098a07dc33307be0a1c38d879905de03ec1bd435f86661b3c077435988ee4922134c26504d21a62052c09701490d461e9833514a10d3e1ad8122869b0d04005434785a624fc4a1838c868b06c49e04343934226cc222899e867f0a0c18886828647271450d89f113ce0fdc50943218ad2529a11ec80b25721bba05ed1070e5208f405e42078806081c83393da81fb3b1c7d483731edd028e05180fc82930524413431b8db2091a18cc5170c3a4232189d0cf14210c3636c81928603266c17fc2ff252a264217fc2ff13160c044c383c113350c064cd8ffd201e12444cc8667133a262c4c494e910920e443fb8511133a266433d82ff0776264c0ec94910232263420a84f90aad0bfe4ce898b132a266ca588988840b0cdc10242fb8cde1c0217bc67d10250bce245806485e31ae429542e78526310a07ec0fd0b610b86170899d0fc22762170c101136a0f8c4c4420584460d92098d2b706cd045ea028acc81d303a41028130803b1b4400e40018002045a09ec0010279030600080c08237000408d41d18002074216dc00118f50b5e000896685a3000493842c380024ef215ec00112950ae6000893485370004429428f8002231a12fc00128490976000831880c30004030424780024f1211ac001214508c600088a8845f0004936420b8002437a00bc001002d07c6000875c812f000404b41b1800248aa0c9c0012539051e0009236826f0004419413580024142092c0012015048e00086c2823f069c6f8410187c21df207fc3d3236903f662c8973078225ba076d2b1048d038e12c825f1e79035600086fb0eba4562048c271131d) (ReplayFast.packedGroup 6 0x298c0d4409d953a172c0fe4003804e04347fe8173201e166c248814f01b209540018a77013a283c4e8822f137d027633486f904fa0c3412885870cf609cc04e89c484fb19a4196827d143627643628bfa84fb0cb413989b5050a0ea486a80ad109a2dd41fc42738cf61b3ca29809d13ad000e3348ffd02e6403c2cd827314ee54f4051815f21622124422873510121fdc7f58003026e07240a087928007028c0af86cf072219ec0868ffd0d6a1b6436b906d1ff20fe40018215209604a430d88430bfa4a2417f80cf00424cc44f38435060213dc15b4273821a29dc1d0425581b2009c53b83bb0cd2053c0138ffd02e6124408683db04a202b41fc8b75108a3fac38b8b6f026e1b5c12a822f0562271212ac3fb13ae274c1bf89d084a3286c50789c713b21b141998bfa81b3009ca488ffd0316275450c8081142e20644e1409d8cda30fa013c97913f619a401389dd13fe27f40a78b41013a27dc1bf89f90dae03641dd83c50796273403b85e106a207c40e883550722539441a40d993fa1b1433e929b0d9e26ea04ed19b222a27e430c83e6804f27fc0df89fb12f219ec4fe814f01b22dd404e89eb04321dc406a82c70ad21b6422989cd257a4634013800d0282005a06cc9f712f227f4362867b1092211438b8fef229601dc1dd82f5078a072452886190c36412c00989f8813b166c4fd90b11375021604e8675233e021414982e702520362042c675233e0b5416c8229016602d4042839c80ef26c42b19491136229dc4d189af029e13e44d985a70cce268403b80a304a226ac12a8301206e26b48d183e684ab199c4d983e32346008a128c9a313660dfc4d6903706023ff40b9834280ef26cc333868700ee0c0412889ad206e25bc40c899e84a326cc333837f07ce468c4d5424d8b22053a086c491021a15cc896423797023a4a11ac71d1fd108c67b58f8d05ca38e2110c2c91845057e0a8815e83b71bdc0ed4033806608820b3c167085508be1f08608845b02342af40a58462029210dc03307ad081e135820683a3148c0e8413d891e42d203ec6bb0279004603e801082270b4c089410385a6040a104c0f718c9073616b8954824316e409041a98ae215cc037419596120c920afc9b5138a0f144b84153936a267c1e089c482a305441e394c282a328cc1e78b1c825b1f341e187c681d3057c0748e6b06e63912074c37106de3902064c2370695023604683c7078629aa046ca3f079e2dda043c7a30ab9019e24387b48063022c9f0402b86720d92013c6fb0056028c1ed80270d721abc32484b905e214a495e8031292a0594652812d005e00a49d8939b1826068c128822f07f241dc26d80e880631ae4357805f0b72154a015c0270d761ae4357865d0ca206fc1c886ef259a544c294839d00ea09ec13b836508160fd4182802b0062021c03385cb199d021e2e58cc280cf1be437d85cb0ef21f441718cbe8063194432e83050df21bec6928d0d1abe086c3bc402b8df21bec0a7876b1a36333c0b5819907de165404640278ad203242ad86f90d76197432886490df606fc24684b9041213dc282822d02a2054c0b484b500de489c9ae902900ce0e4c27a80870b3600140158365209609cc95b8307032a00c42e881cd0ff2003c7ef87790b2e009a0cac6f9152a01540ca85c11866309c1b98c38832b055c0a58c80805705a40378067205200a40158393244e19441b186e708120fd413f891d04a5054e0a886b90a5d054611682090a0a032437c86fb037e1234253852702a2136c0a983db014603846a84153841212340df80c90a0a08b4253852702a2136c35c90b5000a540c1a081530df21aec37383b71ff2102c1fa8c2111b2225c8a98af5162a0f3444e861b06222b320a9c6f9053e31bc37386eb1b12054c69e41518ca212e427a822f06822ff435d8573072a01bc1b4836704aa09f446e904b117e102c1fa88bb02a206a444b849911b2065423381d30fb24b144a9806a82a322ec32e8651060e2a841808151115e3172117c6fb07b6028c0058c13243230f2116c2090a0a03243288649091a02ec8199077205a40a425a420981921924104847920ee11648fa93f6841319242fd87f28193194417e86510c9215a4283848d0192137c27741dd890a141c03741bf8ce210cc76c9115091a12d486380f720521214a9c802b0ae64d3c0958530836b082415d94e4814f029ca358c50829f00140df8a09137a1b3c0ee814f139e281433d883b0c7e0ccca748847140e1bc4333828107c2182423681b510921fdc1dd8aab14021b14415850b0db20eac05641bf941226f436781dd029e273c502867b107618fc19994e9108e281c378866705020f84304846d036a21243fb83bb15562804362882b0a1606fc180831f13ea0dac33a88c513da2b2c05a856904520e720eec9bd037e0c045028a090cf606d40a789cf140e20644bd81dd285228020eeca051412053c4e794e9108a1c5c42388490d9e0ccc0b9867b140e1bc42ea86c5229620ac1cf850b0af2505ca5d89f4837f053c4e78a07140a199c504807708da0eec143867b036a1bc400289bd29d2111436c8391109205cc18c87f713ea08b4500857b282d06d650389a90d8e053c24f89cf141252c44de414f829e25ec37d80050db2143c1868569058e0fcc8c681f1065a04748bd843313520774377875f1401)) (q (ReplayFast.packedGroup 6 0xcdc0a08097004e034c09c408d853e053c0468d631a7a324c1b88054811b194414f84f703de40cc308814f028617443fc8fdf062600ce4538a1a801f0ffc20581650016004400285270826148c2ad81ef0822024c241812903521b7c3738033075e542c0e8808b09d2025c046826b057a500c18b92270192003a046c4f7001600141b2827f0d76034c32284b50ede291c30884d3020602341e68112820704b40648102825b04b4a9e81510d9e13ca069d1a1028e13645b940978cea08a414682d504fe071c15f94888127102c00580110a4e148c257818501260d7404b94c10166088c24794e30069025e2579029092612b432480d28127102c20985230a4e12bc0c28ffb150a23f49b2841100160044002906d06ca40ac35d802d0166024c04b8b730612166c2b882c508b2305c100953d02a21b3c86088490b2e1f440ff822100a508062cb8593036607fc5b08115166507fe2c98a5483c32fcc5ca8acf07ee2d2a0eec6b50dbe0a3a0e3c6490cba0b520e2c0d9029d070e5bb8333169506ee74c81a71b5906e62c083aa81fb10140dc404981fa538402483b90936127419e80348373104437590e300bd068e7408e830b8a395a0b4c16502d105de0bb8c990346301a0d2ccb3033233720ceccaf033233620bbc19902ed060666a84bf185905de0d78c0282ab28d451b859712e1050e5c38871162104e609c81431bba0a946e7414385560aa47a141399e9a3dec1538de68263169408a412f89f6188434b41258d6a1b941b3412182c60b4205ec0bd04e5047e36b821a823713e4011411587c2475c7f687fa820b041499b40fb87d20f540bf40e788260492070cf23023e39fa06dc48501f201ba044c0890461034e36f80af8dd60e5a041c0110ee216e436c841100220804101856908020984377404d87860782008c40b015e020c0e181c508260044181804d0376071c06982e103fe04845a040d38376002c10e81c3038a104c0088303009a1dac064c597044102be04181c3038a104c008804d0376071c205841101120c0c180800b043a02241ef8301001602bc061c6d9063102be04480af07c22adc0bb8edf06de3baa057ca8102ee02bc70840bd981e3b6c1758e0c815f3b7c7728eef04b202ba041c201028a020c00581c3038a104c0088303009a102c3a482e081070804205841100f900462058010807b1944a194011807a00443e2804d038a06ec0e384130402080c0418253049609bc05e82e1001600ac83680c8817b0ed43a48655053a147c0a240838f8a0834a7082d3113d00f600881c70402080c01e918b21321ed410791bd11464a7a01ec0110376071c1008203007a020c129802f02360512041c083028a01f407081150b11020e36b814323ca03240c0800b168100f620b90d1237a112c2b682408023071c1008203002201bc20b826b026207140e1817f03764e0c02681c7082608040a2807d005204549d8800b07f2001405e813901c216942d18082802307140e1817f082606ec9c181c70402080c208803d0016052495e814f0186004407083f9028a16942d181150107483c4f44011810600443ad917d28922d02008c1550cba0042061d2b50146034a05eca6d130900f603e814301790046961868f007a1b6c225820b002208fc2a740bd823601f2026c411009a002c2058201018601f2057c0db017a0f0c3c380ae8187070c0e2841301ce102c0dd804d038e07bc36c800b06320c0c10e812f01f6069476e8ef31d1e3b8c6078e0f033a09941ef84b90786030a0d2c00b043a0c640d280fb86063edc7768e311f323dec7b282e504ca0f7c0ce8177097242940dc8a8101861cc40fd40e781ce050c0e382010406046a073c04d0016102c100807c811f039c0ee90b8809b102c0e281c30376071c2098411009a03ec10c92b705da023a10cd08d0a2e023c32f865307560c243e2906c81f7013420881c70402080c07d81318286046e36c8219115a09c420340c98e5a22b2047c149257a023c064817f0f8903ee208840b038a071c100829f1f463edc07d814900fb01f409840fb86820d2495e8e82811f052495e92b5019101360a7840b038a070c0dd81c708260c0c1808231009a2d0414f90a502420c0408d85a10e62023c4e689f913762134365823b01f5046e8b089d9143628644ff8a15138e0a1c333867f0bae1b4c11d8edd01f615f4321404d838e06ec0e2814f0386104c181830104621be402690e307f216942d189e9241e1acc08d40a58d220292149c9bf1686165c59b429189ee01642e385c31cb902260448e2505c638aa13cc2790e4505a60b4805e851f1abc186805e850316e410c4149801601da00cc149069a006213ec6ef0dae263a105c299051e082c1844273981e3b8a092c291024a0ffc1da412584e60ffc8d586fb066a1ad4092833b067a02540ca425b84ca096c7ad427385222312104c4a9041109561d3837480af015c79394fd1e5109461f6831f02fe06f420a41fd83ee10520c2d4950216139c04a81c1234e29f2073d115086619c485c84b5090a4922013c027000503662c88002804f09344c14003800626040018027130a52444ba8491015a25dc84588490fee20247fe818b12e6403c0eb8185031231240a7810d0e9e05cc2cd8665296a520c1c1897f0c320c3c36b8137065a039c180926902f6009496181f9231e) (q (ReplayFast.packedGroup 6 0xffc0338005038206f404684130606022201bc00f0016080c1ff8067000a104ca018037038206f404680898b261f44588859703661cf40444037801e002c10183ff0022019c2099403082203fc00280a3039602f42c98b110b2e06cc39e8221006e2cca05ec00f000a028c0e5800b016f104420582ec8147002c10183ff0022019c2099403082207b42db85930fa2165c05e8b33033e03a2033c41102da019c051820704d6183a051c40b06d902367fe81c1201d02062d3811a80fb1654013406d8baa0ba2015c02b07f1016e40e8fdf29d20152022c6670cca283201ac02b07f2438c060402b806a028c299804500560f640368a0f0dce08ac31783c900bd0116051805b28c60c0401a8a1b1432199c096804500ed01b601593e480b700d450c814f1436028c09689e90cfa13e402d9115141e01b40158a1500ee516c0ba405b943227a450d861916c6208440f907b0e2e210c235805b142a01dc06b8a0e806b028c01a89c500fa02345069429239a035c0408300811b023401a89c5025a285ca7488491012028c05b8a132512036205bc08d014602dc06cd463060102de03e8035025a271450b94e9011a1a3436b86650722028c1ec884907c20b7c143811f0d060bbc1878675118a467c0598132811b01f41c880a3068200d44e2812d142e53a44258719108e1e5c42487f710120f84199888d11121b3429989e70b5e02345068665296a284c36b814f02820e0c27c861904ce1884377855b0ba203944a9813f06f10236a1480d7027501f601a89c5025a285ca7488470d9a028c03b807d13ce16bc04689fd0a1a122c3a08a0d027213e40a7408d93ce2714a748849101202341809037142652d40868a0c811b51b44e2407d80ee00d44e2812d00fa0c04222817302fe04b403e8301006a271450b94e9108e1b342868741141a466c88a808181ba284a03ed463014500d636680a3025a00d403e807702a60cc43639121023226dc34385af2536199c4e1407d806a028c4e1866707220f640a78b7500aa212424885110fee01f44db80f3070501f6a488054806b020401a824d13f500d6096875700ee028c1ec8533006a0c9c20983290352017a01ac12d01461b341f0875700ee020429983d9210a211406c8301050e0e447f58131109220240a788470cf619d437b80850ae215cc03e80b70baa1b142c89289282e076c4fc84890a16023401a811f0bc900d633a919f06c200d205bc12d0eae01dc05186e1016d04ce01a812904c5036633a83d901b104c6051812d02e620441288300810304b43ab807701460f641f086cd0cea020484288451fd63ff40b988110602036618f91db1596021405a82290351020609683e10101028e0968027029e04c406c8a1b142e19dc4e2945301460e4450d812d050a285c33d883b02e62dd44228feb07c229fca298333029a284c099817f9ffa27f20a6cb7510921e0c3fb801306020fb41dd88470f2e19ec2d286cd111a222436b802502fe08e41bb837b04d205341c587a1030a18640bd86ef08f20f241df8414830b0084011831511d905fe34786d70fc6184c506861905e9004e18886fd279e205c1c18619142608e400989e681b304c4096802701b20f1417d88371fbe053ca588b75138504c6013814f025a05fc0c283c50d8a04c20c2c69f025a009c142814f0dee286c50b867b0cee2dd44248801030a15ec001417f838a285c33b812d0dee1a7c0138285143619ec0a78b75109205fc4004185907627120bfc003091606fc4f34131941e04c414940d9829e036450d4139a22a18a430c8138828313e40a04147a39a28320a0c5a500461a2c3328a1301ae283209dc323060104e600e8a12825b053c4ec80ad93ae04b42c889cd092204e436680ad07f104e64eb89c90d0e169c3838849108a1fdc38b885d1392275c2ba86f90a223ff4001810d0cea2744335914b077627541bf838313a60c3c36b812303620724108412d93ae524442e4119a8c60b8201fc433027600fc294408193aa286450b8119025a26040069491010104664ea8a1700ee51d408c412d9386053c1ec89d51432438c4f785a5201e16dc62482571ffa05fc0b9835f060104661658845078248148698fe282271aac35388148207074458440a79ef6029c7c08de681f30ce419b838f08320c92069c1a718e501b602d8837143600ac03688a6808b01144e3406da06e0c0453b807720222764a2d833128ba506202dca1914361b14a738591114e000c53b945b0057271c06080d30df2053c1c883d91432286c33589e9005619f427c86190c36124450a86d7206e01b418080af0d82072402d881f0d3603ce1878119046a105202dcfeb0b522042015c14f07220f6450c8a1b0cd61b144f48b630cfa13e441081df0fea08542f38a510056108419b880300b64fc42b8924881a75244060c033029d024e1f283de811b0ce4a71406d81fa1bba007c527001e03cc07c84ae801f149c03688a10dbe0304291800f00c30eac08c400f801e0a7c0b2806d0022102c20983ff0a4e104436f86e703a201840608135057a15c40d483f9066e05040e484af00b6022c256808d16e61514162408d84fe08e486380970ede009c180896d029e01540e286d5142e286c188905880db0044291840b08260ffc007855b02ca120c0d4806d0dbe1b9c49784e9011a01840608135057a) (ReplayFast.packedGroup 6 0x30606a8022804f0f2c01340b780ee0f2c1dd809f8046009c1f58089801202dc20a86eb00bd01f679581a7055901ce36f812280b7207c40e8feb0e2e3f7c842869d0d521b34a7383a516b100fe1ec803e808f0fb40fe403f87aa008a019c2770c65008e0058149005604b41988047077601f42cd85b90b6a053c20480310ad2022418083ed006619ec02d89c513ce27f436c83e10d9e0c2c27c848b0c6a008c3ea87fd098a186405c843502f60c0c01f80730479016e02d812c81130cc40318032808f0224005814f0006011a044c00b025a00ac0a483c128b601f42cd85b90b6a279c4fe814f006213e40a986d909161a1c1f087130ffa143c2b484c5086a155495e852a80fb002c0158171058d011e023800b025a00ac0a4807d143627141f090e313fa168404f8fb680fb002c096808902921d5c03e80548113002c01590e3114d01f6871802a808f002c0a4802b0b3616d4044812d066201f450d809f082a0df403189c507c21b3c023837906ee045478b8f7b029609643c6409f87da271418086cf033501f6453805b8b221d5c4dd405380a60fac02d8035000a020ca9e83ed07fa2f9459f8ac1163e29845b683f50cce3c1c0d7809e80b70fac1f683dd0cf611b4002805b00fa055451e87bb144101f6333867b001a0f7c58d83110d9e2bbc30c806e80b711b452f8b6b03f62cf2029c3eb07da0f741ff83f500b600d4a9e80c10b2e010e5378ad316f62d3c334913b00861eb45f887f70dae014c1c1868d172d016e1c883eb07da0ff41ee807d0196030c334805b163a0f7c93b88490f061fdc9e7838313a62d4c36b868d00a5016e33480cb0cf60e441a0828500b63dcc78392090e12055c1c288e311ce271440e87a103e61a6c13488ec80b719a40af83c324ee00ac18090e31092016c3c180128187032c33d898302aa29040ff8a250d9e49dc19984451092484c0b981970f06030c0c6816f1e0a41e491392b706e608e411b40cb8196165c01340cb8cf600342cb812c80fb19ec1f583ed07ba01f40aa8311019a0f7a03ec3eb07da0f7493b88451fd6036403e80ad01960c44a1883de8197032c52040d987d60fb403e80ad01b22904a388a2481b30c441e183de815b0c04188898280fb165c056807d004d03461dd80c10cf6031418883df28a603360068a88818b05543679277108a3fac06280cd019744ec51240c58b2e2902060c597017b29bc1888ad281670a741ea80b32419006e1e991a7055e017c00d81dd03a1011e1f08046816f0f54073407d878a0e22033c34f08bd00c60188067049a00c42ca806680df15a41c894a6807f0c0c01e824f061900c60188a77007d00c6018806701a200aa023c7950f2e3fac42390710c7a52e201fcbbb00ce165c4fd40318062143c01f86d903e100fe87183f08063438c5af803f00ce2f3c4fd83c729621b141638031178500fe86480668063043c88a8277006206fc02381a9007d00c605b91152336491c086821f011e043c13b843300fa00c40848127021601bc05a84af0b76036c07881e48063043c112843307660914018407d811e019c03e8a2d004e0f2c03b407d821a019c05e807d14a502f6047810d00ce02f457c859500ed02f6087810d042a047403386c71fde20f43c88353065e2cc2047c10f044e445413b84330ce2023c94285310a2a022c85c84b501ee06a2047c10f044e445413b81290256022c04740b78866029e2b4918c8147143c219928505724632033ca1702d6285c051806700162d2c5f9929317421b3c5bb81c301860c6c0b9833701de2b3c1d18b950d0e1c3c4228feb0f2646e453583bb01060e448e140a380ce2fcc5f085a71fce2e52033cb4b00ce2f340518be080cf019c949800b142d019e0028bf317661b542d28b7707c21c2c4228feb00ce029c5f68a17182e50c4a48900f14d6078412b80c4814f1b5c50b800b182e0e4409b8c49011a00b420a40a38b26285a050c0030829016602c82911d0e171472d401d8812000c35d86b5036200b419a819101424f041fe8413061e24f41ab835d02563cec051833f003a029c2048413127a04ac19f8357066a1ad43778569077e0324002401d8d6a0ff420986ef077e0072051c4090006104c49e83fd061e12bc217852703ee024e00e8c350ed6029a00ed46b02a254f400e8092805b1b0424884090006002c19b94911ffa06241cd80f90146524c1c3400388260c3c2078009005a00ac096850f0006009c2ba814f0ad2529c2948619085e10cc8759145259230d41169567078a19dc02d831d0d3100b61fe80ed005a144c3a492b1016e04f436f8102816f0ff4076802d0e924ac40fc400987fa104c1938329035202dc95880ed23ba47cc01d86b500be00b40d4818300120f4495e8400816f0c9c19481a9081e00ac28786d9294e02dc2dc828110ee154a05bc327065206a4207802b294e0c7c1fe82e1029e104c9658c60803b08841e28758802b13e400e80151085028e20f92c88113020c015406787762d2c50b800b07a60f64535811516ed012608681bf0b750096012802b001e0fac20580ed0e924ac40168194806f062c0244025806e009404685ba804b019c01b80110016003c10183ff082205b40f680890a96028c065840b06ce098c360848f22b601bc09e80251275028e91087be8113019c005800f016d019e007800b0406)))) (q (q (ReplayFast.packedGroup 6 0x4f6436b836908060c0c0eb922722a9003e00280090816009c01f8409001a166c007805703464d7400f80d1002a06ec0f580bb01c214fc00c400f800a0024013800f019200560048409039e4e4403f859b00160e44006802725860c0c01e827d01221b741248605074e0b0a007c59b0012102c0058391004e0034007836906720cdc12a40118122462c0638260801f0024205800b0722009c00786ef0dae100c0058391001200fc205859b03d6489c00680050022004e2cb8b4f0b4a2cb2008c06b01d21714069400f800a03242cd81eb000a507c06387ed05690036004802700121024008801307ea102c95b802306b6042c007803d258607ac00686d70d1e048c2c1825e801f042c067400d8012003c01184090022004c002859707ea102c95b803f06c60d6c085803d25860c0c0f582390b3600343598583294208f2006c00500120eec16d82dd001a13a40528190801b0c74006801b26ae2e5c5db801517e1006e3e58849108a20247f5890723ae0a4c5928b2d296a2d1a006c00d14dd004e008800f0046002401f840906c60eec20583f5000a165c1108c6126ba02740628a6e8023003c0118009007e10241b1835b0682042c04c85330db20c8412383f50c3208cc0c894a10026026c287819311aa1c8401e84f7245a004440e8fdf0036165c2c981b3044249dc599401b8ed6357c68d80e31a62056c04340138cd2199c0ff8a5e80231a5ca3b867f0cf2045c17c400f80120a5495685230a4e0f4c36f834f026e192432d823309690026008801d0036002436c800f0026008c1c880250a4e1bbc240812b005a011c18783fd04f607543138092803b00240098023001e009436c83910ad20074037401b8036004200ec12b0a1e058419f801c8037004c0118009001e15a400d802d8722105404280528037004c011839100121b64012800f0ad21bbc13d812b058203d40884011814e00260078011001e004c011839100120fb420a83bf00bd002601292b7001e004c011800902d20acc02f8111026a02bc2938571066e006c1fe81d51551006e045857107221b9c20a8053298202d4284809703510026012800f0012149c02f4009804a003c00980230722006c004401d882a014c03386490515006e011816900be006c20a81d900a6007410283a6803b042c011823302f20cac32481cc80370eb400e82788013003c00980250036017c3738571001208cc0bc94a1154e21fc1214009804a003c009802300be148c1d58137046a00b4004401b804a042c00780130046017c291801b066e04dca50401b92a20ec2009c00f006e002c009800b07d6006a01bc00f03b9004636f805e801f0ffc0418005004a003c1018011001610440b284130076164c2cb808d010a00dc5998b61009a295201bc08f010a00da01dc083001e52bc1aa8749030e07e201bd04b14a216fc03a8802804b009400580371ff21ad43608060806f06dc01286f90a2224f45bc852f012a10a4005812500a10096012800b0bc23fe435d86b5006d009600582c71ff2009485b4037836e0d1449e40358b2e164c0a181b30fa206645b086cd015500ae6678cc3059e30b2013c3d30016000a006ca8714ce29ec52283e714bd002607e8414800700c4004802b004e00ec0e280028013009c36c8013006a009c36c8013025a438c0a7800907c20152004c67b004e1b64009812d0106438c1c8814f0006003401b8009031d00de01390e3029e0e44001866707ea0fb4029820500de18640408591060226ec4ee8807280a27e2009c3eb017d000e50d814f002600ac09680270722438c04189fd138a1684858884900060fb4004898328a60eec0504009807e002420a40039012004c096802b004e271419990e313fa020c1808063050e0eec001841500a6081401b8a13280a035c4f3804500da283201bc027100e4a2430c81468027286c01b8301002600ec0134037a382009e011802705420f54051809e804f07140118a1b029e00dc0328027138a42c42d083bd13f9009e50d8037029e19ec3798983111a19dc01380771092211c39a87f70f2201c450686c9042e478c097874d0c46186450991e5138a279c19786cf00ba0e0c0208353062a0e04082407190921fdc0328023029e19dc0388619290609744f34071804601941f4803700e24ac4190842705b901c6202832080cb286c180801380ca21243c187f70025019685489c4806f286c0a78983004e01dc4f88b7510921e043fb8037060201c40be86fd141a085430c82dc806f008c1f489f101121024205907f006e053c4f384f9143627c45ba88490fa627f42dd848b00ca10340b980b903d102261f48297143642f400193dd02e602a2013c0230776009c0448167016e27c40a78b7510921e0c3fb8013217a05cc001818b015341fc4fe82f313cd004e0a789830cee0c0400981011389004e00989c48113008c01383bb01120fac01140278776008c37d86d9015a0c0414b83e9217a4ac401380fb063e0d1c0de809b03ae073c063938d082a02a413a8288804f0eec01180ad060242f40b980c100ee059c013867b0de619dc0a7898313ce27142d384f90d9e42c41c6884505461fbc53b89fd0916044c2bf40ad81820eec05190e302ce053c5a081c50cee0b7c4c189e7015a27f414184f9071a1a9417b40a380461b6437d835501460c342b480b301d5) (ReplayFast.packedGroup 4 0xeec20483f505b6087437c803d006a00aa003c00b00120d6c000803f00a6102c24c922703c614ac35a86bb0ad20482000c00907ea000400682c6800300240058391004e00fc204817307760014000890d001e001c009801500220f7c141831100321b3c1f28a5920b100662cb8b7a802700140098009007e102c000890d0b3607ac9138005001e001c0138409001a05cc1dd801107be0c4444b4011845e165c11080bd0085003e00086e70012102c204890d007e003400781eb283e489c47a88f0801f000400484090dbe002c013803f03ae4b0c181803d0362003c0c485b70372160c039801101f212d2008d35d03562562007c191014a16ea000c009081600fc006800f0002074c9c88079184100060028009081610240068001002100562cb8a89163a400c5a7401180160e441a08027007e05cc1dd80070cd2165c11080d11cde3dd47848eab1f16010c01c81f3009611cc02d8020800f009c01f83bb0eb203142cb8a6e8003003400583910f86003c004840b004e00fc2048015000e000418181d7244e01a2000c0010015001e004800d081200fc00583910816003c00a87c3004e001c000c09104da0924302904b00220da49618b790001001e00283032806075c91380c70fda0574003825b01be098402c924700fa1e9a00ac00b0dde)) (q (ReplayFast.packedGroup 3 0x24000800d02ee10241fa803f244e07a40f1854d0b72001c00286d9024600040bb831b0ad214cc57681a50a52129c0fa819d09f211bc0ac8180801b020c002c0090816002401f8001001a4adc1fa81e3244e002c20482af000a06842cb85931ff61f245b0804f01a10036000800d0932102c004400d8012102c003800b001a44cc007c00b0002002416688b500a607a40f18163028a00bc014804900f50036003800b0012003c1cc8369002222d4006401181ee002c000800906d20b3445a902f07ea082401481ad03c5003e00280010012003c204936301621662007c009001a00fc913400d800a001c00580010012) (q (ReplayFast.packedGroup 2 0x102c00685230932003c1b4400d8002001c004803f0016014c002840b001a0e4436086b9106a14442dd801109320da42988481086612ac0da9041006500460008007001200fc0058053000a1acc205800d0a2216ec36086b9256e005c0f18213244e12ba006c1e7020e07a2003c50f000b001c00286d90246) (ReplayFast.packedGroup 0 0x600c400480010016001436080070722)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35251 : (runProg 6 (evenMask 217) (s35251,get4 s35251 0) p35251).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h91 h96 h102 h106 h124 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s35251 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3778,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u79 Z790 79) 96),(R (R Z4883 u78 78) u112 112),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1643 96),Z5966,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2639,Z6888,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z172 68),(R Z4032 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1023,(R Z5214 u91 91),Z1023,Z1023⟩,⟨(R u68 Z1860 68),Z6192,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2817 53),Z7140,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4520,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1174,(R Z5398 u112 112),Z1174,Z1174⟩,⟨Z2055,Z6414,Z2055,Z2055⟩,⟨(R Z3180 u64 64),Z7418,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z623 u15 15),(R (R Z4764 u78 78) u120 120),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1397,Z5719,Z1397,Z1397⟩,⟨Z2332,Z6678,Z2332,Z2332⟩,⟨Z3531,Z7646,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,(R Z5066 u112 112),Z892,Z892⟩,⟨Z1712,Z6022,Z1712,Z1712⟩,⟨Z2678,Z6956,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z218 65),(R Z4174 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1076,Z5262,Z1076,Z1076⟩,⟨(R u102 Z1954 102),Z6250,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2917 57),Z7217,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4613 u126 126),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1211,(R (R Z5457 u91 91) u112 112),Z1211,Z1211⟩,⟨(R u106 Z2164 106),Z6470,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3352,Z7451,Z3352,Z3352⟩⟩,⟨⟨Z660,(R Z4785 u78 78),Z660,Z660⟩,⟨Z1459,(R Z5795 u127 127),Z1459,Z1459⟩,⟨Z2404,Z6741,Z2404,Z2404⟩,⟨Z3585,Z7699,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z941,(R Z5113 u126 126),Z941,Z941⟩,⟨Z1788,Z6068,Z1788,Z1788⟩,⟨(R u53 Z2735 53),Z7040,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z304,Z4277,Z304,Z304⟩,⟨Z1113,(R (R Z5297 u112 112) u127 127),Z1113,Z1113⟩,⟨Z1986,Z6302,Z1986,Z1986⟩,⟨(R u121 Z2944 121),Z7262,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4657 u112 112) u120 120),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1288,(R Z5494 u91 91),Z1288,Z1288⟩,⟨Z2210,Z6534,Z2210,Z2210⟩,⟨Z3412,Z7502,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z735 79),(R (R Z4808 u78 78) u91 91),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1507,Z5823,Z1507,Z1507⟩,⟨(R u46 Z2458 46),Z6784,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3637,Z7751,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3986 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z984 4),(R (R Z5177 u112 112) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z6130,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2752 117),Z7080,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4355 u91 91) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1131,(R Z5336 u120 120),Z1131,Z1131⟩,⟨Z2016,Z6340,Z2016,Z2016⟩,⟨(R u124 Z3086 124),Z7333,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4708 u127 127),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1328,(R Z5564 u126 126),Z1328,Z1328⟩,⟨(R (R Z2265 u42 42) u60 60),Z6590,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨Z3470,Z7582,Z3470,Z3470⟩⟩,⟨⟨(R u79 Z751 79),(R Z4853 u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1566,(R (R (R Z5848 u112 112) u120 120) u126 126),Z1566,Z1566⟩,⟨Z2560,Z6829,Z2560,Z2560⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5974,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2648,Z6914,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4041 u78 78) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1041 53),(R (R Z5220 u91 91) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1871,Z6202,Z1871,Z1871⟩,⟨(R u53 Z2821 53),Z7160,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4530,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1179,Z5403,Z1179,Z1179⟩,⟨(R (R Z2081 u112 112) u120 120),Z6426,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R Z3233 u64 64),Z7425,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z640 79),(R (R Z4769 u78 78) u91 91),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5730 u126 126),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R Z2344 u110 110),Z6704,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3546,Z7653,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,Z5074,Z901,Z901⟩,⟨(R u106 (R u102 Z1743 102) 106),Z6038,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u124 Z2694 124),Z6976,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨Z249,Z4192,Z249,Z249⟩,⟨Z1090,(R Z5267 u127 127),Z1090,Z1090⟩,⟨(R u102 Z1966 102),Z6262,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u57 Z2922 57),Z7228,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4620 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 Z1222 96),(R Z5476 u91 91),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6484,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3359,Z7458,Z3359,Z3359⟩⟩,⟨⟨Z664,(R (R Z4792 u78 78) u112 112),Z664,Z664⟩,⟨Z1472,(R (R Z5800 u112 112) u126 126),Z1472,Z1472⟩,⟨Z2412,Z6750,Z2412,Z2412⟩,⟨Z3591,Z7720,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z956,(R Z5158 u112 112),Z956,Z956⟩,⟨Z1797,Z6082,Z1797,Z1797⟩,⟨(R u117 Z2739 117),Z7056,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z316 79),Z4292,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1117,(R Z5303 u120 120),Z1117,Z1117⟩,⟨Z2002,Z6310,Z2002,Z2002⟩,⟨(R u57 Z2955 57),Z7281,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4668 u112 112) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1300,(R (R Z5502 u91 91) u127 127),Z1300,Z1300⟩,⟨Z2224,Z6546,Z2224,Z2224⟩,⟨Z3418,Z7513,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z739 79),(R Z4815 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1517,(R Z5830 u126 126),Z1517,Z1517⟩,⟨(R u46 Z2465 46),Z6790,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3644,Z7766,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3994 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z990 4),(R Z5186 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),Z6146,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),Z7096,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4364 u91 91) u126 126),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1138,Z5368,Z1138,Z1138⟩,⟨Z2022,Z6358,Z2022,Z2022⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7348,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4730 u126 126) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1338 u122 122),(R (R Z5568 u112 112) u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6602,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3488,Z7599,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4858 u78 78) u127 127),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u96 Z1581 96),(R Z5856 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2582,Z6842,Z2582,Z2582⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R (R Z4894 u78 78) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5990,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2660,Z6929,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4048 u78 78) u127 127),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u117 Z1058 117),(R Z5228 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6222,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2848 117),Z7189,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4548 u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1186,(R Z5411 u127 127),Z1186,Z1186⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6442,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3317,Z7434,Z3317,Z3317⟩⟩,⟨⟨(R Z650 u78 78),(R Z4776 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u124 (R u96 Z1433 96) 124),(R (R Z5736 u112 112) u126 126),(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨(R u46 Z2351 46),Z6725,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3566,Z7673,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,(R Z5087 u127 127),Z913,Z913⟩,⟨(R u102 Z1750 102),Z6050,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u124 Z2707 124),Z6992,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R Z254 u38 38),(R Z4239 u120 120),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1100,(R Z5285 u112 112),Z1100,Z1100⟩,⟨(R u102 Z1973 102),Z6274,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u121 Z2936 121),Z7242,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z503,Z4630,Z503,Z503⟩,⟨(R u57 Z1242 57),(R (R Z5484 u91 91) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6500,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3376,Z7476,Z3376,Z3376⟩⟩,⟨⟨(R u46 Z668 46),(R (R Z4797 u78 78) u126 126),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1495,(R Z5809 u126 126),Z1495,Z1495⟩,⟨(R Z2423 u15 15),Z6761,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3596,Z7734,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3954,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z968 u91 91),Z5167,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,Z6102,Z1805,Z1805⟩,⟨(R u117 Z2743 117),Z7070,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u79 Z327 79),(R Z4309 u127 127),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1122,(R (R Z5309 u120 120) u127 127),Z1122,Z1122⟩,⟨Z2007,Z6318,Z2007,Z2007⟩,⟨(R u57 Z3013 57),Z7297,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4676,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1311,(R Z5535 u112 112),Z1311,Z1311⟩,⟨Z2237,Z6560,Z2237,Z2237⟩,⟨Z3425,Z7529,Z3425,Z3425⟩⟩,⟨⟨(R u79 Z743 79),(R Z4820 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1524 u32 32),(R (R Z5837 u126 126) u127 127),(R Z1524 u32 32),(R Z1524 u32 32)⟩,⟨(R Z2479 u64 64),Z6798,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3683,Z7788,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4017 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),(R Z5193 u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z6162,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z7115,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4386,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1156,(R Z5383 u112 112),Z1156,Z1156⟩,⟨Z2027,Z6374,Z2027,Z2027⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7360,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z595,(R (R Z4753 u78 78) u91 91),Z595,Z595⟩,⟨Z1347,(R Z5575 u126 126),Z1347,Z1347⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6622,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3495,Z7624,Z3495,Z3495⟩⟩,⟨⟨Z771,(R (R Z4874 u78 78) u126 126),Z771,Z771⟩,⟨(R u96 Z1634 96),(R (R Z5868 u126 126) u127 127),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2607 u122 122),Z6849,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3809,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z885,(R (R (R Z4900 u78 78) u120 120) u127 127),Z885,Z885⟩,⟨(R u65 Z1689 65),Z6002,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6937,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z208 65),(R Z4164 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1065 117),(R Z5234 u127 127),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1913 117),Z6236,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2881 u64 64),Z7193,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4594 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u32 32),(R Z5423 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),Z6458,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3337,Z7446,Z3337,Z3337⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4780 u78 78) u120 120),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z5789 u112 112),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6736,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3579,Z7688,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3874,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,(R (R Z5101 u91 91) u127 127),Z917,Z917⟩,⟨Z1773,Z6060,Z1773,Z1773⟩,⟨(R u53 Z2725 53),Z7006,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z281,(R Z4251 u127 127),Z281,Z281⟩,⟨Z1105,(R Z5292 u112 112),Z1105,Z1105⟩,⟨Z1977,Z6286,Z1977,Z1977⟩,⟨(R u121 Z2940 121),Z7252,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4644 u126 126),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u121 Z1271 121),(R (R Z5489 u91 91) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z6514,Z2196,Z2196⟩,⟨Z3385,Z7486,Z3385,Z3385⟩⟩,⟨⟨(R u46 Z672 46),(R (R Z4804 u78 78) u91 91),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1499,(R Z5817 u112 112),Z1499,Z1499⟩,⟨(R u79 Z2445 79),Z6776,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3620,Z7739,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3980 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z976 4),(R Z5172 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,Z6118,Z1815,Z1815⟩,⟨(R u117 Z2748 117),Z7075,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4342 u91 91) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1126,(R (R Z5325 u91 91) u126 126),Z1126,Z1126⟩,⟨Z2011,Z6328,Z2011,Z2011⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7310,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4692 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1319,(R Z5557 u126 126),Z1319,Z1319⟩,⟨Z2241,Z6578,Z2241,Z2241⟩,⟨Z3441,Z7568,Z3441,Z3441⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4825 u78 78) u127 127),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u96 Z1537 96),(R (R Z5842 u112 112) u127 127),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6813,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4024 u78 78) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),(R Z5201 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z6178,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2807 53),Z7128,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4406 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1163,(R Z5393 u120 120),Z1163,Z1163⟩,⟨Z2038,Z6394,Z2038,Z2038⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7409,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z619,(R Z4760 u78 78),Z619,Z619⟩,⟨Z1364,(R (R Z5583 u120 120) u127 127),Z1364,Z1364⟩,⟨(R u46 Z2302 46),Z6646,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3503,Z7641,Z3503,Z3503⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4878 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R u96 Z1638 96),Z5954,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2613,Z6863,Z2613,Z2613⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3780,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u79 Z792 79) 96),(R (R Z4884 u78 78) u112 112),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1644 96),Z5968,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2645,Z6892,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4034 u78 78) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),(R (R Z5215 u91 91) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),Z6194,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2818 53),Z7142,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4524,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1176,(R (R Z5399 u112 112) u120 120),Z1176,Z1176⟩,⟨(R Z2056 u38 38),Z6416,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z3230,Z7420,Z3230,Z3230⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4766 u78 78) u126 126),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1415 u32 32),(R Z5723 u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2334,Z6680,Z2334,Z2334⟩,⟨Z3540,Z7647,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z5067,Z895,Z895⟩,⟨(R (R Z1734 u38 38) u42 42),Z6030,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2679,Z6964,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z219 65),(R Z4175 u120 120),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1078,Z5263,Z1078,Z1078⟩,⟨(R u102 Z1957 102),Z6254,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2918 57),Z7220,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4614 u126 126),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u96 Z1213 96),(R (R Z5460 u91 91) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2166 106),Z6474,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3353,Z7454,Z3353,Z3353⟩⟩,⟨⟨(R u46 Z661 46),(R Z4788 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1469,(R Z5796 u112 112),Z1469,Z1469⟩,⟨Z2406,Z6742,Z2406,Z2406⟩,⟨Z3586,Z7702,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z942,(R Z5114 u127 127),Z942,Z942⟩,⟨Z1789,Z6070,Z1789,Z1789⟩,⟨(R u53 Z2736 53),Z7042,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z306 u15 15),Z4282,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1114,Z5298,Z1114,Z1114⟩,⟨Z1995,Z6304,Z1995,Z1995⟩,⟨(R (R u121 Z2945 121) u122 122),Z7269,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4658 u112 112) u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1293,(R (R Z5497 u91 91) u126 126),Z1293,Z1293⟩,⟨Z2212,Z6536,Z2212,Z2212⟩,⟨Z3413,Z7503,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1508,(R Z5824 u120 120),Z1508,Z1508⟩,⟨Z2459,Z6786,Z2459,Z2459⟩,⟨Z3639,Z7754,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3988 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z986 4),(R Z5181 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),Z6134,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2753,Z7085,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4361 u91 91) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1134,(R Z5338 u126 126),Z1134,Z1134⟩,⟨Z2018,Z6342,Z2018,Z2018⟩,⟨(R u124 Z3087 124),Z7334,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4714 u120 120) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1331,(R Z5565 u127 127),Z1331,Z1331⟩,⟨(R (R Z2266 u42 42) u60 60),Z6592,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3471,Z7586,Z3471,Z3471⟩⟩,⟨⟨(R u79 Z752 79),(R Z4854 u78 78),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1568,(R (R (R Z5849 u112 112) u120 120) u127 127),Z1568,Z1568⟩,⟨Z2576,Z6834,Z2576,Z2576⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3792,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z845 65),(R (R Z4890 u78 78) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5978,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2649,Z6919,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4042 u78 78) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1043 53),(R (R Z5221 u91 91) u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),Z6206,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2822 53),Z7164,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4534,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1180,(R Z5406 u126 126),Z1180,Z1180⟩,⟨Z2083,Z6430,Z2083,Z2083⟩,⟨(R Z3234 u64 64),Z7428,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4770 u78 78),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5731 u127 127),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R Z2345 u110 110),Z6716,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3547,Z7655,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z903,(R Z5081 u112 112),Z903,Z903⟩,⟨(R u102 Z1744 102),Z6042,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u124 Z2700 124),Z6979,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R Z250 u38 38),(R Z4196 u91 91),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1093,Z5277,Z1093,Z1093⟩,⟨(R u102 Z1969 102),Z6266,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z2926 57),Z7229,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4622 u112 112),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1231 u120 120),(R (R Z5477 u91 91) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6486,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3372,Z7468,Z3372,Z3372⟩⟩,⟨⟨(R u46 Z665 46),(R Z4793 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1473,(R (R Z5801 u112 112) u127 127),Z1473,Z1473⟩,⟨Z2413,Z6754,Z2413,Z2413⟩,⟨Z3593,Z7721,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z964 u91 91),(R Z5163 u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1799,Z6090,Z1799,Z1799⟩,⟨(R u117 Z2740 117),Z7058,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z321 79),Z4296,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1118,(R Z5305 u126 126),Z1118,Z1118⟩,⟨Z2003,Z6312,Z2003,Z2003⟩,⟨(R u57 Z3010 57),Z7290,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4670 u112 112) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1302,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1302,Z1302⟩,⟨Z2226,Z6550,Z2226,Z2226⟩,⟨Z3420,Z7520,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z740 79),(R Z4817 u78 78),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1518,(R Z5831 u127 127),Z1518,Z1518⟩,⟨(R u46 Z2467 46),Z6791,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3647,Z7782,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3996 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z999 68),(R (R Z5188 u120 120) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z6150,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),Z7098,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4368 u91 91) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1146,(R Z5371 u126 126),Z1146,Z1146⟩,⟨Z2024,Z6362,Z2024,Z2024⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7350,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4732 u126 126) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1339 u122 122),(R (R Z5570 u112 112) u126 126),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2272 106),Z6606,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3489,Z7602,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z756 79),(R Z4868 u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),(R (R Z5862 u126 126) u127 127),(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨Z2585,Z6843,Z2585,Z2585⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R (R Z4896 u78 78) u126 126),Z859,Z859⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5992,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2661,Z6934,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z202 65),Z4126,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1059 117),Z5229,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6224,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R (R Z2857 u120 120) u127 127),Z7190,(R (R Z2857 u120 120) u127 127),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4552 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1195,(R (R Z5413 u120 120) u126 126),Z1195,Z1195⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6450,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3319,Z7435,Z3319,Z3319⟩⟩,⟨⟨Z653,(R (R Z4777 u78 78) u112 112),Z653,Z653⟩,⟨(R u124 Z1435 124),(R (R Z5737 u112 112) u127 127),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 Z2352 46),Z6732,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3568,Z7675,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z914,(R Z5088 u91 91),Z914,Z914⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6052,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2715 u120 120),Z6996,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u102 Z264 102),(R Z4246 u126 126),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1101,Z5286,Z1101,Z1101⟩,⟨(R (R u102 Z1974 102) u110 110),Z6276,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2937 121),Z7245,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4641 u126 126),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u57 Z1248 57),(R (R Z5486 u91 91) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6502,Z2189,Z2189⟩,⟨Z3378,Z7477,Z3378,Z3378⟩⟩,⟨⟨Z669,(R (R Z4798 u78 78) u127 127),Z669,Z669⟩,⟨Z1496,(R (R Z5812 u120 120) u126 126),Z1496,Z1496⟩,⟨Z2438,Z6764,Z2438,Z2438⟩,⟨Z3603,Z7735,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3958 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z969 u91 91),(R Z5168 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1808,Z6106,Z1808,Z1808⟩,⟨(R u117 Z2744 117),Z7071,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z330,(R Z4310 u127 127),Z330,Z330⟩,⟨Z1123,(R (R Z5312 u126 126) u127 127),Z1123,Z1123⟩,⟨Z2008,Z6322,Z2008,Z2008⟩,⟨(R u57 Z3014 57),Z7301,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4678 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1313,(R Z5540 u126 126),Z1313,Z1313⟩,⟨Z2238,Z6562,Z2238,Z2238⟩,⟨Z3427,Z7534,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z744 79),(R Z4821 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u96 Z1527 96),(R Z5838 u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2507,Z6799,Z2507,Z2507⟩,⟨Z3684,Z7794,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4020 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),Z5194,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),Z6170,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2786 117),Z7119,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4396 u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1158,(R Z5388 u126 126),Z1158,Z1158⟩,⟨Z2028,Z6378,Z2028,Z2028⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7367,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z599,(R Z4754 u78 78),Z599,Z599⟩,⟨Z1349,(R Z5576 u127 127),Z1349,Z1349⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6630,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3498,Z7633,Z3498,Z3498⟩⟩,⟨⟨Z773,(R (R Z4875 u78 78) u127 127),Z773,Z773⟩,⟨(R u96 Z1635 96),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2608 u122 122),Z6851,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,(R (R (R Z4903 u78 78) u126 126) u127 127),Z887,Z887⟩,⟨(R u65 Z1698 65),Z6006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,Z6940,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z212 65),Z4166,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1067 117),Z5259,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),Z6238,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2883 u64 64),Z7199,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z436,Z4598,Z436,Z436⟩,⟨(R Z1208 u32 32),(R (R Z5424 u91 91) u112 112),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2125 121),Z6460,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,Z7447,Z3339,Z3339⟩⟩,⟨⟨Z657,(R (R Z4782 u78 78) u126 126),Z657,Z657⟩,⟨Z1447,Z5790,Z1447,Z1447⟩,⟨Z2401,Z6737,Z2401,Z2401⟩,⟨Z3581,Z7692,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3875,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z935,Z5104,Z935,Z935⟩,⟨Z1777,Z6062,Z1777,Z1777⟩,⟨(R u53 Z2728 53),Z7022,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z291,(R Z4252 u127 127),Z291,Z291⟩,⟨Z1107,(R Z5293 u112 112),Z1107,Z1107⟩,⟨Z1978,Z6294,Z1978,Z1978⟩,⟨(R u121 Z2941 121),Z7254,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4646 u127 127),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u121 Z1279 121),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2198,Z6522,Z2198,Z2198⟩,⟨Z3386,Z7491,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4805 u78 78) u91 91),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1500,(R (R Z5819 u112 112) u120 120),Z1500,Z1500⟩,⟨(R (R Z2448 u112 112) u127 127),Z6781,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,⟨Z3632,Z7745,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3981 u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z978 4),(R Z5173 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,Z6122,Z1816,Z1816⟩,⟨(R u117 Z2749 117),Z7076,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4344 u91 91) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1127,(R (R Z5326 u91 91) u127 127),Z1127,Z1127⟩,⟨Z2012,Z6330,Z2012,Z2012⟩,⟨(R u121 Z3039 121),Z7320,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4695 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1320,(R Z5558 u127 127),Z1320,Z1320⟩,⟨Z2242,Z6580,Z2242,Z2242⟩,⟨Z3443,Z7575,Z3443,Z3443⟩⟩,⟨⟨(R u79 Z748 79),(R Z4850 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1551 u78 78) u126 126),(R (R Z5843 u112 112) u120 120),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6819,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4027 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),Z5202,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z6182,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2808 53),Z7134,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4407 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1165,(R Z5395 u126 126),Z1165,Z1165⟩,⟨Z2047,Z6402,Z2047,Z2047⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7412,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4761 u78 78) u112 112),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1367,(R (R Z5586 u126 126) u127 127),Z1367,Z1367⟩,⟨(R u46 Z2304 46),Z6654,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3505,Z7643,Z3505,Z3505⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4879 u78 78) u120 120),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5958,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨Z2623,Z6864,Z2623,Z2623⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5970,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2646,Z6902,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4035 u78 78) u120 120),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),(R Z5217 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),Z6198,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2819 53),Z7149,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4526 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1177,(R (R Z5401 u112 112) u126 126),Z1177,Z1177⟩,⟨(R u102 Z2057 102),Z6418,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3231,Z7423,Z3231,Z3231⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4767 u78 78) u127 127),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R (R Z1417 u32 32) u60 60),(R Z5724 u127 127),(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨Z2336,Z6682,Z2336,Z2336⟩,⟨Z3543,Z7649,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z897,(R Z5071 u126 126),Z897,Z897⟩,⟨(R Z1736 u42 42),Z6034,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2690 u60 60),Z6968,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z225,(R Z4182 u126 126),Z225,Z225⟩,⟨Z1087,(R Z5264 u120 120),Z1087,Z1087⟩,⟨(R u102 Z1962 102),Z6256,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z2920 57),Z7221,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4615 u126 126),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u96 Z1216 96),(R (R Z5462 u91 91) u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2171 106),Z6476,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3355,Z7455,Z3355,Z3355⟩⟩,⟨⟨(R u46 Z662 46),(R Z4790 u78 78),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1470,(R Z5797 u112 112),Z1470,Z1470⟩,⟨Z2407,Z6745,Z2407,Z2407⟩,⟨Z3587,Z7709,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z944,(R Z5146 u126 126),Z944,Z944⟩,⟨Z1790,Z6074,Z1790,Z1790⟩,⟨(R u117 Z2737 117),Z7044,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z307 u15 15),(R Z4286 u112 112),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1115,(R Z5301 u126 126),Z1115,Z1115⟩,⟨Z1998,Z6306,Z1998,Z1998⟩,⟨(R u57 Z2951 57),Z7275,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4660 u112 112) u120 120),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1296,(R (R Z5498 u91 91) u127 127),Z1296,Z1296⟩,⟨Z2220,Z6538,Z2220,Z2220⟩,⟨Z3415,Z7509,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z737 79),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1509,(R Z5826 u126 126),Z1509,Z1509⟩,⟨Z2461,Z6787,Z2461,Z2461⟩,⟨Z3641,Z7756,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3989 u78 78) u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z987 4),(R Z5182 u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),Z6138,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2754 53),Z7086,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4362 u91 91) u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1135,(R Z5339 u127 127),Z1135,Z1135⟩,⟨Z2020,Z6350,Z2020,Z2020⟩,⟨(R u124 Z3088 124),Z7340,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4716 u120 120) u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1336 u122 122),(R Z5566 u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2267 u60 60),Z6594,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3472,Z7588,Z3472,Z3472⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4855 u78 78) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1571,(R (R (R Z5852 u112 112) u126 126) u127 127),Z1571,Z1571⟩,⟨Z2580,Z6836,Z2580,Z2580⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3795,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z849 65),(R (R Z4892 u78 78) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1649 96),Z5982,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2658,Z6920,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4043 u78 78) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1053 117),Z5226,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6210,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2844 117),Z7170,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4538 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1181,(R Z5407 u127 127),Z1181,Z1181⟩,⟨(R u57 Z2095 57),Z6432,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3235 u64 64),Z7429,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z644,(R Z4773 u78 78),Z644,Z644⟩,⟨(R u96 Z1431 96),(R Z5732 u112 112),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2346 u110 110),Z6719,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3548,Z7657,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R Z5084 u120 120),Z908,Z908⟩,⟨(R u106 Z1746 106),Z6044,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u124 Z2701 124),Z6985,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z251 u38 38),Z4236,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1098,(R Z5278 u112 112),Z1098,Z1098⟩,⟨(R (R u102 Z1971 102) u110 110),Z6270,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u57 Z2929 57),Z7235,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4624 u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1235,(R (R Z5479 u91 91) u126 126),Z1235,Z1235⟩,⟨(R (R u106 Z2186 106) u122 122),Z6494,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3373,Z7469,Z3373,Z3373⟩⟩,⟨⟨Z666,(R Z4794 u78 78),Z666,Z666⟩,⟨Z1479,Z5802,Z1479,Z1479⟩,⟨Z2415,Z6755,Z2415,Z2415⟩,⟨Z3594,Z7730,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z966,(R Z5164 u127 127),Z966,Z966⟩,⟨Z1802,Z6092,Z1802,Z1802⟩,⟨(R u117 Z2741 117),Z7062,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4298 u120 120),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1119,(R Z5306 u127 127),Z1119,Z1119⟩,⟨Z2004,Z6314,Z2004,Z2004⟩,⟨(R u57 Z3011 57),Z7295,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4672 u112 112) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1305,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1305,Z1305⟩,⟨Z2233,Z6557,Z2233,Z2233⟩,⟨Z3422,Z7522,Z3422,Z3422⟩⟩,⟨⟨(R u79 Z741 79),(R Z4818 u78 78),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1519,(R (R Z5833 u120 120) u126 126),Z1519,Z1519⟩,⟨(R u46 Z2469 46),Z6796,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3649,Z7784,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4008 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),(R (R Z5189 u120 120) u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z6158,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2760 53),Z7108,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4378,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1151,(R Z5372 u127 127),Z1151,Z1151⟩,⟨Z2025,Z6366,Z2025,Z2025⟩,⟨(R u124 Z3098 124),Z7353,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4751 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1340 u122 122),(R (R Z5571 u112 112) u127 127),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u124 Z2276 124),Z6610,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3491,Z7618,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4869 u78 78) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R (R Z5864 u120 120) u126 126),(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2599,Z6845,Z2599,Z2599⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z4897 u78 78) u127 127),Z864,Z864⟩,⟨(R u96 Z1653 96),Z5994,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2663,Z6935,Z2663,Z2663⟩⟩,⟨⟨(R u65 Z206 65),Z4134,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1062 117),Z5230,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1909 117),Z6226,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2878,Z7191,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4590,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1198,(R (R Z5414 u120 120) u127 127),Z1198,Z1198⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6454,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3327,Z7441,Z3327,Z3327⟩⟩,⟨⟨Z654,(R Z4778 u78 78),Z654,Z654⟩,⟨(R u124 Z1436 124),(R (R Z5748 u120 120) u126 126),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2358 46),Z6733,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3574,Z7679,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z915,(R (R Z5095 u91 91) u112 112),Z915,Z915⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨(R u53 Z2721 53),Z6998,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u102 Z270 102),(R Z4249 u127 127),(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1103,(R Z5290 u126 126),Z1103,Z1103⟩,⟨(R (R u102 Z1975 102) u110 110),Z6282,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2938 121),Z7248,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4642 u126 126),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1268 121),(R (R Z5487 u91 91) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2190,Z6506,Z2190,Z2190⟩,⟨Z3382,Z7480,Z3382,Z3382⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4799 u78 78) u91 91),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1497,(R (R Z5813 u120 120) u127 127),Z1497,Z1497⟩,⟨(R u79 Z2440 79),Z6767,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3611,Z7736,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3959 u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,(R Z5170 u126 126),Z970,Z970⟩,⟨Z1813,Z6110,Z1813,Z1813⟩,⟨(R u117 Z2745 117),Z7072,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z334,(R Z4334 u91 91),Z334,Z334⟩,⟨Z1124,(R Z5313 u91 91),Z1124,Z1124⟩,⟨Z2009,Z6324,Z2009,Z2009⟩,⟨(R u57 Z3015 57),Z7302,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4686 u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1315,Z5551,Z1315,Z1315⟩,⟨Z2239,Z6570,Z2239,Z2239⟩,⟨Z3428,Z7554,Z3428,Z3428⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4822 u78 78) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u96 Z1528 96),(R (R Z5839 u112 112) u120 120),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6801,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3686,Z7834,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4021 u78 78) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),Z5197,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z6174,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u102 Z2789 102) 117),Z7125,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4398,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1160,(R Z5389 u127 127),Z1160,Z1160⟩,⟨Z2029,Z6382,Z2029,Z2029⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7383,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z605,(R Z4757 u78 78),Z605,Z605⟩,⟨Z1358,(R Z5579 u126 126),Z1358,Z1358⟩,⟨Z2295,Z6634,Z2295,Z2295⟩,⟨Z3500,Z7634,Z3500,Z3500⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4876 u78 78) u112 112),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5903,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R Z2610 u122 122),Z6853,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z888,(R Z5058 u91 91),Z888,Z888⟩,⟨(R u65 Z1700 65),Z6010,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,Z6941,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z213 65),Z4167,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1069 117),Z5260,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1917 117),Z6242,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2914 57),Z7205,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z440,(R Z4606 u120 120),Z440,Z440⟩,⟨Z1209,(R (R Z5429 u91 91) u126 126),Z1209,Z1209⟩,⟨(R u121 Z2126 121),Z6462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,Z7448,Z3341,Z3341⟩⟩,⟨⟨Z658,(R (R Z4783 u78 78) u127 127),Z658,Z658⟩,⟨Z1450,(R Z5792 u120 120),Z1450,Z1450⟩,⟨Z2402,Z6738,Z2402,Z2402⟩,⟨Z3582,Z7694,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3876,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z938,(R Z5108 u112 112),Z938,Z938⟩,⟨Z1782,Z6064,Z1782,Z1782⟩,⟨(R u53 Z2729 53),Z7028,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4256 u91 91),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1108,(R (R Z5294 u112 112) u120 120),Z1108,Z1108⟩,⟨Z1982,Z6298,Z1982,Z1982⟩,⟨(R u121 Z2942 121),Z7255,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4650 u112 112),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R u121 Z1280 121),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2200,Z6524,Z2200,Z2200⟩,⟨Z3388,Z7492,Z3388,Z3388⟩⟩,⟨⟨(R u79 Z733 79),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1505,(R (R Z5821 u112 112) u126 126),Z1505,Z1505⟩,⟨(R u46 Z2455 46),Z6782,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3633,Z7748,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3982 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z980 4),(R (R Z5174 u112 112) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,Z6124,Z1817,Z1817⟩,⟨(R u117 Z2750 117),Z7077,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4346 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1128,Z5331,Z1128,Z1128⟩,⟨Z2013,Z6332,Z2013,Z2013⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7323,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4704 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1322,(R Z5559 u112 112),Z1322,Z1322⟩,⟨(R (R Z2263 u42 42) u60 60),Z6582,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3445,Z7576,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z749 79),(R Z4851 u78 78),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1553,(R (R Z5845 u112 112) u126 126),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6820,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4028 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),(R Z5207 u127 127),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),Z6186,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2809 53),Z7135,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z384,(R Z4414 u126 126),Z384,Z384⟩,⟨Z1167,(R Z5396 u127 127),Z1167,Z1167⟩,⟨(R Z2052 u38 38),Z6406,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u46 Z3177 46),Z7414,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4762 u78 78),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1394,Z5717,Z1394,Z1394⟩,⟨Z2310,Z6662,Z2310,Z2310⟩,⟨Z3527,Z7644,Z3527,Z3527⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4881 u78 78) u126 126),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5960,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨Z2634,Z6869,Z2634,Z2634⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3787,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1646 96),Z5972,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2647,Z6910,Z2647,Z2647⟩⟩,⟨⟨Z175,(R (R Z4036 u78 78) u120 120),Z175,Z175⟩,⟨(R u53 Z1038 53),(R (R Z5218 u91 91) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),Z6200,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2820 53),Z7158,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4528 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1178,(R (R Z5402 u112 112) u127 127),Z1178,Z1178⟩,⟨(R u102 Z2060 102),Z6422,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z3232 u64 64),Z7424,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4768 u78 78),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1418 u60 60),(R Z5725 u112 112),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2342 u110 110),Z6702,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3545,Z7650,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R Z5072 u127 127),Z899,Z899⟩,⟨(R (R Z1738 u38 38) u42 42),Z6036,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R Z2691 u60 60),Z6972,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨Z228,(R Z4187 u127 127),Z228,Z228⟩,⟨Z1088,(R Z5266 u126 126),Z1088,Z1088⟩,⟨(R u102 Z1963 102),Z6258,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2921 57),Z7224,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4616 u126 126),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 Z1219 96),(R (R Z5474 u91 91) u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2177 106),Z6482,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3357,Z7456,Z3357,Z3357⟩⟩,⟨⟨Z663,(R Z4791 u78 78),Z663,Z663⟩,⟨Z1471,(R (R Z5798 u112 112) u120 120),Z1471,Z1471⟩,⟨Z2409,Z6746,Z2409,Z2409⟩,⟨Z3589,Z7718,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z950,Z5157,Z950,Z950⟩,⟨Z1794,Z6078,Z1794,Z1794⟩,⟨(R u117 Z2738 117),Z7053,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z315 79),Z4290,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1116,(R Z5302 u127 127),Z1116,Z1116⟩,⟨Z2001,Z6308,Z2001,Z2001⟩,⟨(R u57 Z2953 57),Z7280,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z546,(R (R Z4666 u112 112) u126 126),Z546,Z546⟩,⟨Z1299,(R (R Z5501 u91 91) u126 126),Z1299,Z1299⟩,⟨Z2223,Z6542,Z2223,Z2223⟩,⟨Z3417,Z7510,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z738 79),(R (R (R Z4812 u78 78) u91 91) u127 127),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1510,(R Z5827 u127 127),Z1510,Z1510⟩,⟨Z2463,Z6788,Z2463,Z2463⟩,⟨Z3642,Z7760,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z3992 u78 78) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z989 4),(R Z5185 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),Z6142,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2755 53),Z7092,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4363 u91 91) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1137,(R Z5366 u112 112),Z1137,Z1137⟩,⟨Z2021,Z6354,Z2021,Z2021⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7344,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4719 u120 120) u127 127),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1337 u122 122),(R Z5567 u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2268 u42 42) u60 60),Z6596,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3475,Z7594,Z3475,Z3475⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4857 u78 78) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5855 u126 126),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2581,Z6839,Z2581,Z2581⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3797,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z4893 u78 78) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5986,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2659,Z6923,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4044 u78 78) u126 126),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u117 Z1056 117),Z5227,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6214,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2845 117),Z7177,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4539 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,(R Z5410 u126 126),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6438,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3237,Z7431,Z3237,Z3237⟩⟩,⟨⟨Z645,(R Z4775 u78 78),Z645,Z645⟩,⟨(R u96 Z1432 96),(R (R Z5734 u112 112) u120 120),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2347,Z6721,Z2347,Z2347⟩,⟨Z3550,Z7664,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,(R Z5086 u126 126),Z911,Z911⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6046,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u124 Z2706 124),Z6987,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R Z253 u38 38),(R Z4238 u120 120),(R Z253 u38 38),(R Z253 u38 38)⟩,⟨Z1099,(R Z5283 u126 126),Z1099,Z1099⟩,⟨(R (R u102 Z1972 102) u110 110),Z6272,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2935 121),Z7238,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z493,Z4626,Z493,Z493⟩,⟨(R u57 Z1239 57),(R (R Z5481 u91 91) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6498,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3375,Z7474,Z3375,Z3375⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4795 u78 78) u120 120),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1487,(R Z5806 u127 127),Z1487,Z1487⟩,⟨Z2418,Z6759,Z2418,Z2418⟩,⟨Z3595,Z7733,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3930,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z967 u91 91),(R Z5165 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1803,Z6094,Z1803,Z1803⟩,⟨(R u117 Z2742 117),Z7065,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z323,(R Z4308 u126 126),Z323,Z323⟩,⟨Z1121,(R (R Z5308 u120 120) u126 126),Z1121,Z1121⟩,⟨Z2005,Z6316,Z2005,Z2005⟩,⟨(R u57 Z3012 57),Z7296,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4674,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1310,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1310,Z1310⟩,⟨Z2236,Z6558,Z2236,Z2236⟩,⟨Z3424,Z7528,Z3424,Z3424⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4819 u78 78) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1520,(R (R Z5834 u120 120) u127 127),Z1520,Z1520⟩,⟨Z2472,Z6797,Z2472,Z2472⟩,⟨Z3651,Z7785,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4016 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),(R (R Z5192 u126 126) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z6160,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),Z7109,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4385,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1155,Z5382,Z1155,Z1155⟩,⟨Z2026,Z6370,Z2026,Z2026⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7359,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4752 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1346,Z5572,Z1346,Z1346⟩,⟨(R u124 Z2278 124),Z6618,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3493,Z7620,Z3493,Z3493⟩⟩,⟨⟨Z758,(R (R Z4872 u78 78) u120 120),Z758,Z758⟩,⟨(R u79 Z1593 79),(R (R Z5865 u120 120) u127 127),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2602,Z6846,Z2602,Z2602⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R (R (R Z4899 u78 78) u120 120) u126 126),Z882,Z882⟩,⟨(R u1 Z1663 1),Z5998,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6936,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z207 65),Z4153,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1064 117),(R Z5233 u126 126),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1911 117),Z6234,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2880 u64 64),Z7192,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4592,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u32 32),(R (R Z5417 u126 126) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),Z6456,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3331,Z7444,Z3331,Z3331⟩⟩,⟨⟨Z655,(R Z4779 u78 78),Z655,Z655⟩,⟨(R u124 (R u96 Z1438 96) 124),(R (R Z5752 u126 126) u127 127),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u46 Z2364 46),Z6734,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3575,Z7685,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3873,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z916,(R (R Z5100 u91 91) u126 126),Z916,Z916⟩,⟨Z1771,Z6058,Z1771,Z1771⟩,⟨(R u53 Z2724 53),Z7004,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4250 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1104,(R Z5291 u127 127),Z1104,Z1104⟩,⟨(R (R u102 Z1976 102) u110 110),Z6284,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2939 121),Z7250,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z517,(R Z4643 u126 126),Z517,Z517⟩,⟨(R u121 Z1270 121),(R (R Z5488 u91 91) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,Z6510,Z2194,Z2194⟩,⟨Z3384,Z7481,Z3384,Z3384⟩⟩,⟨⟨(R u46 Z671 46),(R (R Z4802 u78 78) u91 91),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1498,(R (R Z5816 u126 126) u127 127),Z1498,Z1498⟩,⟨(R u79 Z2442 79),Z6769,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3613,Z7738,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3977 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),(R Z5171 u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,Z6114,Z1814,Z1814⟩,⟨(R u117 Z2747 117),Z7073,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4338 u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1125,(R (R Z5320 u91 91) u112 112),Z1125,Z1125⟩,⟨Z2010,Z6326,Z2010,Z2010⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7304,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4690 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1317,(R Z5552 u112 112),Z1317,Z1317⟩,⟨Z2240,Z6574,Z2240,Z2240⟩,⟨Z3430,Z7567,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4824 u78 78) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1531,(R (R Z5841 u112 112) u126 126),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6803,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3689,Z7835,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4023 u78 78) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),Z5200,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z6176,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2806,Z7126,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),Z4402,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1161,(R Z5390 u112 112),Z1161,Z1161⟩,⟨Z2030,Z6390,Z2030,Z2030⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7402,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z609,(R Z4759 u78 78),Z609,Z609⟩,⟨Z1363,(R (R Z5582 u120 120) u126 126),Z1363,Z1363⟩,⟨(R u46 Z2299 46),Z6642,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3501,Z7640,Z3501,Z3501⟩⟩,⟨⟨(R Z780 u15 15),(R Z4877 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u96 Z1637 96),Z5947,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2611 u122 122),Z6860,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z891,Z5059,Z891,Z891⟩,⟨Z1706,Z6018,Z1706,Z1706⟩,⟨Z2670,Z6943,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z214 65),Z4171,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1070,(R Z5261 u112 112),Z1070,Z1070⟩,⟨(R u102 Z1951 102),Z6246,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2916 57),Z7212,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z461,(R Z4607 u120 120),Z461,Z461⟩,⟨(R u96 Z1210 96),(R (R Z5430 u91 91) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2128 121),Z6466,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,Z7450,Z3351,Z3351⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4784 u78 78) u91 91),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1455,(R Z5794 u126 126),Z1455,Z1455⟩,⟨Z2403,Z6739,Z2403,Z2403⟩,⟨Z3583,Z7695,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3877,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z940,(R Z5111 u120 120),Z940,Z940⟩,⟨Z1787,Z6066,Z1787,Z1787⟩,⟨(R u53 Z2732 53),Z7038,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z303 u15 15),Z4272,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1110,(R (R Z5296 u112 112) u126 126),Z1110,Z1110⟩,⟨Z1984,Z6300,Z1984,Z1984⟩,⟨(R u121 Z2943 121),Z7259,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z523,(R Z4654 u112 112),Z523,Z523⟩,⟨(R Z1282 u91 91),(R (R (R Z5493 u91 91) u112 112) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2207,Z6526,Z2207,Z2207⟩,⟨Z3390,Z7501,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4807 u78 78) u91 91),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1506,(R (R Z5822 u112 112) u127 127),Z1506,Z1506⟩,⟨(R u46 Z2456 46),Z6783,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3635,Z7749,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3984 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z982 4),(R (R Z5176 u112 112) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z6126,Z1818,Z1818⟩,⟨(R u117 Z2751 117),Z7079,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4354 u91 91) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1129,(R Z5333 u112 112),Z1129,Z1129⟩,⟨Z2014,Z6338,Z2014,Z2014⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7329,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4706 u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1326,(R Z5562 u120 120),Z1326,Z1326⟩,⟨(R Z2264 u42 42),Z6584,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3469,Z7578,Z3469,Z3469⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4852 u78 78) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1564,(R (R Z5846 u112 112) u127 127),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6826,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4031 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1018,(R Z5208 u91 91),Z1018,Z1018⟩,⟨(R u68 Z1859 68),Z6190,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2810 53),Z7138,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,Z4518,Z387,Z387⟩,⟨Z1172,(R Z5397 u112 112),Z1172,Z1172⟩,⟨(R Z2053 u38 38),Z6410,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u46 Z3178 46),Z7417,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R Z622 u15 15),(R Z4763 u78 78),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1396,(R Z5718 u112 112),Z1396,Z1396⟩,⟨Z2321,Z6666,Z2321,Z2321⟩,⟨Z3530,Z7645,Z3530,Z3530⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4882 u78 78) u127 127),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5962,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2635,Z6875,Z2635,Z2635⟩,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35251 ok35251)
