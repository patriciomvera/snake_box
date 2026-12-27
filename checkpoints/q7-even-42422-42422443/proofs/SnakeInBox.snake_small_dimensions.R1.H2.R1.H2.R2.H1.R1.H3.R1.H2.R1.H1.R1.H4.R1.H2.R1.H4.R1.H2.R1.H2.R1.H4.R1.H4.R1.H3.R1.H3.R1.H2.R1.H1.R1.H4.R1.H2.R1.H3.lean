import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s27309 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 13825441870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6107553867) (lf 882808887701962812) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 7674566193072293806102) (lf 8523751535) (lf 8523751535))) (node (node (lf 1384593) (lf 1089632) (lf 1384593) (lf 1384593)) (node (lf 8707709976289488437388) (lf 8486529207877977800782) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564352149) (lf 6493929530858903093260) (lf 14564352149) (lf 14564352149)) (node (lf 7986798679) (lf 1153022670011826202) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422724115) (lf 95669054717996) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 1022401787338113038) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332690001999) (lf 7674521152677973508110) (lf 53332690001999) (lf 53332690001999)) (node (lf 17249059064) (lf 8560136017098110894116) (lf 17249059064) (lf 17249059064))) (node (node (lf 1319053) (lf 139650057355316) (lf 1319053) (lf 1319053)) (node (lf 12685058221) (lf 1022407286104293408) (lf 12685058221) (lf 12685058221)) (node (lf 9076870067985174806694) (lf 6789095454835348815892) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 1153035866433257532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335429) (lf 11543814188) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 15435874400) (lf 11879653541) (lf 11879653541)) (node (lf 61028197523471) (lf 1022431477373730878) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577312605488510992464) (lf 7231916392896497319958) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403045515) (lf 17046683653) (lf 10403045515) (lf 10403045515)) (node (lf 96218744414351) (lf 117656066457686) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 7674566187574735667212) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956300009) (lf 7231862355198526914592) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1243022086067363844) (lf 139649520484396) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 16577454265) (lf 1022399588717477908) (lf 16577454265) (lf 16577454265)) (node (lf 140202699579599) (lf 8560009904213916385294) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195149) (lf 7674728331454972461094) (lf 3195149) (lf 3195149))) (node (node (lf 1812127759) (lf 963869282746941492) (lf 1812127759) (lf 1812127759)) (node (lf 13624729795) (lf 1022418281489170468) (lf 13624729795) (lf 13624729795)) (node (lf 108807751456828358694338600) (lf 7674584206371291693076) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457359) (lf 1153040265150922822) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1155205) (lf 12080685108) (lf 1155205) (lf 1155205)) (node (lf 12550791339) (lf 17046683760) (lf 12550791339) (lf 12550791339)) (node (lf 8781587041621250719886) (lf 1022439175163199568) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007267) (lf 8191237156723686408214) (lf 2007267) (lf 2007267))) (node (node (lf 113811198713999) (lf 139647037456460) (lf 113811198713999) (lf 113811198713999)) (node (lf 91882494582086001678942224) (lf 126452159529056) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976533143) (lf 1153022669072302092) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302006923448) (lf 7674674284960909033504) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 3825410069) (lf 11677728814) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 1044959918052671508) (lf 1515577) (lf 1515577)) (node (lf 811043) (lf 7231979438893234110478) (lf 811043) (lf 811043)) (node (lf 3326231) (lf 7674728336952530599984) (lf 3326231) (lf 3326231))) (node (node (lf 12013854883) (lf 117660227125306) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1022421580158320678) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 8560117993903508357140) (lf 811051) (lf 811051)) (lf 3539291))) (node (node (node (lf 204817) (lf 12482723847) (lf 204817) (lf 204817)) (node (lf 103915460059301) (lf 7516979276) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553901350691461164236816) (lf 7010402336126691033100) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121131109) (lf 7674566195271317061658) (lf 8121131109) (lf 8121131109))) (node (node (lf 5436088337) (lf 125351037239301) (lf 5436088337) (lf 5436088337)) (node (lf 1532083) (lf 1022408384273760268) (lf 1532083) (lf 1532083)) (node (lf 12691900407449987383320) (lf 6493920524759159963662) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 14093884496544902398014) (lf 8560226086891635212320) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 95665028595758) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 1044959918186889238) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003074085041039229092) (lf 1153043559927758862) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244337) (lf 1153025970560024632) (lf 3244337) (lf 3244337))) (node (node (lf 8412490009117514285188) (lf 102262098362426) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028805) (lf 140752723509296) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 5903651740395191353366) (lf 1663147) (lf 1663147)) (lf 3457387)))) (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 14362214486) (lf 3825541159) (lf 3825541159)) (node (lf 44535388921869) (lf 1022431477239513148) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927759) (lf 1153009475603660822) (lf 7449927759) (lf 7449927759))) (node (node (lf 1646761) (lf 15301927012) (lf 1646761) (lf 1646761)) (node (lf 26941189349391) (lf 9150621001731984375886) (lf 26941189349391) (lf 26941189349391)) (node (lf 1777861) (lf 7674521151578461880332) (lf 1777861) (lf 1777861)) (node (lf 2040055) (lf 7969849208440028119066) (lf 2040055) (lf 2040055))) (node (node (lf 10403094675) (lf 810742497369554988) (lf 10403094675) (lf 10403094675)) (node (lf 101716973625493) (lf 1022413881966198798) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338127) (lf 5903651735997144842254) (lf 6510338127) (lf 6510338127)) (node (lf 3162371) (lf 1153029267752779812) (lf 3162371) (lf 3162371))) (node (node (lf 1548429) (lf 1026919677798481972) (lf 1548429) (lf 1548429)) (node (lf 69823216705583) (lf 846764697520144416) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498697) (lf 1153006176934510612) (lf 57731273498697) (lf 57731273498697)) (node (lf 3227973) (lf 1153035866567475262) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 94566926254124) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 17046683744) (lf 15637815465) (lf 15637815465)) (node (lf 122609573945547) (lf 1022425980218163268) (lf 122609573945547) (lf 122609573945547)) (node (lf 974965) (lf 1153018271696814102) (lf 974965) (lf 974965))) (node (node (lf 13624369291) (lf 117656670355532) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 117656066588758) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641372183) (lf 1153009474932572172) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 6789149504627947126816) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1482901) (lf 94565516804140) (lf 1482901) (lf 1482901)) (node (lf 12819259559) (lf 1022408384810631188) (lf 12819259559) (lf 12819259559)) (node (lf 17047478478) (lf 1153011674090078222) (lf 17047478478) (lf 17047478478)) (node (lf 3326221) (lf 1153049059096592422) (lf 3326221) (lf 3326221))) (node (node (lf 6375563279) (lf 1026919677798596660) (lf 6375563279) (lf 6375563279)) (node (lf 55530505183301) (lf 1022424878559035428) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117020816129425608) (lf 1153012774004375572) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424599) (lf 1153040265822011472) (lf 3424599) (lf 3424599)))) (node (node (node (lf 122887) (lf 98965106819124) (lf 122887) (lf 122887)) (node (lf 1417261) (lf 113256140750924) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 140751448006736) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 8560181045397803286550) (lf 2023651) (lf 2023651))) (node (node (lf 7600842263877932630150) (lf 117656804606038) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526737) (lf 1035953266943115364) (lf 97318524526737) (lf 97318524526737)) (node (lf 8191327264458147414166) (lf 7674728317161321299980) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007707) (lf 7969840204539308245024) (lf 1007707) (lf 1007707))) (node (node (lf 5973155865) (lf 11677958190) (lf 5973155865) (lf 5973155865)) (node (lf 1405189058262794264) (lf 1022401787874983958) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1859747) (lf 7674728318260832927758) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 1153030368069730352) (lf 3195173) (lf 3195173))) (node (node (lf 55528894341157) (lf 12483166266) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 1022431475763118118) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 8191201126827155750932) (lf 1941731) (lf 1941731)) (lf 3490145))) (node (node (node (lf 598041) (lf 102263507779642) (lf 598041) (lf 598041)) (node (lf 130304007577765) (lf 963883575995449422) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027440272) (lf 1152999579327774732) (lf 14027440272) (lf 14027440272)) (node (lf 16712114405) (lf 7231862351899992031258) (lf 16712114405) (lf 16712114405))) (node (node (lf 11879456911) (lf 8926396512) (lf 11879456911) (lf 11879456911)) (node (lf 12550824083) (lf 1022420478901846028) (lf 12550824083) (lf 12550824083)) (node (lf 16711884953) (lf 7674512145478718750734) (lf 16711884953) (lf 16711884953)) (node (lf 141304358887647) (lf 1153043561135718432) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 102264984453258) (lf 102266661453876) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224227824150620029082) (lf 1022413882771505178) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731273252903) (lf 6051207677487115059220) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178809) (lf 8560226100085774745656) (lf 3178809) (lf 3178809))) (node (node (lf 1368103) (lf 14362001484) (lf 1368103) (lf 1368103)) (node (lf 13490512069) (lf 1022424879901212728) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 7010456384819777716246) (lf 8389533805) (lf 8389533805)) (lf 3457393)))) (node (node (node (node (lf 286731) (lf 3441023) (lf 286731) (lf 286731)) (node (lf 7046766629) (lf 786522) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386380) (lf 1044938474623098940) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718439) (lf 7674584207470803320854) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812045835) (lf 1106032) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 117654187360342) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564237461) (lf 5903651734897633214476) (lf 14564237461) (lf 14564237461)) (node (lf 16577781975) (lf 8191291202118238208026) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 117659287601196) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424759956) (lf 1022424877082640398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376087639) (lf 1153006176531857422) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 1153049058962374692) (lf 3514795) (lf 3514795))) (node (node (lf 4228128795) (lf 98964368621620) (lf 4228128795) (lf 4228128795)) (node (lf 17114325179) (lf 1022431475360464928) (lf 17114325179) (lf 17114325179)) (node (lf 66527500754985) (lf 6789122476433113088020) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162439) (lf 1153030369411907652) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 94565516541959) (lf 1597587) (lf 1597587)) (node (lf 3959791659) (lf 15301836900) (lf 3959791659) (lf 3959791659)) (node (lf 122609573945487) (lf 1044959921273897028) (lf 122609573945487) (lf 122609573945487)) (node (lf 974947) (lf 1153022669743390742) (lf 974947) (lf 974947))) (node (node (lf 9887797105876965343236) (lf 9060483148) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 125351842578522) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 6789194529629104635916) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956185305) (lf 6936768493214165762080) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14429642899) (lf 927836089560449068) (lf 14429642899) (lf 14429642899)) (node (lf 16577454231) (lf 1022420479438716948) (lf 16577454231) (lf 16577454231)) (node (lf 53332689952801) (lf 6936768483318561112078) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 8191183127821809025072) (lf 3195157) (lf 3195157))) (node (node (lf 1318945) (lf 98963563479092) (lf 1318945) (lf 1318945)) (node (lf 13490495683) (lf 1022435873675477028) (lf 13490495683) (lf 13490495683)) (node (lf 1117020816129196200) (lf 7231916391796985692180) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3277145) (lf 1153049062854688862) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1171591) (lf 1026919680013271092) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 1035945568885194828) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843434513) (lf 140752723837016) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056403) (lf 1153035863883120662) (lf 2056403) (lf 2056403))) (node (node (lf 1140973581) (lf 117656670568534) (lf 1140973581) (lf 1140973581)) (node (lf 97318457376912) (lf 124805308178464) (lf 97318457376912) (lf 97318457376912)) (node (lf 9076798001593970114710) (lf 8560226075896518934540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1711436586065756268) (lf 1153025968949411872) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563877015) (lf 927837187193028654) (lf 14563877015) (lf 14563877015)) (node (lf 136901614280857) (lf 1022408384944848918) (lf 136901614280857) (lf 136901614280857)) (node (lf 107598678076773038304280612) (lf 8560181040999756775438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326245) (lf 1153035865627951152) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414894044227608580) (lf 102261024456762) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489704943750) (lf 1022418282294476848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 7674728321559367811092) (lf 1958115) (lf 1958115)) (lf 3457381))) (node (node (node (lf 1253511) (lf 13825531982) (lf 1253511) (lf 1253511)) (node (lf 103915460010125) (lf 9371909873022863589454) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 6493920523659648335884) (lf 6107619411) (lf 6107619411)) (node (lf 16443547829) (lf 6936768489915630878746) (lf 16443547829) (lf 16443547829))) (node (node (lf 14026940557) (lf 1035953267547095140) (lf 14026940557) (lf 14026940557)) (node (lf 33538661834773) (lf 1022431474018287628) (lf 33538661834773) (lf 33538661834773)) (node (lf 12765696389844702937114) (lf 5903633721598635327502) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 140203773386943) (lf 6936768495413189017636) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403094669) (lf 117659824472116) (lf 10403094669) (lf 10403094669)) (node (lf 33539064504365) (lf 1022421579353014298) (lf 33539064504365) (lf 33539064504365)) (node (lf 131407277777063) (lf 7010438369321756573716) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309881) (lf 1153043562746331192) (lf 3309881) (lf 3309881))) (node (node (lf 10847144907794660253702) (lf 15435874380) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027399365) (lf 1130517868027969592) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 8559982887014198624278) (lf 7315693645) (lf 7315693645)) (lf 3252619)))) (node (node (node (node (lf 548899) (lf 810742494416699399) (lf 548899) (lf 548899)) (node (lf 11342766245) (lf 16643981402) (lf 11342766245) (lf 11342766245)) (node (lf 44535523106831) (lf 140750105829436) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 7305658333195195957270) (lf 17114718383) (lf 17114718383))) (node (node (lf 9597722763) (lf 1015813) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 117656066408534) (lf 97318524477583) (lf 97318524477583)) (node (lf 2007189) (lf 6789122472035066576908) (lf 2007189) (lf 2007189)) (node (lf 66527500640313) (lf 1153043560733065242) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1220629) (lf 126455380754476) (lf 1220629) (lf 1220629)) (node (lf 12819308723) (lf 1022435872199081998) (lf 12819308723) (lf 12819308723)) (node (lf 69825364418639) (lf 7231844330904412749838) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 1153018272770555942) (lf 3227913) (lf 3227913))) (node (node (lf 6375612439) (lf 927840486801653812) (lf 6375612439) (lf 6375612439)) (node (lf 1597507) (lf 140752723378208) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 8191075026037589147668) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342663) (lf 1153049061109858372) (lf 3342663) (lf 3342663)))) (node (node (node (lf 106501) (lf 95666437718062) (lf 106501) (lf 106501)) (node (lf 11611234467) (lf 15436054630) (lf 11611234467) (lf 11611234467)) (node (lf 122609439662223) (lf 1022435875957178438) (lf 122609439662223) (lf 122609439662223)) (node (lf 811059) (lf 8560145016600784257046) (lf 811059) (lf 811059))) (node (node (lf 1171471) (lf 9060614220) (lf 1171471) (lf 1171471)) (node (lf 62125695688721) (lf 1035953265466703968) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441649815) (lf 8560081960708442816524) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812360920) (lf 8560081971703559094304) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214797335) (lf 102266258800686) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974287270038) (lf 936830092997951508) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1585320401457250336) (lf 8560117990604973473806) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326229) (lf 1153024870511509552) (lf 3326229) (lf 3326229))) (node (node (lf 2617548835) (lf 1026919679409291316) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1022413883576811558) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 1153018271562596372) (lf 892971) (lf 892971)) (lf 3391835))) (node (node (node (lf 204807) (lf 1116991672560844852) (lf 204807) (lf 204807)) (node (lf 90673421238059478307651596) (lf 136347495645260) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192777) (lf 140754334580840) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 1153043560464629782) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 8926265434) (lf 2214731789) (lf 2214731789)) (node (lf 1482931) (lf 1022399588180606988) (lf 1482931) (lf 1482931)) (node (lf 53332287348761) (lf 1153049057351761932) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020088513050675347516) (lf 8560172043696106668064) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12416458905) (lf 1035923578652672046) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665770) (lf 1022424877619511318) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134705812644005) (lf 8191327224318187470862) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309863) (lf 7674692312553558081592) (lf 3309863) (lf 3309863))) (node (node (lf 99517413531813) (lf 963872583160873018) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973286983) (lf 1022425978875985968) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 1153035863748902932) (lf 1859787) (lf 1859787)) (lf 3309929))) (node (node (node (lf 1253509) (lf 737285) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488486564) (lf 1144027563506221134) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134467) (lf 8559955859918876213260) (lf 14430134467) (lf 14430134467)) (node (lf 8121147495) (lf 8560081968405024210970) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252850316) (lf 126452763590758) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 140752723214348) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332690034775) (lf 6936651389728249266190) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445881521099197104318) (lf 7674674287159932289060) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1548443) (lf 126455917625396) (lf 1548443) (lf 1548443)) (node (lf 1423171021246464044) (lf 1022435873004388378) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9076870068535266394310) (lf 8559964871516177481748) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 7674728343549600366652) (lf 3473723) (lf 3473723))) (node (node (lf 11745419427) (lf 17046683724) (lf 11745419427) (lf 11745419427)) (node (lf 15638077641) (lf 1130531062167699512) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 6789122477532624715798) (lf 15906676909) (lf 15906676909)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 139651802185806) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 1022424880169648188) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 7969714098252183502870) (lf 7584211023) (lf 7584211023))) (node (node (lf 1646737) (lf 786439) (lf 1646737) (lf 1646737)) (node (lf 1433647) (lf 1026933972255146062) (lf 1433647) (lf 1433647)) (node (lf 1728709) (lf 6789077436038792790028) (lf 1728709) (lf 1728709)) (node (lf 17114800375) (lf 7674692296060883664922) (lf 17114800375) (lf 17114800375))) (node (node (lf 5570207763) (lf 98967589650476) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740181) (lf 1022405085873045518) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701911) (lf 8191029986742780477454) (lf 69825498701911) (lf 69825498701911)) (node (lf 2105598) (lf 1153024869706203172) (lf 2105598) (lf 2105598))) (node (node (lf 1548449) (lf 927840484519936052) (lf 1548449) (lf 1548449)) (node (lf 103916332548268) (lf 1022408385615937568) (lf 103916332548268) (lf 103916332548268)) (node (lf 1908841) (lf 7231817312605183361044) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 1153040264479834172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1138823) (lf 94566926090284) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 917600) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929465414) (lf 1022439173955239998) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510992432) (lf 7674638250666331865110) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476787339) (lf 17046741118) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 1144031961552781398) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232775721031) (lf 7969714092754625363980) (lf 52232775721031) (lf 52232775721031)) (node (lf 141303956299993) (lf 7674584212968361459744) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12147925139) (lf 927836086473424940) (lf 12147925139) (lf 12147925139)) (node (lf 12416508055) (lf 1022401787740766228) (lf 12416508055) (lf 12416508055)) (node (lf 139652943757518) (lf 1153009475066789902) (lf 139652943757518) (lf 139652943757518)) (node (lf 3244301) (lf 8560226090190170095654) (lf 3244301) (lf 3244301))) (node (node (lf 4228079639) (lf 8412679166894570913844) (lf 4228079639) (lf 4228079639)) (node (lf 14161600707) (lf 846766896543399972) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 8191093040436098662420) (lf 136904835916005) (lf 136904835916005)) (node (lf 3244369) (lf 1153043563685855302) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1220741) (lf 12080021511) (lf 1220741) (lf 1220741)) (node (lf 11745452171) (lf 16644014200) (lf 11745452171) (lf 11745452171)) (node (lf 8781650092566125297806) (lf 1044959922079203408) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007251) (lf 8560172038198548529174) (lf 2007251) (lf 2007251))) (node (node (lf 113811198697611) (lf 113258623926350) (lf 113811198697611) (lf 113811198697611)) (node (lf 11216124826914795094032) (lf 8322416736) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068439) (lf 7674692288364302270476) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854496202495295672) (lf 8560118000500578123808) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5972893717) (lf 125356003328046) (lf 5972893717) (lf 5972893717)) (node (lf 66524279119913) (lf 1130531059751780372) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876195) (lf 7674701296663068655630) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 8560172052492199690288) (lf 3211553) (lf 3211553))) (node (node (lf 8338730055520019054755) (lf 12482986042) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 1022424878693253158) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 614443) (lf 1153022669609173012) (lf 614443) (lf 614443)) (lf 3318163))) (node (node (node (lf 335889) (lf 12483354682) (lf 335889) (lf 335889)) (node (lf 95119232770189) (lf 8322285644) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027440328) (lf 7231763265011608305676) (lf 14027440328) (lf 14027440328)) (node (lf 8389566565) (lf 8191075029336124031002) (lf 8389566565) (lf 8389566565))) (node (node (lf 5436219409) (lf 125353251864672) (lf 5436219409) (lf 5436219409)) (node (lf 1466531) (lf 1022413881831981068) (lf 1466531) (lf 1466531)) (node (lf 14564384969) (lf 6789068429939049660430) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544365527102) (lf 1153035864554209312) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6107389979) (lf 95665833902126) (lf 6107389979) (lf 6107389979)) (node (lf 105016045559987) (lf 1022405086678351898) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003056068993060733092) (lf 1153049057485979662) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260721) (lf 7674728341350577111096) (lf 3260721) (lf 3260721))) (node (node (lf 8412526037914533249156) (lf 102262903668794) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 140754334122032) (lf 5973352521) (lf 5973352521)) (node (lf 9224444023323630321834) (lf 6051225692985136201750) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3285391)))) (node (node (node (node (lf 286727) (lf 3359103) (lf 286727) (lf 286727)) (node (lf 7046766631) (lf 136353804124246) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 972880880249536572) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735119) (lf 6789140491931134230550) (lf 8523735119) (lf 8523735119))) (node (node (lf 7379454317793767374980) (lf 15436128358) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 1035941172315209806) (lf 34637904994343) (lf 34637904994343)) (node (lf 2007257) (lf 8191029985643268849676) (lf 2007257) (lf 2007257)) (node (lf 17114783975) (lf 8560145018799807512602) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 102266124582956) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 1022418280012775438) (lf 134702591025317) (lf 134702591025317)) (node (lf 8523620447) (lf 6493947546356924235790) (lf 8523620447) (lf 8523620447)) (node (lf 3195139) (lf 8560226089090658467876) (lf 3195139) (lf 3195139))) (node (node (lf 846764701211852940) (lf 1035926877187440692) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8523341883) (lf 1022420480244023328) (lf 8523341883) (lf 8523341883)) (node (lf 57731273498665) (lf 6051252713483388846100) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260741) (lf 1153040264614051902) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335435) (lf 94564442800135) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 126459138850916) (lf 15637881001) (lf 15637881001)) (node (lf 114912858300559) (lf 1022431477776384068) (lf 114912858300559) (lf 114912858300559)) (node (lf 958563) (lf 7231952421693516349462) (lf 958563) (lf 958563))) (node (node (lf 7453250302387237781643) (lf 9060433996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 7516979290) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151126) (lf 7231862344203410636812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956283609) (lf 8560036935707285307424) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1237015) (lf 1116987273641558060) (lf 1237015) (lf 1237015)) (node (lf 12819259543) (lf 1022413882368851988) (lf 12819259543) (lf 12819259543)) (node (lf 139652943757518) (lf 7305658328797149446158) (lf 139652943757518) (lf 139652943757518)) (node (lf 3162383) (lf 6936804530807277813808) (lf 3162383) (lf 3162383))) (node (node (lf 4228046863) (lf 98963563429940) (lf 4228046863) (lf 4228046863)) (node (lf 11953832472922519257092) (lf 1022425978070679588) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1117020816129425576) (lf 6789194534027151147028) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3178841) (lf 1153043564356943952) (lf 3178841) (lf 3178841)))) (node (node (node (lf 188423) (lf 927840488345157684) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 1026933971449659468) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 140754334384208) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023635) (lf 1153030366324899862) (lf 2023635) (lf 2023635))) (node (node (lf 927837190414786694) (lf 117656670437462) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 797232803100295312) (lf 1117018060235931748) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076798002144061571222) (lf 8560172032700990390284) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007675) (lf 8560136014899087638560) (lf 1007675) (lf 1007675))) (node (node (lf 10268893333) (lf 139649654702126) (lf 10268893333) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 1022405086409916438) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1876069) (lf 8191237152325639897102) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 7969930285327948841008) (lf 3227941) (lf 3227941))) (node (node (lf 88253503491431971867082756) (lf 12483264570) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 1022435873809694758) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 8560136008302017871892) (lf 2056429) (lf 2056429)) (lf 3375461))) (node (node (node (lf 598057) (lf 1089612) (lf 598057) (lf 598057)) (node (lf 103915728511117) (lf 963883576398102606) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912791167120) (lf 5534689831825006821388) (lf 114912791167120) (lf 114912791167120)) (node (lf 2040053) (lf 7674584209669826576410) (lf 2040053) (lf 2040053))) (node (node (lf 14026940559) (lf 8322285573) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 1022421578413490188) (lf 1482805) (lf 1482805)) (node (lf 1117012018962432152) (lf 8559955861018387841038) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304358887615) (lf 1153049058693939232) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805797013) (lf 7600896326860307644468) (lf 10805797013) (lf 10805797013)) (node (lf 9224218816401005428890) (lf 1022418280818081818) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798918) (lf 6493929535256949604372) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211577) (lf 1153035866164822072) (lf 3211577) (lf 3211577))) (node (node (lf 10846892702916925472774) (lf 737356) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14027399367) (lf 1022425979412856888) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 7231817313704694988822) (lf 7584194637) (lf 7584194637)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3473791) (lf 548875) (lf 548875)) (node (lf 3825606697) (lf 15301640282) (lf 3825606697) (lf 3825606697)) (node (lf 12249124496039062568972) (lf 1044959920737026108) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040911055) (lf 8560027923010472411158) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885787659) (lf 16643981317) (lf 2885787659) (lf 2885787659)) (node (lf 97318524510375) (lf 1026938369496268886) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443449493) (lf 1153006176397639692) (lf 16443449493) (lf 16443449493)) (node (lf 2023655) (lf 8560226083593100328986) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 11543461932) (lf 12013756563) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 1022425976594284558) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825364451407) (lf 6125039686479826386958) (lf 69825364451407) (lf 69825364451407)) (node (lf 3383707) (lf 6789194543922755797030) (lf 3383707) (lf 3383707))) (node (node (lf 6375612443) (lf 927840485727911988) (lf 6375612443) (lf 6375612443)) (node (lf 140200551866543) (lf 1022435873407041568) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642341) (lf 6936696429023057936404) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211591) (lf 1153035866970128452) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 1116987274514333740) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 139653278580836) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967695) (lf 140752723673156) (lf 131405666967695) (lf 131405666967695)) (node (lf 974931) (lf 7674692293861860409366) (lf 974931) (lf 974931))) (node (node (lf 9887797121270329483268) (lf 125353251864652) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 8322416730) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 7231916387398939181068) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956185273) (lf 7231916398394055458848) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 963853893275631750) (lf 94565516918828) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577257623) (lf 1022421578950361108) (lf 16577257623) (lf 16577257623)) (node (lf 53332287299617) (lf 7674638246268285353998) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227925) (lf 8560118009296671146032) (lf 3227925) (lf 3227925))) (node (node (lf 6509830161) (lf 98964368785460) (lf 6509830161) (lf 6509830161)) (node (lf 15369543875) (lf 1044959919126413348) (lf 15369543875) (lf 15369543875)) (node (lf 1117020815994978472) (lf 7674638249566820237332) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3293529))) (node (node (node (lf 1237127) (lf 1026919677798285319) (lf 1237127) (lf 1237127)) (node (lf 33538393350157) (lf 1117010363385823308) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843418185) (lf 140754334449752) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056371) (lf 8560262110191096102934) (lf 2056371) (lf 2056371))) (node (node (lf 2214731791) (lf 117656804786262) (lf 2214731791) (lf 2214731791)) (node (lf 97318323159184) (lf 138001326563388) (lf 97318323159184) (lf 97318323159184)) (node (lf 1777753) (lf 1153035863212032012) (lf 1777753) (lf 1777753)) (node (lf 14020088513050675347516) (lf 7305793446681575456800) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805780629) (lf 8412643134799017001006) (lf 10805780629) (lf 10805780629)) (node (lf 1116994424494424216) (lf 1022413882503069718) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 107598678076771388835266596) (lf 1153030365788028942) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 1153040263674527792) (lf 3162407) (lf 3162407))) (node (node (lf 99517413499043) (lf 102262098198586) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646665) (lf 846773493613166640) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 8560172037099036901396) (lf 2056431) (lf 2056431)) (lf 3359079))) (node (node (node (lf 1384583) (lf 14362386518) (lf 1384583) (lf 1384583)) (node (lf 130304812884133) (lf 113256140849230) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761491) (lf 7231790286609372577804) (lf 1761491) (lf 1761491)) (node (lf 2007221) (lf 7010555466210603302938) (lf 2007221) (lf 2007221))) (node (node (lf 11879587985) (lf 125353251962980) (lf 11879587985) (lf 11879587985)) (node (lf 29140480991253) (lf 1022435872064864268) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765696388194831515674) (lf 6124994650483552600078) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9445881521099734106334) (lf 8560081973902582349860) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1269909) (lf 12080332852) (lf 1269909) (lf 1269909)) (node (lf 68723570860085) (lf 1022424877887946778) (lf 68723570860085) (lf 68723570860085)) (node (lf 128108608413863) (lf 7231799298206673846292) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326265) (lf 1153049060304551992) (lf 3326265) (lf 3326265))) (node (node (lf 10847144907794593103878) (lf 917580) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14564270277) (lf 1022435875017654328) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 1153006177068728342) (lf 7315693613) (lf 7315693613)) (lf 3408249)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742499986800684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 1015898) (lf 11879653543) (lf 11879653543)) (node (lf 52232238784527) (lf 140754334220348) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040714415) (lf 6789194535126662774806) (lf 16040714415) (lf 16040714415))) (node (node (lf 10403029131) (lf 1089660) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221927) (lf 1144031961552732246) (lf 131403519221927) (lf 131403519221927)) (node (lf 16443285653) (lf 7010483400919983849484) (lf 16443285653) (lf 16443285653)) (node (lf 13872496543863466164312) (lf 1153049058291286042) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1243006692703223812) (lf 11543642156) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12416606359) (lf 1044959917650018318) (lf 12416606359) (lf 12416606359)) (node (lf 6376054863) (lf 7674566188674247294990) (lf 6376054863) (lf 6376054863)) (node (lf 3260681) (lf 8560118003799113007142) (lf 3260681) (lf 3260681))) (node (node (lf 4228128783) (lf 9150512901047276126260) (lf 4228128783) (lf 4228128783)) (node (lf 4765294659) (lf 140754333990944) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642313) (lf 8560009907512451268628) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375437) (lf 8191291226307494019142) (lf 3375437) (lf 3375437)))) (node (node (node (lf 172037) (lf 1026916381478387758) (lf 172037) (lf 172037)) (node (lf 12550774955) (lf 139653412798566) (lf 12550774955) (lf 12550774955)) (node (lf 131406606491791) (lf 1044959921408114758) (lf 131406606491791) (lf 131406606491791)) (node (lf 679987) (lf 1153025968278323222) (lf 679987) (lf 679987))) (node (node (lf 5301985295) (lf 136348368306252) (lf 5301985295) (lf 5301985295)) (node (lf 62125695672361) (lf 125351842578528) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 1153018271025725452) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812360888) (lf 1153018272367902752) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3825410071) (lf 11677564974) (lf 3825410071) (lf 3825410071)) (node (lf 1107986675349635222) (lf 1022431474555158548) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 827491) (lf 1153022669206519822) (lf 827491) (lf 827491)) (node (lf 3162391) (lf 7674701315354766327856) (lf 3162391) (lf 3162391))) (node (node (lf 11208532131) (lf 98964368916532) (lf 11208532131) (lf 11208532131)) (node (lf 56630687948871) (lf 1022418281623388198) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 6936804515414115024916) (lf 909411) (lf 909411)) (lf 3440987))) (node (node (node (lf 335879) (lf 1116991671687872519) (lf 335879) (lf 335879)) (node (lf 97318390292645) (lf 8322236492) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 5534662810227242549260) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056518695862450) (lf 1153049058022850582) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473613) (lf 9060483162) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 1022401787203895308) (lf 12550840499) (lf 12550840499)) (node (lf 66526426882121) (lf 5534689832924518449166) (lf 66526426882121) (lf 66526426882121)) (node (lf 2089087) (lf 1153029267484344352) (lf 2089087) (lf 2089087))) (node (node (lf 14563942553) (lf 95665028546606) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550665754) (lf 1022425977131155478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108474179749) (lf 8560262105793049591822) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326247) (lf 8560136028093227171896) (lf 3326247) (lf 3326247))) (node (node (lf 125905692598437) (lf 102262098313274) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047028807) (lf 1022431476434206768) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 1153040261795479572) (lf 1859755) (lf 1859755)) (lf 3342697))) (node (node (node (lf 1384581) (lf 1089626) (lf 1384581) (lf 1384581)) (node (lf 8707655931444491223180) (lf 113257214640206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 1153002877862707212) (lf 14430134419) (lf 14430134419)) (node (lf 8121147479) (lf 1153018271965249562) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 126452897808486) (lf 1204243) (lf 1204243)) (node (lf 33538661720085) (lf 140754333827084) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332690034767) (lf 7010438366023221690382) (lf 53332690034767) (lf 53332690034767)) (node (lf 9408965512754617893054) (lf 8560118002699601379364) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10805747853) (lf 12080513076) (lf 10805747853) (lf 10805747853)) (node (lf 103916399665325) (lf 1022439171539320858) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076870068535266394278) (lf 1153003977911222292) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 1153029269363392572) (lf 3506491) (lf 3506491))) (node (node (lf 127005338427555) (lf 13825163342) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638143177) (lf 140752723574840) (lf 15638143177) (lf 15638143177)) (node (lf 15906668716) (lf 7010483406417541988374) (lf 15906668716) (lf 15906668716)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 2751782949) (lf 14362034262) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 891816086956720188) (lf 13893197963) (lf 13893197963)) (node (lf 7584210991) (lf 8191075027137100775446) (lf 7584210991) (lf 7584210991))) (node (node (lf 1384601) (lf 1106016) (lf 1384601) (lf 1384601)) (node (lf 26941189349415) (lf 9150611994532729618510) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728661) (lf 7010438364923710062604) (lf 1728661) (lf 1728661)) (node (lf 16712130791) (lf 8560136011600552755226) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 810742496027377708) (lf 1812127763) (lf 1812127763)) (node (lf 103915996995749) (lf 1022407284896333838) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510338135) (lf 8559964868217642598414) (lf 6510338135) (lf 6510338135)) (node (lf 17249059064) (lf 1153025969217847332) (lf 17249059064) (lf 17249059064))) (node (node (lf 1220749) (lf 963869282075770932) (lf 1220749) (lf 1220749)) (node (lf 1564735) (lf 1022413883174158368) (lf 1564735) (lf 1564735)) (node (lf 62129454243941) (lf 7674539170375017906196) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178821) (lf 1153043563014766652) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204359) (lf 963864887183458348) (lf 1204359) (lf 1204359)) (node (lf 15637749925) (lf 16643981408) (lf 15637749925) (lf 15637749925)) (node (lf 100949364581849158054887438) (lf 1044959920871243838) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510795824) (lf 7969786155846221561878) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624270987) (lf 17046683655) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 8486529212276024311894) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232775720983) (lf 8191075021639542636556) (lf 52232775720983) (lf 52232775720983)) (node (lf 136905775456473) (lf 8560027928508030550048) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1220755) (lf 963864884029259820) (lf 1220755) (lf 1220755)) (node (lf 16577405095) (lf 1022405086275698708) (lf 16577405095) (lf 16577405095)) (node (lf 14967029966) (lf 6789140487533087719438) (lf 14967029966) (lf 14967029966)) (node (lf 3260685) (lf 1153035864956862502) (lf 3260685) (lf 3260685))) (node (node (lf 6375563287) (lf 963869283820683316) (lf 6375563287) (lf 6375563287)) (node (lf 8338874188302428700867) (lf 1022420480512458788) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136904835915945) (lf 1153011674492731412) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260753) (lf 1153049061244076102) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1351813) (lf 12080701492) (lf 1351813) (lf 1351813)) (node (lf 12550758563) (lf 139654620758136) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092566125265038) (lf 140751447810128) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007219) (lf 1153029266813255702) (lf 2007219) (lf 2007219))) (node (node (lf 783705509597364358) (lf 113258624057422) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 11216124826914660876304) (lf 1035953266137808996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804116066455) (lf 8560136003903971360780) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 1153022670414479392) (lf 1024123) (lf 1024123))) (node (node (lf 3825475609) (lf 11677859886) (lf 3825475609) (lf 3825475609)) (node (lf 1405154423310975000) (lf 140752723279892) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1892579) (lf 1153025967741452302) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 1153029268558086192) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 12483035194) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1022425978204897318) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 109412288176133264657432618) (lf 7231970434992514236436) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3375457))) (node (node (node (lf 598033) (lf 102263507484730) (lf 598033) (lf 598033)) (node (lf 103915728511141) (lf 125351842578508) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912791167120) (lf 7674485122781442850828) (lf 114912791167120) (lf 114912791167120)) (node (lf 8389566517) (lf 8560009910810986151962) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731956877) (lf 126450683084805) (lf 9731956877) (lf 9731956877)) (node (lf 1466515) (lf 1022418279878557708) (lf 1466515) (lf 1466515)) (node (lf 16711885015) (lf 7010429358823966933006) (lf 16711885015) (lf 16711885015)) (node (lf 141304358953183) (lf 1153040262600785952) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12550627475) (lf 1035923580129165358) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 1022407285701640218) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074083391570215076) (lf 5682272796012252938260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309873) (lf 8560172056890246201400) (lf 3309873) (lf 3309873))) (node (node (lf 8412526040113556504708) (lf 102262903799866) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 846777891659677752) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 6493947550754970746902) (lf 1941613) (lf 1941613)) (lf 3375473)))) (node (node (node (node (lf 548871) (lf 3383707) (lf 548871) (lf 548871)) (node (lf 3288670245) (lf 14362312790) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 1022435875286089788) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 6936714444521079078934) (lf 8523735087) (lf 8523735087))) (node (node (lf 1138699) (lf 15436144742) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 113258020077646) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777813) (lf 8559964867118130970636) (lf 1777813) (lf 1777813)) (node (lf 17114783959) (lf 1153025968546758682) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403111059) (lf 7600896322462261133356) (lf 10403111059) (lf 10403111059)) (node (lf 6936804533563976614036) (lf 846754801915494414) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232909938767) (lf 7010456380421731205134) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227907) (lf 1153035864822644772) (lf 3227907) (lf 3227907))) (node (node (lf 2214813719) (lf 98963563315252) (lf 2214813719) (lf 2214813719)) (node (lf 8523341871) (lf 1022424878290599968) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642343) (lf 6125039689778361270292) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293509) (lf 1153043563148984382) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597579) (lf 1026915281966759980) (lf 1597579) (lf 1597579)) (node (lf 8560118009301034123428) (lf 15301738596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 122609573945543) (lf 1022435875822960708) (lf 122609573945543) (lf 122609573945543)) (node (lf 958547) (lf 7674674279463350894614) (lf 958547) (lf 958547))) (node (node (lf 1155085) (lf 8926265420) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 8322285658) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038389123694614) (lf 7674584201973245181964) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641238745) (lf 1153012774809681952) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10256777027746147745798) (lf 94566322110508) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12013854871) (lf 1022418280415428628) (lf 12013854871) (lf 12013854871)) (node (lf 53332690018385) (lf 7674593210272011567118) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244303) (lf 7231952435987167510576) (lf 3244303) (lf 3244303))) (node (node (lf 6375530511) (lf 1116991671688183860) (lf 6375530511) (lf 6375530511)) (node (lf 11953940559313576148996) (lf 936838889090973732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1049465172316979368) (lf 6936768486617095995412) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3211609) (lf 1153049061915164752) (lf 3211609) (lf 3211609)))) (node (node (node (lf 319495) (lf 963869285229969460) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 1117005965339246668) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843434573) (lf 1022439175700070488) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023603) (lf 8191291199919214952470) (lf 2023603) (lf 2023603))) (node (node (lf 927837190347636870) (lf 1026938371710943318) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 97318457409704) (lf 1117019159747559526) (lf 97318457409704) (lf 97318457409704)) (node (lf 9076770979996205891734) (lf 1153029266142167052) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 1153024869437767712) (lf 2089211) (lf 2089211))) (node (node (lf 10805780631) (lf 927837185985052718) (lf 10805780631) (lf 10805780631)) (node (lf 16711622837) (lf 1130491477466808342) (lf 16711622837) (lf 16711622837)) (node (lf 57731139018789) (lf 8560172033800502018062) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260709) (lf 8191291214212866113584) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 139650460008506) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 1044959919260631078) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 1153024868632461332) (lf 1941707) (lf 1941707)) (lf 3391845))) (node (node (node (lf 79791760605869320014184452) (lf 622599) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812916909) (lf 8412679181188222074958) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027391120) (lf 5903624713299868942348) (lf 14027391120) (lf 14027391120)) (node (lf 16712114357) (lf 1153012774407028762) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805715085) (lf 8926494816) (lf 10805715085) (lf 10805715085)) (node (lf 31339638579237) (lf 1022424876948422668) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765696389844703002698) (lf 1153002877996924942) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304358756543) (lf 1153012775078117412) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10805797005) (lf 12080218164) (lf 10805797005) (lf 10805797005)) (node (lf 9224227823600260169882) (lf 846761398985261082) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798886) (lf 6789077440436839301140) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227961) (lf 1153040264211398712) (lf 3227961) (lf 3227961))) (node (node (lf 88859811084653856798556166) (lf 786508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 936849884207251512) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 7674539171474529533974) (lf 7584194605) (lf 7584194605)) (lf 3359091)))) (node (node (node (node (lf 286739) (lf 3506559) (lf 286739) (lf 286739)) (node (lf 7046832169) (lf 15435874394) (lf 7046832169) (lf 7046832169)) (node (lf 1695823) (lf 140750105632828) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 6789149499130388987926) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033271307) (lf 16644087928) (lf 5033271307) (lf 5033271307)) (node (lf 97318524510351) (lf 1035945568885227606) (lf 97318524510351) (lf 97318524510351)) (node (lf 2007237) (lf 6051252709085342334988) (lf 2007237) (lf 2007237)) (node (lf 2023639) (lf 1153035864151556122) (lf 2023639) (lf 2023639))) (node (node (lf 14161240211) (lf 11543511084) (lf 14161240211) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 936826794463068174) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376087631) (lf 6493974567954688507918) (lf 6376087631) (lf 6376087631)) (node (lf 3178761) (lf 7969786164642314584102) (lf 3178761) (lf 3178761))) (node (node (lf 2214780943) (lf 8412643138097551884340) (lf 2214780943) (lf 2214780943)) (node (lf 17114325167) (lf 1022439171941974048) (lf 17114325167) (lf 17114325167)) (node (lf 62129454227529) (lf 7231844334202947633172) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260743) (lf 1153040265016705092) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 94566926483500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959775243) (lf 15435956326) (lf 3959775243) (lf 3959775243)) (node (lf 122609439695047) (lf 140754334285892) (lf 122609439695047) (lf 122609439695047)) (node (lf 974899) (lf 8560136009401529499670) (lf 974899) (lf 974899))) (node (node (lf 11610988683) (lf 126452763508812) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688749) (lf 136347764326490) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804653084887) (lf 7674638245168773726220) (lf 135804653084887) (lf 135804653084887)) (node (lf 141303956054201) (lf 7674638256163890004000) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1253401) (lf 94565516967980) (lf 1253401) (lf 1253401)) (node (lf 855785096216887446) (lf 1022424877485293588) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1585320401457315920) (lf 8191147080333092323342) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3277077) (lf 1153022671488221232) (lf 3277077) (lf 3277077))) (node (node (lf 1297089471455625232) (lf 1026919678603984948) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026930679425286276) (lf 140752723410980) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 909421) (lf 8191147083631627206676) (lf 909421) (lf 909421)) (lf 3342681))) (node (node (node (lf 1368199) (lf 1035926879268028468) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 117656066375756) (lf 59926672416781) (lf 59926672416781)) (node (lf 62128917192781) (lf 140754334498910) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 1153040261929697302) (lf 1859795) (lf 1859795))) (node (node (lf 3288473615) (lf 117656804884566) (lf 3288473615) (lf 3288473615)) (node (lf 1466419) (lf 1022395190134030348) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1153040261258608652) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436586065756220) (lf 7674728328156437577760) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12416393365) (lf 8486430111093989425198) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 1022418280549646358) (lf 1531963) (lf 1531963)) (node (lf 130307766132933) (lf 8560226076996030562318) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211559) (lf 1153043562209460272) (lf 3211559) (lf 3211559))) (node (node (lf 125905692565667) (lf 927843784262795322) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 1022420481317765168) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 1153029266679037972) (lf 1958091) (lf 1958091)) (lf 3457383))) (node (node (node (lf 1646727) (lf 14362001415) (lf 1646727) (lf 1646727)) (node (lf 130303739076749) (lf 113257214591054) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 7305577262904345001996) (lf 1728707) (lf 1728707)) (node (lf 2023543) (lf 7674638252865355120666) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 1117018060839911524) (lf 14027071633) (lf 14027071633)) (node (lf 33538930286629) (lf 1022439170599796748) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825607806998102042) (lf 6493929531958414721038) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445881521099734106302) (lf 1153018272636338212) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12684845197) (lf 12080382004) (lf 12684845197) (lf 12684845197)) (node (lf 68723570860077) (lf 1022425977399590938) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407143297191) (lf 7674521155976508391444) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 8560145037491505184828) (lf 3359035) (lf 3359035))) (node (node (lf 11745435815) (lf 16643981388) (lf 11745435815) (lf 11745435815)) (node (lf 15638012101) (lf 1022439173552586808) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 6125039690877872898070) (lf 8389501005) (lf 8389501005)) (lf 3424633)))) (node (node (node (node (lf 1138821) (lf 837764092583575559) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 17046683738) (lf 12416524455) (lf 12416524455)) (node (lf 43435743043599) (lf 1022424880303865918) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722499121) (lf 6936768487716607623190) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11476770955) (lf 1015815) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 1026938369496318038) (lf 105015240155279) (lf 105015240155279)) (node (lf 1098997070428668052) (lf 7231844329804901122060) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 13872496543863466164280) (lf 6789140497428692369440) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10182836929063844724740) (lf 136350985551916) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819308711) (lf 140752723230734) (lf 12819308711) (lf 12819308711)) (node (lf 8523604055) (lf 7969714093854136991758) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 1153022670817132582) (lf 3293449) (lf 3293449))) (node (node (lf 6375612431) (lf 927840487606960180) (lf 6375612431) (lf 6375612431)) (node (lf 13356277955) (lf 1022408385884373028) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642281) (lf 1153009475469443092) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457357) (lf 1153035867104346182) (lf 3457357) (lf 3457357)))) (node (node (node (lf 303109) (lf 95666438012974) (lf 303109) (lf 303109)) (node (lf 11611234443) (lf 16643981424) (lf 11611234443) (lf 11611234443)) (node (lf 8781650092566125297862) (lf 140754334302278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111830139851395718072385586) (lf 7305793441184017317910) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81605370723237347941498886) (lf 136348502523980) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695672337) (lf 125352647884896) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631447) (lf 7674674273965792755724) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854497302812229816) (lf 6936804522011184791584) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5972893719) (lf 117659421818926) (lf 5972893719) (lf 5972893719)) (node (lf 1107989974287171734) (lf 1022435872601735188) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 843875) (lf 8560136005003482988558) (lf 843875) (lf 843875)) (node (lf 3211543) (lf 1153025970023153712) (lf 3211543) (lf 3211543))) (node (node (lf 11476967587) (lf 12482871354) (lf 11476967587) (lf 11476967587)) (node (lf 98530627489893313900199942) (lf 846767996055027750) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909387) (lf 7231952420594004721684) (lf 909387) (lf 909387)) (lf 3473755))) (node (node (node (lf 598023) (lf 98965107212340) (lf 598023) (lf 598023)) (node (lf 103915728511147) (lf 125351037239372) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553310987325458780586000) (lf 5903597691702104670220) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007157) (lf 6493974574551758274586) (lf 2007157) (lf 2007157))) (node (node (lf 5435957261) (lf 8926396506) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1022405085738827788) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210438467608) (lf 5682263785514463297550) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544902529118) (lf 7969885240535582031904) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14564139161) (lf 1116988373153300526) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550600218) (lf 1022431474689376278) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 130307497435301) (lf 1153040261392826382) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457325) (lf 1153024871048380472) (lf 3457325) (lf 3457325))) (node (node (lf 125906229502117) (lf 1116994970223067194) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416069) (lf 1022439173015715888) (lf 5436416069) (lf 5436416069)) (node (lf 2056395) (lf 1153043560330412052) (lf 2056395) (lf 2056395)) (lf 3359083))) (node (node (node (lf 1646725) (lf 737287) (lf 1646725) (lf 1646725)) (node (lf 8707709976289488486540) (lf 113258019946574) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777875) (lf 5903633720499123699724) (lf 1777875) (lf 1777875)) (node (lf 8523800679) (lf 7674674281662374150170) (lf 8523800679) (lf 8523800679))) (node (node (lf 1543675923) (lf 8926494832) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 1022398488803180558) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701915) (lf 7231799294908138962958) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249059064) (lf 7674692301558441803812) (lf 17249059064) (lf 17249059064))) (node (node (lf 1319061) (lf 136351522422836) (lf 1319061) (lf 1319061)) (node (lf 12685107381) (lf 1044959918455324698) (lf 12685107381) (lf 12685107381)) (node (lf 8781695141208057757862) (lf 5903651739295679725588) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 1153030368875036732) (lf 3522875) (lf 3522875))) (node (node (lf 15503515811) (lf 13825212494) (lf 15503515811) (lf 15503515811)) (node (lf 5302231115) (lf 140754334187576) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 7231844335302459260950) (lf 1957999) (lf 1957999)) (lf 3375485))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 14362083414) (lf 3288670247) (lf 3288670247)) (node (lf 113263322349706) (lf 936852083230507068) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523735143) (lf 8560009908611962896406) (lf 8523735143) (lf 8523735143))) (node (node (lf 1646745) (lf 15301910628) (lf 1646745) (lf 1646745)) (node (lf 34637904994347) (lf 1035941171509903438) (lf 34637904994347) (lf 34637904994347)) (node (lf 14161584277) (lf 7231799293808627335180) (lf 14161584277) (lf 14161584277)) (node (lf 16712130775) (lf 1153024869035114522) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 7600869300864496861228) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 1022408384407977998) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701903) (lf 1153003977508569102) (lf 69825498701903) (lf 69825498701903)) (node (lf 2105592) (lf 7674728330355460833316) (lf 2105592) (lf 2105592))) (node (node (lf 1548437) (lf 98962489573428) (lf 1548437) (lf 1548437)) (node (lf 4228341807) (lf 1022418281220735008) (lf 4228341807) (lf 4228341807)) (node (lf 66527500755045) (lf 8559982885914686996500) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195205) (lf 1153049060572987452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 94564040146951) (lf 1335431) (lf 1335431)) (node (lf 12416589993) (lf 1015904) (lf 12416589993) (lf 12416589993)) (node (lf 100949364644900102929465358) (lf 140754334236734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312604388730732592) (lf 8560081966206000955414) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11476885643) (lf 17046757502) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 1026938370301657174) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 8560009903114404757516) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775456441) (lf 1153011675298037792) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12147925139) (lf 94564443062316) (lf 12147925139) (lf 12147925139)) (node (lf 16577405079) (lf 1022407285298987028) (lf 16577405079) (lf 16577405079)) (node (lf 17047478486) (lf 8560027918612425900046) (lf 17047478486) (lf 17047478486)) (node (lf 3293453) (lf 1153043561538371622) (lf 3293453) (lf 3293453))) (node (node (lf 4228079631) (lf 98962489688116) (lf 4228079631) (lf 4228079631)) (node (lf 1613893) (lf 1022421580024102948) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 7674593213570546450452) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359063) (lf 8191327260602071187536) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1613957) (lf 98964972601396) (lf 1613957) (lf 1613957)) (node (lf 12550758539) (lf 17046683772) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092016033906830) (lf 140752723771472) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056439) (lf 8191246163922941165590) (lf 2056439) (lf 2056439))) (node (node (lf 927820697673220230) (lf 117656670388310) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524526761) (lf 9150621013826612281444) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798002144061571270) (lf 1153024868095590412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 7674692299359418548256) (lf 1040507) (lf 1040507))) (node (node (lf 5972959257) (lf 136351119769646) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 140754333892628) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1859779) (lf 7305793436785970806798) (lf 1859779) (lf 1859779)) (node (lf 3178789) (lf 8560181059691454447664) (lf 3178789) (lf 3178789))) (node (node (lf 55528894308389) (lf 126456320278586) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 936839988602601510) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 7674692292762348781588) (lf 1958125) (lf 1958125)) (lf 3408225))) (node (node (node (lf 335897) (lf 102261024309253) (lf 335897) (lf 335897)) (node (lf 97318390243469) (lf 136347764326476) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912791167120) (lf 8190993956846249820172) (lf 114912791167120) (lf 114912791167120)) (node (lf 7852564533) (lf 1153009475872096282) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805715087) (lf 126452763508832) (lf 10805715087) (lf 10805715087)) (node (lf 12550824099) (lf 846753702403866636) (lf 12550824099) (lf 12550824099)) (node (lf 16711885001) (lf 7231790287708884205582) (lf 16711885001) (lf 16711885001)) (node (lf 141304358953151) (lf 8560289137286418513952) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12550627467) (lf 95665834033198) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 1022408385213284378) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 5903633724897170210836) (lf 1892455) (lf 1892455)) (node (lf 3424565) (lf 1153030368606601272) (lf 3424565) (lf 3424565))) (node (node (lf 8412526040113757855876) (lf 13825065036) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047159881) (lf 1022420481854636088) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 6789095455934860443670) (lf 7584194661) (lf 7584194661)) (lf 3408241)))) (node (node (node (node (lf 155659) (lf 3408255) (lf 155659) (lf 155659)) (node (lf 3825541157) (lf 139652339056726) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386436) (lf 999902478013808700) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449731119) (lf 7231862349700968775702) (lf 7449731119) (lf 7449731119))) (node (node (lf 1006739467) (lf 1089648) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 1117005965608026190) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443449541) (lf 1153003977374351372) (lf 16443449541) (lf 16443449541)) (node (lf 2089207) (lf 1153029267081691162) (lf 2089207) (lf 2089207))) (node (node (lf 12013723795) (lf 11543347244) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759972) (lf 1022421578547707918) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825364451415) (lf 7674539167076483022862) (lf 69825364451415) (lf 69825364451415)) (node (lf 3416479) (lf 1153040262869221412) (lf 3416479) (lf 3416479))) (node (node (lf 2214813711) (lf 1116991671688069172) (lf 2214813711) (lf 2214813711)) (node (lf 12819325103) (lf 1022425977802244128) (lf 12819325103) (lf 12819325103)) (node (lf 62129454243881) (lf 6493974571253223391252) (lf 62129454243881) (lf 62129454243881)) (node (lf 3342661) (lf 1153049060707205182) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 94566926385196) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 136354743648356) (lf 3154485291) (lf 3154485291)) (node (lf 114912858267791) (lf 1022439174357893188) (lf 114912858267791) (lf 114912858267791)) (node (lf 958515) (lf 8560117995003019984918) (lf 958515) (lf 958515))) (node (node (lf 9887652990688889487364) (lf 6443073543) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715618958) (lf 139646433230938) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110882003) (lf 1153011673955860492) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905641238713) (lf 6789194540624220913696) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429659287) (lf 927836087681400876) (lf 14429659287) (lf 14429659287)) (node (lf 12819161239) (lf 846758100450377748) (lf 12819161239) (lf 12819161239)) (node (lf 53332690018337) (lf 1153012773601722382) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178773) (lf 7674674293757002055728) (lf 3178773) (lf 3178773))) (node (node (lf 6375858191) (lf 1026919677798645812) (lf 6375858191) (lf 6375858191)) (node (lf 11953940561512800755716) (lf 1022431475628900388) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 9150634525732254580904) (lf 7010555462912068419604) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3227993) (lf 1153043564893814872) (lf 3227993) (lf 3227993)))) (node (node (node (lf 581639) (lf 98962489376775) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 1026938369496236108) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192783) (lf 1044959922616074328) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056419) (lf 8560226081394077073430) (lf 2056419) (lf 2056419))) (node (node (lf 1187857) (lf 1035945570965700694) (lf 1187857) (lf 1187857)) (node (lf 97318457409680) (lf 1144050653250683000) (lf 97318457409680) (lf 97318457409680)) (node (lf 9076798002144061472918) (lf 1153030365653811212) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056379) (lf 7674701306558673305632) (lf 2056379) (lf 2056379))) (node (node (lf 12416393367) (lf 95663954690094) (lf 12416393367) (lf 12416393367)) (node (lf 136901614280873) (lf 1022407285433204758) (lf 136901614280873) (lf 136901614280873)) (node (lf 107598678076773038304280644) (lf 1153029266276384782) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309861) (lf 8560226095687728234544) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414891845003001860) (lf 927843783054819386) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 140754334040102) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 8560145015501272629268) (lf 1941675) (lf 1941675)) (lf 3424613))) (node (node (node (lf 1187975) (lf 13825515598) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 8486466157483194499150) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 6051198665889813790732) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 6789194537325686030362) (lf 2007269) (lf 2007269))) (node (node (lf 11879456909) (lf 139647037456480) (lf 11879456909) (lf 11879456909)) (node (lf 33538661834789) (lf 1022425976460066828) (lf 33538661834789) (lf 33538661834789)) (node (lf 12765696389844703002650) (lf 5682272792713718054926) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 140204310257855) (lf 6789194542823244169252) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1319067) (lf 113261777895476) (lf 1319067) (lf 1319067)) (node (lf 1548349) (lf 1022420479841370138) (lf 1548349) (lf 1548349)) (node (lf 131407277777095) (lf 6936651393026784149524) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277113) (lf 8560289150480558047288) (lf 3277113) (lf 3277113))) (node (node (lf 10847144904496058220550) (lf 15301640268) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15638012103) (lf 1022431476971077688) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 7969687076654419230742) (lf 8389501029) (lf 8389501029)) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 8926265351) (lf 548883) (lf 548883)) (node (lf 7046897705) (lf 917594) (lf 7046897705) (lf 7046897705)) (node (lf 52232238784583) (lf 140752723607612) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718415) (lf 7231871356900223533078) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812062219) (lf 16643981319) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155303) (lf 1117010363385856086) (lf 105015240155303) (lf 105015240155303)) (node (lf 1613973) (lf 6493974566855176880140) (lf 1613973) (lf 1613973)) (node (lf 2039929) (lf 1153040262198132762) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 125355869110316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 1022431474152505358) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523604059) (lf 7010483402019495477262) (lf 8523604059) (lf 8523604059)) (node (lf 3211529) (lf 8560081975002093977638) (lf 3211529) (lf 3211529))) (node (node (lf 4228128791) (lf 8486430114392524308532) (lf 4228128791) (lf 4228128791)) (node (lf 139650796044462) (lf 1044959918857977888) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454227497) (lf 7674566191972782178324) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293511) (lf 1153043563551637572) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 11678031918) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 136354877866086) (lf 11745468587) (lf 11745468587)) (node (lf 122609439694991) (lf 1022431477910601798) (lf 122609439694991) (lf 122609439694991)) (node (lf 811091) (lf 1153024868766679062) (lf 811091) (lf 811091))) (node (node (lf 774698310208405636) (lf 8926396492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688745) (lf 139646433460314) (lf 62125695688745) (lf 62125695688745)) (node (lf 122610110881943) (lf 7969786150348663422988) (lf 122610110881943) (lf 122610110881943)) (node (lf 136904835801273) (lf 7969786161343779700768) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1677910037) (lf 810743597954924590) (lf 1677910037) (lf 1677910037)) (node (lf 1107989974287270054) (lf 1022425976996937748) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1585320401457315872) (lf 1153018271159943182) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293461) (lf 7674692308155511570480) (lf 3293461) (lf 3293461))) (node (node (lf 10805772432) (lf 9150611980239078457396) (lf 10805772432) (lf 10805772432)) (node (lf 1630279) (lf 140754334023716) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 8560081965106489327636) (lf 893003) (lf 893003)) (lf 3359067))) (node (node (node (lf 1630343) (lf 98964972896308) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 7516930124) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418129) (lf 140753059471464) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859763) (lf 8560289131788860375062) (lf 1859763) (lf 1859763))) (node (node (lf 5435957263) (lf 1144031962157006934) (lf 5435957263) (lf 5435957263)) (node (lf 3959857203) (lf 1022398488668962828) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 1153043559793541132) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711436586065690684) (lf 8191237162221244547104) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14563877013) (lf 963865986091106350) (lf 14563877013) (lf 14563877013)) (node (lf 34638710399003) (lf 846759199962005526) (lf 34638710399003) (lf 34638710399003)) (node (lf 130307766132901) (lf 1153035863346249742) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227943) (lf 1153049059767681072) (lf 3227943) (lf 3227943))) (node (node (lf 125906229436579) (lf 927843785336537146) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 1022424879364341808) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 8560226080294565445652) (lf 1958059) (lf 1958059)) (lf 3211625))) (node (node (node (lf 1187973) (lf 14362402902) (lf 1187973) (lf 1187973)) (node (lf 6936768500368374268044) (lf 113258019897422) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728659) (lf 7674512144379207122956) (lf 1728659) (lf 1728659)) (node (lf 8523817079) (lf 7969786158045244817434) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 1117018059967332359) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286613) (lf 1044959917515800588) (lf 33538930286613) (lf 33538930286613)) (node (lf 1826911) (lf 6789077437138304417806) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 6936804524210208047140) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1269901) (lf 125356405981236) (lf 1269901) (lf 1269901)) (node (lf 68723570810925) (lf 1022431474957811738) (lf 68723570810925) (lf 68723570810925)) (node (lf 135805189808295) (lf 8191029990041315360788) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 1153025970828460092) (lf 3391803) (lf 3391803))) (node (node (lf 15503532199) (lf 1015884) (lf 15503532199) (lf 15503532199)) (node (lf 14564335817) (lf 1044959920468590648) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 6493974572352735019030) (lf 8389500973) (lf 8389500973)) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 11543085061) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 15301640288) (lf 15637749927) (lf 15637749927)) (node (lf 52232104501263) (lf 936853182742134846) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129454063665) (lf 7010555464011580047382) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624254603) (lf 1106044) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 117655261151318) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 7305631306099873546252) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466033208) (lf 6936714450018637217824) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1243022085866012676) (lf 11543740460) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12819308695) (lf 140754333843470) (lf 12819308695) (lf 12819308695)) (node (lf 8523604047) (lf 8191075022739054264334) (lf 8523604047) (lf 8523604047)) (node (lf 3326217) (lf 1153024869840420902) (lf 3326217) (lf 3326217))) (node (node (lf 6375858209) (lf 963869282344288308) (lf 6375858209) (lf 6375858209)) (node (lf 13624713411) (lf 1022413883442593828) (lf 13624713411) (lf 13624713411)) (node (lf 108807456308923179341512744) (lf 7231862348601457147924) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408207) (lf 8191327255104513048646) (lf 3408207) (lf 3408207)))) (node (node (node (lf 565253) (lf 12080021509) (lf 565253) (lf 565253)) (node (lf 11745452195) (lf 1015920) (lf 11745452195) (lf 11745452195)) (node (lf 8191291231262545068174) (lf 1022435876628267088) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023669) (lf 7674728322658879438870) (lf 2023669) (lf 2023669))) (node (node (lf 113809185431691) (lf 8926494796) (lf 113809185431691) (lf 113809185431691)) (node (lf 11215841098488869093392) (lf 126451354222688) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118211661586583) (lf 8560117989505461846028) (lf 118211661586583) (lf 118211661586583)) (node (lf 9187586568371679461560) (lf 7231952427191074488352) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214797333) (lf 11677679662) (lf 2214797333) (lf 2214797333)) (node (lf 1107989973884518550) (lf 1022439171136667668) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 811075) (lf 1153024868229808142) (lf 811075) (lf 811075)) (node (lf 3277079) (lf 7305793455477668479024) (lf 3277079) (lf 3277079))) (node (node (lf 12013838499) (lf 113262180548666) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1022420480646676518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909355) (lf 7674674278363839266836) (lf 909355) (lf 909355)) (lf 3490139))) (node (node (node (lf 204805) (lf 12483338298) (lf 204805) (lf 204805)) (node (lf 97318390292621) (lf 126450683084876) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 6493893502061884063756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8389599349) (lf 7010483408616565243930) (lf 8389599349) (lf 8389599349))) (node (node (lf 3288604689) (lf 139647037456474) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 1022407284762116108) (lf 12148170899) (lf 12148170899)) (node (lf 12691900403601495359512) (lf 5903624714399380570126) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14093884496544902529086) (lf 8560181050895361425440) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7969822190145161576596) (lf 95665833852974) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178115550791936065562) (lf 1022435872735952918) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9003074085041039229124) (lf 8560289127390813863950) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211569) (lf 8560145035292481929272) (lf 3211569) (lf 3211569))) (node (node (lf 6641602578041397330052) (lf 102262903619642) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286981) (lf 1044959919931719728) (lf 5973286981) (lf 5973286981)) (node (lf 2056363) (lf 1153049057888632852) (lf 2056363) (lf 2056363)) (lf 3391851))) (node (node (node (lf 1253521) (lf 1106010) (lf 1253521) (lf 1253521)) (node (lf 8707709974640019669132) (lf 1144027563506270286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564352197) (lf 6051207673089068548108) (lf 14564352197) (lf 14564352197)) (node (lf 8523800663) (lf 8560117997202043240474) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111379) (lf 139647037456508) (lf 1812111379) (lf 1812111379)) (node (lf 103916265447603) (lf 1022399588314824718) (lf 103916265447603) (lf 103916265447603)) (node (lf 6510338139) (lf 7305586271203111387150) (lf 6510338139) (lf 6510338139)) (node (lf 17249059064) (lf 8191201135623248773156) (lf 17249059064) (lf 17249059064))) (node (node (lf 12684894349) (lf 12080611380) (lf 12684894349) (lf 12684894349)) (node (lf 12685107373) (lf 140752723329050) (lf 12685107373) (lf 12685107373)) (node (lf 9076843046387410583718) (lf 6493947549655459119124) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195197) (lf 8560226102284798001212) (lf 3195197) (lf 3195197))) (node (node (lf 15503581351) (lf 13825343566) (lf 15503581351) (lf 15503581351)) (node (lf 6107537483) (lf 855787289937690684) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 7305631311597431685142) (lf 7584211047) (lf 7584211047)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p27309 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ea2bcc5450af1077e02281de83cf01140f341e3808a078a0f2c04503c90ed602383b486cf1b3c1b343698d9e0da21b5c6cf06d53f1e3628fc68acb150c2b2503380a242c255bc6c5156d009e02280269fe7015481947df808e3fca2e2c7df0b8932be129824f195d1c26384801aa17f038c3d1c3d70f453ca606280a31d5b02942f14e6d9cda3ab40c78d2e9e4b3ca430f8f24a17b358c0c78e9aa17728fc4a482b5123d42e61e685470746196a85bc65b022e42ca23cc47908f600d285acecd1f0214cc7c150b38bb617640559028a16303ac21590af814a031a55bc6c90d8e2ada856c057099142ae2a485db03c609ea361c3fd0896109a289c6c30a2542a6343866b09ca1af24b2c60d0c0e259253bc47309391b0e28384fd14ed144e53e851315591b06360863f0d85429e0a8814f0d79009e039802703c5415633584e70d711ffe82a87fe8dbf1b1436f50a582824022851c6630bde1b4e36286d28f071a0c3c1475d8fd61d72850cf031b9a0be47ae46d58d8a1b527e0c2331f814036238850f09dd1b7e369900d0dbd1e863f587a0a13f143c36e509b8cda426a84ec043008a0b6c1be8314a137010c02282d9069a0c4a84cc54d18ad425e1028bcca0fb41f40365095852a0a741b6509380da41f4059509180ee01ec165508f89ca131a3e8c7eb0fa142366258c35081a2bea38cc7f10e3201b23d1c45f0f4601b2836c06d20da072a845c7cf0fee200a844c20920111ebe3f887af09c1421e0a7808aa10b0a5c100473b8ff21cea839c15920e5420e841890b06e6240a841c37506ee25a2840c37512711c6e38d806ca0ff1eb4398c7fb0e6141f6390871694e71ebc3f88a718e8a06d2535ca6b09f213ec27e8a7094d729ac53f850d154529ae287851314d5146653985191521140654d850114f129a6281850714d141ee0298055067d41e633387ef8fee1fbc31e50778fe21eba395c7f90e551c863fd8720a0eb056c839c0f3011541c61fb86b8a0df03d4045506d8e921c5a38dc71b02361f8c39a506b89c2401603690050f611e8e3d1871888c30f8c0a3853309c21184834c7af0f471fc43d1474b8fe21d2a833c0eb011541960ae808aa06f0cfc19b810d029e04ca3c1c6cd0c3240da3bec77d0f061f02831c6cd0d16184437a506181e606da3d4c7f70f51202e7c9854d1e191f563c1877c8eeb1fac3ea46df90161dd436386df0c6a0d6282fcfd50ff9417631182b30551416e23884f909d94166365816309fe13c282bc08905a5415640087c6a0a719f430386dca0a303a4063502b899e40aa827c22706a541361fa808aa097401403650498e8a1db63f8876ca08f08942d847df8fbe20043cf47b38f661dc63e187708e27180438950458c021b723f0c7e10b89410e34686f28e1f1c3c3ff501d8d920ffc2fa901ca08309042f147b78d9e09041c986190df619341b647138d92133c81587b70dba1c4c31487fd0da140fe40687b6a0571b2427884ef0b7a40aa371c6c70dc51f261e38fb48f73182c37144cf8d8a202c40787130e1e1ff43dc84ce8e231c443e4500780da401c1a544cf89e213bc2db862d0da10b3e23a847700690b36167808105991326267864b099140f62028403006940ee363867d0c0e1b7a81cc5450c260f1c3488580a06f0e4c37a5035872a1bd2819c5450a9208023eec7130fba17123dfc7110f7d40c62fa8fcd8a261b1c81786d10ffa1c4c3db880b1f9940be28984010c161b1c314862d0dba11a4276502d90021ee2234c4690f7140ae31986dca053151c2a48034a04f19fc28c86dc8f3b1fac3ce50258c46408e3ff88010fcd40867db87e4a03f0ffc363901d901e1c3c3dc880b0e261ff4368862d09d9406e30090198d8e1b7a80bd00d1015405613f901381de0b42808c5b90b86189414484268dbb1b1c36e479b89da10443db880d0f35403e3db900d901a1ff2805c0cd019600a403f8132a0130d2403690078ede40163f1871aa0070b9432d8111067115c61ce83ca853701542b8829b04010c5e02282190376078a186c30d0c8a0c5a800c7310ff61d0a7ffc2db06cd3ff634a81329ff70b6419c4fb58d263ed225ac64d0cb2131a257c4af096a196a7fccff91d5e085c75c4ff9842608547614ff78a8a15d42f14ff5837607827f9c5430a8e0ed27f7c21b043209e276fcfef1db20f747704ed39da63b7c1ea8ed89da70f6c1f08ed29fe310d41d083c89fdf0f941f08ed48003004c00083aa9fdb081c10a8eaa9fd7015410e808a9fd3084c1a24fe787d610b42354fe580ae0fbc0454fe39dd6187c7714d999b3a1bb46cc4fe18a8a1b34345865a9fbf0fe435985b08e931fec3a44fdd82b206da3c8c7f90f211b6636287750ef61c4c38887fd0f7e13bc278862d0b6e1b627edc23b04fe05dc1b54fd987f2022a7ebc61b088d3f5640687749fa73f2429a44698e1e203a231c463010611a27e8c2db0629157e2a1855e9f9f1a5432d4fcd8d8e182c20086dd0c6613b27e5c16306c13f267db87c49f8f19942fb83770da53f1636386e10dc618a42da86d29f87203c3bbc8010eed3f0616b83589f7f112c29a4fbd87ea16c27ddc6c70f6e1ee4389870f0ffa203c36885b50db93ee6364816306b93ede406880a9f6b151430a81ff0b013ece34786fa877714041fe83bb084516ae03f808505a516a62d480890b55) (q (ReplayFast.packedGroup 6 0xfa47ed51ad8372072a8d5c26703c145ee8cc917a9f9f1b3c1708fcea33b0b848ce501fa03e0ab28d4c0e70195469e30981fd0b01469630985e29a2f068468b5165848245928d1c2112095462617083912312462a1b4c2e107220da28d0c7250e69467e03f82d0a33b0e3c8cdc24106d9104e1ff8412926b412c8cd41c993622aec0e48934a3371ec426f51718d1245c28ccc2e1071e45728cbc67f0dc146562fa86d6a327043409951918c6616f4276515d8482457487150d9869a43628c7c23b06fe0d9a8c6c6290da1275e5cc865a93a7275c22589d2a3171a3c1c886f4a313175c1b6518784663ee28c2c2e10cb545c63369170a30727240b1917d20554606339865aa2f745ec4a2517d8f821efc3ea881522f945fe3098691078e15e2333c1c90cce15428bec38b0dc61b842df863506c145ee1c69176a2f30dcc3f651778c1a1b8a86cc2d921b11fd634786190fe945d61718200a2e70e1c1198608a2e30d3435e516f846e09f28b6c6710cb545ae06c80b2a2d3058c1af515187220b8434791510de924a62fa8928a2cf077418a516586fa3ffa4ccc98d089626628b1c129225d458631690cca2bf18442c0515d82f20db28adc3ff20b1456623484f0a2af1b4480b86e0a22f184c88b51558ce2157a8a9c5f514c145462eb836d02f20d9a8a7c6830ded453604c8034a29717dc36851498d0a16028a3c665219945162fa86d2a1b717d486d49298bee24a28a1c6910af545060b9836aa27f133c370513d8ce604a424e513b82c60d842e190588c7b18f43fe46c38176183c36151398cbe433289bc5e104f944d636c835aa267020c0db51318b8613d2807d00f09e144be3398310a25b01fc236512b85b60c42875c37f21d509ce13985e2a2531cc438a512783ba44962fc8564a24708c416b835e9f933f2429b512185b6196a88fc6770cbe3eea88ec5ef0cc61b4288dc23b1ffd44661228247848e0b3a88bc3c70879445634586110de53eee7dd84ed0b6e16f436890170db9030606082aca2271f1c3e2870f1f6e1b442da86dca2233edc27685bd0db9443e2c183b70af1443680b86d2a21706fc0ef510981d60ab2883c39d07914416308868b0b0215e4881c21f0b65440640386d0a1ff04347fe50fda05a13b287dc3ab0f0201b287cc2ef0aa143de1a0830ea1eb028406250f38cd6139c35e50f18e1e1fca877c22b0b5943b633085870d3943ae11d836aa1d308ac2d850e78e2e1d640f550e58eca1c5a871c24106cd438686d84f0a1bf028406650dd8e2e1d9416150dba01e1b4a86cc66d0621435e337855ea1ab028406350d38c32434634186f28fc30ffc3f050438c32410a867c6190df143362fa86d08777112c1dd50cb8cbe43262fa90ab218f403c36850c581d6032a861c7a10f79430630b9042a17f063c29c50b1896613aa855c471212b0ffc27650939a46065c683508584264022839c2290b59416e20084eca06f0ffc27850358e2e1d94162501f81ce022a808c4d70d354036341900b8c2e1bca2eac0e9019510fe2ea843e9fb70e741e64fcb809e42fa3d1c04f0f453f0601c90929e53183c808479b8d921e6a406c6cf1fb520060288f288ff7150c85547f9a0f640da230c0e108c11fde2f4901e8c131b2c7e543bb8c120eea3fac6cd20691fc636790948fdb1b2c7e047eb80aa42123f4c22720e51f8e363900c8fc31b2482d47db80a6402a1aec6cb06b9153e29d854e8ad714f42b541cd807a07320e7c03d039d072e01e81ca875700fc1d543ad807e0eb2057c039015d02c601c80b0816700e4059412d809604b208ec03b023902f602480bc83db01340f641ef809a07ba0f5c04d03d507ce02681f2824300ec09043af807e0eba0e8c03d03a107c602681f0823f00ec08f411b8076046a1dfc04f077d0f0602783c0877b013c1de43c5809e0f121e1c04f07851b8636386e08adb14f42b647cd90021f3231ec80d0c791f4e40687d28f4f20343d3478b8fc61e2a3a6c7e30e991c963f187248ec71f8c3b147a58fc61e923cac7e30f29006e3f8801a8f131fc43c447578fe21d5a399c7f10e651f663f587e08f9f1fac3f447c38fee1fd23b3c7f70ecd1e3e3fb87ce8f031e043c747b58f021f6a3ccc7810f691e1e3c087988eff1f0c3ec47658f861d923acc7c30eb11d3e3e1874e8e171fec38547538ff61e1a38fc7fb0efd1c263fc87088e3b1fe43a9463d8fda18f2036c71f00d91c5e38e806c8e2b1c5c036470d8e2a01b200dc70d00351c2e385801a8f731b1c3dc43598d960d621b0c6cb06c10d6e365835a86bf1b2c1af46d18d8a1b4236bc6c50dad13c636484f089eb1b2427a44ed8d9213b2277c6c909dd13ce36484f28aa314ec2a845538a76154a857c051215d41460289050a0871b348214ffd80a63ff214dc21b053515c602b8570a04f182c8134fff8d9e3ffa7f8c0571fe13fd610c8ff49fbf08ac7ef420180aa08021e6c05707990f4602b83d08797015c1e543c980ae0f221e7c057079d1bde36686f68deb1b3437a46f98d9a1be2379c6cd0de51bee36686fa9f671b347d941e1808a07821b6c6cf06d9070e2a481c2874b151c1d240c980a20322066c051019916062a285808267014c09940cb80a2032a062c0510189031e02880c6816f010405b45618a8615822b1c5430ac515fe2a2857e8afb15142be457b8a8a) (ReplayFast.packedGroup 6 0x15241008395067147b62a18549044a078a879c43123a91fee03b808101e203dc3fd50e58a8a151c25983cc85830a341604c5198a2311c2998b98a0e30fc41da500587e234a2697c5430a8a01d403985ac9a5303c423648f7a1ca0afa42dc31705511ece07884648ee7192432083f920e115de11181e28a331b6c53585188aeb2e1c5c082f91649131604380850b5912fe300867720310176025805d1a0d0c0e80284dc83ef0d243d984de80bb013c0268d531a5e12fc2b985750aee43cc02e86b924921aea02ecb1d163e0134697804f1aa612fc2bb90f30ae60c0c262805d1aba0cb40fb91ff0abe158c2fc928280bb13142a5804d1a5e0c8c69d804f1aa612fc2b98d630ace016402e805b0d3216843da877306911316181804d1a5e0c8c69d8b1d163e013c6a984bf0aee43cc2b98d63062e34a42628d5d11ee1a6442d82f919da121c8f644c5809a34bc18183171a522c7458f804f1aa612fc2bb90f30ae6358c196865b23fe120426250f3809e354c0268d2f097e15cc6b1857706062c7c58e86450cde0c8c18b8d3b1a5248046ae91ff092613166a7928b19d912fe181804d1a5e013c6a98053163e2c74199832d064634ec26284b9097e42a46ae866f062e4a1c69492011ac5131669d804d1a5e013c6a98fdb1a9e43cc335866f062e34a49438d63240215346ae885309261312943c21f250d43ce0278d531fb634ec0268d2f163e42e404483ed07de43cc6ae88f7251f0c5c94192898bf2157a47bcd631a9e34a42b188f6a50f0fbc2d752018cde19ac47b86991a9e216c24d84c585f233b2181c04d1a5e013c6a98b1f163a19cc9448673009a34bc0278d53163e2c742628303029e05449438d3b1aba15cc34c8d628607131418192010ce60134697804f1aa6014c58f8333065a0c8c85c8d3b0ae6358c34c84eb1ab9131644b8303a40219cc175804d1a5e013c6a9800900b22c7c58e8697060633b408e87390f3213140278d5300b2017424f84b909be3572181c673098a19cc25f830321514806094804f1aa60fbc6b183ed1aba0bac0268d2f0012016402d8ced023a1cdc3b88323240234ea47bc6990a9a23da946c78b0f614a2e17c854d10a513160298333065a0c8c35d8573217112fe25f84c50cb54a2625f84c523d94a1e04383cd07460ccc8f652859ffa47b2941c1bb03bd4a0610d82290afd0916173824506cd49fe2b282250abd253622a844f129949f62a28691230311cc8c0527b8cfe11c47dd50dba1b642aa886d10d0db949e60a68132a4ef19ec26b90f18da243c434d50bf889e100430185e90da220143fe88070f4240fc3888427217e13c293ac7bf0bd244023e9c7d30ff949ce40287cf0c41427e33f909e94e31c6453851858d124612938c5f904f949be2c9869aa30b1b3c8c251d9847208f48ec526d84020cda3e6c7cd0aa149ae06d82bf015e1c843af526985c20d9a933c3f5076949963df88070dad498e366868f23f5498630085eb08aa188291fc23106b143de349865a848f196491f824706d51fce40988110fa21f0c2a8869d038a43da3e6c7cd0fe5497e0ad925d81ea06da92dc60109fa1fdc36e525985be048c1884ffb8d120d347fd52578252436292ac66506e61b4a810d0210db9494e231846d01d6111a928c10f0222493e35686a50cb5493614881eaa4970be40e552498d6e1aa4191857aa48f0444087865aa48b48c4386524382a212e4099524181fa04728a4c5ad229216ca91fc2e7048a0daa91ec11d24770d1491cc7710e6d484e1ea839b0236484c1d552378ad207b291ac1d50bf21582919c0d9007204fc09087350e4a412c00380b0a4631c740f5922f85060312916c03901ba1c32915c0d90072012c07e871aa4530fe4236522780d6019c0318a7394e61372907c3fb241d071e3a9873100d6019c08d8121002e071c1d652258ce21592911c7870e81111608c849c887f10fc22252218c221bea160c7170eca0b027d7c5331f5d487e1d5921d8f021ca290dc5b124330214275521781ee11b290ac07f09d5467e042919ea4271e0439c521182b613aa907c6b70b6140962f49024a41b0f6c38c520b81120b42904c2d92395481e349861503fe15ea19ec20f007a012c09d904a866b0cf43268334a40b08ac1fd86b70b65480e0a180fd094e04b2900c699068d1a16275866b0d0a196a8ffc47f091e196a8e1c0e52385044e089865aa3fb03f408d51fb85b2196a8fcc1bf03c547de2ac81e2a3eb156c2d94fe98e921dac7f451f380d2019403581cb0e9e1cdc39391f1823a003c05751e980d20194008801523d147be193831b0cb547b6196865aa3d71c8c05751e9815e468408d51e781fe046a8f2c42d09820f228f1c731023547860f787478e3a1d1a8efc74f0e6d477639d812ca3b70b9401a51d985be00d28ebc08f0179475604c80e5018d474e32b864906753f0e7e18358a3a308840f15025a04a1b428d2d03d2349473e339812906220c548e6c22303c1472e3448336a39313f489f51c781e63f725a6c147027a2d32826c04720994716841897f123e0dc44e551c3813202da88fc50f223d470633982cf0939153e845854ea37f18d41ac51bd81aa034c75a51bb81c2035c68a51b9807600fc01e8d9ea36f081c0f851b587c6310a8d9c1b903dd2f2e61c8bcb0ad2313a8d8c74f0e2d46be2da86d09fb7))) (q (q (ReplayFast.packedGroup 6 0x142485f5395827a4e529c2c141270941be029906ea5ff050497f530d87c24c328b6c54322d94b0e10292c2a5cb03a49725399827e046a91bc20b246d492e107924aa1db19e487646c38a121b0a8fbc0ef2731431621890c48f1308943c451c1844a47da093c12723814c6e111931aa66b052c99a51f5844a47d2988c3f5262146b610291ac8ff717243fd52d18b924b42904c34d241147961f591e4a34f1a4c8d351d781a2475a8d5c221235546f606b91bca377038c8dd49298bd224a23f5c21b0fd50176024805ca4431a2c91051278ce2449a883c3e9220d15c61f485709feb01147fa539d822602a40b4537f872249a216fc2df26fd41fe0a1907ea7371f5440486d4a0cb089c832457d8c2a15f29ccc22104ce0b4a946c13d0736129c1d6928d09bd4e5e1f180e30e19487633785628937037420683af243a02ca243c4870936196a9cac4a7020a04b29c9d0d50c3643d28aac1df22aa07829c8c20b0a9a4e3e0dc81cca71b19a42b04ead8112020c30d82d0817b004c05e42a584860a94756538b81d610c486a53898c3611023c4c55b03c50eae01f87890e3200341d5538781d243d28f4d1e923e54e1617c8120a20b44142d4538381e202da7ecc2291fb1029e05480a70bc54e0607a846ca6ff0b7401a537d806607829bdc43126f303ac232440f8bea0ffc207506f829a41ba890c6cf22414dde16e82df20794dd60b38165205120060748800a6e70ff42075023a04618929b8c6430c961af290ac3eb07950abe0419214854f0abc2eb82a6a1c7168c9034553900a1f442a94fa785c2438a7cfc0e721a935666ac8fa708323e7a8fec13723f94dbe7fe92f50cb54db62608132a6d709240f25369810a02040db53178a9a25da08ac3c9262e0f32089c11502254d9e0479366a6b30a449ac536781a202c2131c2630bc54d960dc81eaa6c700fc1ee904aa6c30fb4045535f864a196a9aec3eb085e0f229adc43923a9477608d91dd0e5d10ae21591d4a6b315a40f846ab8d561a8c923535781224d229aac3ed02b612cc9aa52f18122037483e934885030be4978427784ee173c14053558d0a0f328e0c029004a007c01791c0a44704b491183c0a50f0e6c9019287075943de017820105ca43da9a9c4df23c61eb29a8c1b523e21d0a9a7c3ef07994d361fd84eaa697077c94481e28c7f18fc1938310a2db0b648b6534981ba10340585347812202c2981c68d0a424c0a9a2c3d707794d0e115808aa683056c99fc0e7036d4cf60ad81b6a4271034909533ba48e04ca99cc32b0662196a99bc74303694cd60838132a6670c8418c865aa66308947f2532f8902124c8f7532d8c2e1be2995c22b06a54ca63998120a64f0fdc275520d809e4832992c01f004a022a991c01d0046022a185c30b0602196a8f8c72123e148e691c8120a643491c97d531f87ee03d4232531d873e0ed298dc30103c54c6611585aea62f184c2bd47a3841e00f40a280e10f45027e09f91e6813b027404f85e2a62b12dc9855313807606d43a187450e621c64004811aa623156c1da528384324a0a38dc03b0e354c3e01d814307c61c6a986c39b0ad20efa985c15123254c2623984d0885710ac21985e2a60f0fdc23653058ea61e4a981c6170df5430629090c0a6030a5414f85e2a5ff03fc17c811ca5fb021404385730b6147d61fa91f48ab3156418b52fb82a212dc09952f98e2e1dc41a252f78eb207ba83fc11b20fe137297ac4bd022204ca979c437215d4bc61078344a5df10e41e452ed82b644ce8999210a5d708140dc81cea5d310e486a479588e61394335849c800b1e54825800507794b9e1f48439220d3f6607b8fd8a5cb0a64100802b01914b8e01f83df20954b865948569166d4b7e2538b609fdf3fbc3f58338a493187c92452dd95e214cc57952db814240a296ccb790a662dda968c5db25a14b5e1a68576a5ab014c02a91d2a563014403782b105a13f2e9588ba117ce0bec5964bf58ba2176421e8bb903622f445fb8bef17d62fd430f85311f952c5e0698b16a5a7176c0c092d184fe474413e52cf8c3e2e42966c40d01ba02ca965c17703022d8a964c2f702820472515c58d14554b1e18f8b58a55b0fdc90b52a9a55230c41ee8c42a12f4ab484b8bb2a58b00540e552c385f646b2960c147027e2cf295fc0e50132031295ec045008209fa95dd04b0d324ae63b7834aa56f036495ac091015d47462a1854923a14ace07180d5162d4ac69588b3105ea2c9a958c2f705f22e92957cc090a663032956c21104162e72955c03f007a2ea2954c3e507c230aa836c1b920d94a8e9518714a54f03640708af0a54b1c6438a872323e31cc48f852a38e62048294ec5d10bb210f494e8b3e86130c242bb52a1988614cc62742c18c3e0b025dccbb917be081c5e64bb9842a082c5dc50e587da4392626cc4d187e14bc6204c4d8a6614c4626529f967a14cc59d4fcb882e00ec2a28a8717062ee409f8fcaa53b15145a08b3b16562ca430f8b37150f105c2b48a8696432cdc2538b20a537020403f8352a533021c0448352946f161451b529781a2412a2bbc5430a9215da94ad2951572164c55f52958b0e163455d529396d62d9417c8b22a52310bc1e5528b8a9a2e32943c78b0e7d2d6e027804b16b5492606f9034a403192432a85450a8e1334265842d079547fe32486570a8a) (ReplayFast.packedGroup 6 0x50c2a46c6bd07f641ca96dc10d25b5407e2e885db203e3fcaa45c3fb0b59522604085ac9f9f150c7e74fc387f23f0a7e7c4730cde3f3a833c3f720cd521e7538ca904a23aeaa42c93f056a244aa41cf511e1a0944669547188e651c2a40c4e50d7151fe27f84f0a23f11c488f547d8bea197c2c69273219943c632f90f0a8f73eac7d184191ac151e627d844b285750ac8b0d02d0e1e458484a54418c165102a3bc6110d164f42998c045266151d601883c8a8e7047400a81cea8e319ac7e7536180ae4d82a37c14f232502f603687190f0e1cb405e83bea8bf074ca2f5305a60a0f02a36c3eb0799406628a84f09f8715142a185ae8dbf1b7c80c862f1f85406680c86290dbd51ae11281e0a8d338dc0ca8d3ea8cf143c33f8fbaa8cb026c01a54639f6a07fc21c82a6a8c319cc0228043062514065358500a8bf075c7fa945d8b0251542bd401b8e66006c02c811ca8b7164c2c38a34a8b334ec71881951d8947860dc91e1235941b6026906c8ef31b2c3bc44ef82c645a431d84eea8af1c1c86053d3a0be428a3bcc51502c610049e987790f7a45cc31d84f4a02319ec80854098d9650222a7c5ef0a9e44723ffc7ff0a714f96074829927c929e62848a788fff1ffc88e54018c1a5002888d03f222141260a281b520920d128d3d411078e445c8d38131207946fe37186e10b7e46fa9e9c23327a50d861b084f4a157021c0db475f8e9a1dba15cc2b908ae189238fc6010dc50de628890aa858b0b143af871f06f151561f782250b6543c633c85e90b1a43c23e9c5e90ada1f4c36854478802511a565c58d0b0a2b2a7e9d40708aa3f4aa29c61708795146300851d0cfe1b72a27c43d047f0fb41e641f983f208fc15451c982fa1272863c5f50c6618a48639094a2cf199485f5101814e459a815d1a123f9133e267902b23921b8c3df86290b6a4402a26c10d289702840b4534387f24d0aa24cd61032a3962a23c60b21f9511628194438cfe4112a20c6770db950fe23984e5099550f634186faa0db0814836543b87e6011c02880e920c950560a180ff282950e607782d2862b19cc18a54378a2243221bec37d025244ae339912aa86b4eac845911ca86341f495b50db8a1a436a8ecc3810252449ca18867107664762a19c0fd0e3550161ff87d8a4f7150ca02466789fa49ea2f9c5f30ccd4c6e0df931aa48b013492247f38cc21fcaa18c5f9070204a489381dd04fe19c41d980b505bd50be09f871aa78302949e0542d87ee11929efc68b27bd4dce2259372a8571f1c29a54298c06113c31054278bfe1882a12ca330b262902a08c6912821508e1ce83b4a51319bc944542188aa17ac312541f8c021882a0ec1bb0f114f562fa93d4a8371b2c11885ed0fb149be330926e9497113c22a8a4a930711544c15417a82e25faa0cc4d70a69505e1c0891ea82b44a408e541389fa42527dfc5071f7d50461e384d084b7096c13485e2a4e308ec938540fa02e4472a06c5e90da118f629d863d2239502e1fe8621221e108aa04c2330fb915ae2c6856aa80f19dc822446988d2427aa02c545280716a462b5401871a4062311c2b50c454ffe07593068f973f543e547dd8c1e0ff43ee53d388024f4a9fec68f0def1bd437b86170a494fee2fc8316a7f3175c13e53f783f20cda55cc59315711fb61b987eca5cb086c97253f5814e062a9f9c38722f14fc607380c6a30f0e1c8c34a7d94c629f42268ac29327264c4c353ef837e196a8edc2e323b54fb67c18f870d323d724c9c9b1089a264a9f5c3050cb54fa60228043062945f60b1851722fa13ba548c51d15214e6e7db84be8fdb4e6c3f653e79a7e067476653e584360b2a820c6cd0c324102905c08324154f8e7c28d3f035a38da9f0c6ed06d94dfe11d937ea7bf18442bc53dd808e01142b253db826211ec08b53d9829e413a336c6890cda0d3435f53d78efe168293fc66924fd4f561fe87d8a7a7183c3ec53d180aa015c2c04f318bfe3cc29e7c5f5279b0ffc208456d8bfe163433c856ca797163433c869c8d0314f434053a9889a4dca1aec4f30b860d72340c6810fdd08e616e82388b831844345857a86c31b2c3dd87c10fde1f542e08360847308e49d441c3847e07ec0e153c9808a010413b53c78c320e547d94409881218929e2c03102d1459e08981688ce319c48b353c39a3206b46fe53c1873e101a8c7c2e1231d446e1bd911a9cdf39bc7574f318b1a188a737ce6f03263cc2566c5931599466e1c9919a9f4f0e3c7d353bf82a204ca9dec22905a54eee07b82d2a7730aa482882b0a76f00b406345618ac23ef42b253b581d20b4a93fc56524fe077a87ed09f08e2143c87e880ea7671f743f245518fa21f3c2a8824f0c454ec60a78132a75f160c31153ad84823ffa9d5c5ef0cc61542807c3ff201e44729d4c1d303850b6e16d90eaa74f08ec13c53a5845616ca9d1d18b0bae4dfa82ec615240e07fc2c1905ca74308ec934539f85c20daa870c3ff21c145e692a905f22f148fe16b8371247d4b4e2e492d2a62704fc98941f7829207da342c5450d0946962a291a4a73b17749ce5355a1ca4d529a9c14326a54ac603992b0800b013c002523d828248f285cc05721711e6e1ff879aa51b0f64946449b87ba126a9acc20b26b143de7f990f6a50f0f64943522b827248aa907c22b241d486e1fd921aa17f)) (q (ReplayFast.packedGroup 6 0x2ea41dc873118060bec0bb818116e62e34955c0ff29b50b2e1dc92030e6201449618ba925562e3409f82cb0082026481480fb0312300c917c2fb02390b2e01d873f17860ee43a4920325862ea410290ef009a4aac5c6813f15da48bc60182cb049205e4a1842cb97520814074822705960a0c87352c380a2089c1dc87210a861524022857703c246ac175824915da47c495a813716e64b6c5ac52ab87721d2439f8bc317520604576924d8306300c917c2572585480e61580dd01c22bb40c08b8c8e7f43bc615821d1fe61cfc07180d717ae0a6458850ef87a643ba39fd22f06462d6409b821d1fe60c7460e94e9007617442ed904b0e7e53cc90182ad032e4cfc5c6522f843a3fcc18e8c1d06462d649178bd7053253c2917c5430a8a083410a8ba918624b5c2d443b987720c8c18e8b59183a065c0d18b8d236f05bc5b9511ba46e15a400c83c09f8708ac35b8fc2a1df150c2a28c2b07c64aa461686b726310f462a185450c3e536461843b997861d5432485d107720c7c1e886fb1866538c618820b21de07ac0dc8ba925ae1c02877cc1d0c92174437d838d291d0f4618f8c1d0eaa195432b864f0a8615142a383d100ce04fc0a18b8d185a4d5497d8c29005243bc61886b707f64c62877d3590ad22c440f880e7245d0f4618f8c1d0eaa00ec2a1854921de46dc9558c31299253ac92681b9175201142bb822303c20c1c88d8c0307a22c4406a80d129d90f4602985450a8e4b6c5b98357138e15a4614843909820f42926d24d03de07ac58885690506032c21c8c28a55743bc18f8c1d029e014c0268755045653bc5d481b9249a07ac5888283051603145eb801d01324c8c57683d325561c52a77c22b0a86152402292d701163f0c1e98c2b0e2a037407194ed95da46ac5eb51b78416538c61850ef8a86151404191b7041643bc61851b7819e020c18f8c1d009a1d542a185450e2a5324618931925ae1adc5d48c2d03720f8c9268c2b01d62c421dccbc3009a1d5439e803b0c92195c32785450c822d6419f813701fa04b424f94f717ae081ca7c8c2f240653b404180cf29de42e438a8b1118520a341dc91b6a9db53b40db8b11032a2e32901c13701fa04b424f86490cae193c2a28641010e057485c8c2d240630a2a77c6490cae193c2a286410106033c07590b929de1c52a76c1b7171a037c0c6871516e64e2c61592e929d953e624f85450a8e12942548c2d047e30a2a7bd4f7162203a414e90f516e606347ee8b8ca9ef0654a7ad1c7171953ce113831d1fe60c8c14c8c1d16b253c60d58b10a9d701341058714a9d301340258bc306462d62a71c5430a8a30cca6cc6b30b5107a60f49061068205348e952ab81ba03446158b1100a23f627f3cfe7026a05148308b8c9fcf0d040f48fe723a5439e02690e69fcf3f9ca71804304120134029810720520234a7494d921cf2ea495581b921cd53662a1854923562bb401c907d29b153a60f486570c920d0419b94e30296033ca7581b717193f9e2a1854507a641cca748b5907a630c495483db01ee30a42358fe7085e30bc0d68b10a9c70d04a7294e2a9df30aca76c3d7185153ae06980d916222bb414e8099019e0312a74c5430a8a0f4ca649073186153261e994c907b6539ea568c28a9cb195c320949306224742a71cb35028208245d481b905f207ac38e8769068953860a08344a9bf060457654dd868207a409591d2a9b704fc08e54d9a92209240574589922e16142c49034a9af034c06f8b08a9ab161c2c28a3ca9a7534c0c6818f15fd523632485430a8a1904a4686baa9a72d2c0d08b02a92b010c2a485470142042401a513582c613fc89a53bda93e4ef2970c6570a8615243209461061e0c448d5949497972f2c27087ad0e6204749708b409297252c52054d1a99a30daa65d4cb171d533e1f483b4a36b46d41f383e5187d46d68da8c4ea99b310c2b48bc8a9972e0c2b48b968aa717bc3318553223953261f083e718592eae614854d1755531e11393baa98b315c619854d1769530e9458b96a957176c32b94aaa983150c2a283f921dd1f2e2f987cb247d52462a18549292152fe5d78adf081a2ea2a5ecb85049e2e2aa5dcae91806103460454b995ba2e141288b8096932d24580819516c552de10f82008f1f17cc3c788031f8d52d65c08b8705ea2e2aa59c21b1fe552c61eb871aa03f020403b901ea95f2f445d0825115c940661078213173d08b6200901883eb07d411654ad8a8a151c25c83cc973b2e742a68bc2a0e3150c2a39070a9574dd41b554a98c92195c2a2854906721fac8e9528ba5162e02957d2af1715412606f9048a94f2b645ae840d16b1528e0a38a7085fb0b5c1b982fca91f1c0ca47549d80fa01d432486550cae193c320817d02de42daa47d48f1482527462b8a290a8619542a286410b5243bc35b83f907ea4724628548f8c92150c2a28641291e16a438186bd07f616b411294a2a94b2ed45f0825115f1528e32b8641091a0c4c4c094a1976a2fec17c8b44a93f150c2a29489810652223afc3470ebe46b2a4ec5430a8a5274519494b92960ad4490549d8b0a28eaa4dc61f17c1526638186baa91f1c0ca4754978c92195c14e8299066d525608390b2a927150c2a48265292308840f052cf972e4b3c5c2548f8c92190435d854318ae50945225431971a2bb45b980d9027e) (ReplayFast.packedGroup 6 0x243604d85d9076e174405c84490882035c02480470bb6195c2a185c90a92151c0c0848902de060c0be80ab06d60ed403a808701120fd4a4e803501f6241c830827c920f195c2a1854903c2473c4868931174a2ec4483930f1f960c8c84b493192d630346098211261d243656b8b31164e095c483893106e624324b5c2fb120f25ac4ce8375120d29a6108871a8edb315ca4d8c468a9f41c402385d10bb2195432b854500ae15c47ed90b30886125c2608116877329a428c42cb8cc6153a160c14d232505fe029810d0ed904661f694ac8137026c59a854507722c4424f817f185a0b042608c29009e0f640b9818702fa06145b98c03171a2bb40a3803901b2046495b872320ee1c6426e8533185630cc1658be906120c8c7ef90968ecb1d945124b1181362cd499a82c196b2026c59a817d05822e3248cc05122990b0604d8b35031a06545b982c116211d962a1854525290f4608392fa877330bc04d8b3502e605f45b9819317190b06028949483d315142a3946c82ff026c2468b348233092412b8253175252445eb409b82fe026c5f481190426083c5eb94e5175105fe0bf809b17d205040f48b5901fa0ee457683d1023a480c16043d181362fa42a1854905d60be417b8ba9180609c40f243b983d22d6407e817f1856026c5f481410a860374160811d05d60be45d4831723a50b0607e804b1856026c5f48141007615142a3872f0e6a1cec82583d307ae30a41e6849f025907a60bf8c2b01362fa40a0803b00a60f441dc873503d21d9458880490e2a1d241608ba905f24bfc08e8b7301f600540e5876d15da095c848476d8a92151c0209464858305fc61581e907a2026c5f481410eca2c441dc87350232195c32082c105d60c4408e80ff02f22dca160c09b023253945eb804917d2050401d85430a920c5c8f681e5178630c412482c08ecb05fc61581e907721cd41e8805301362fa40a0803b0a8615243b28bd70eda2ea402292db16e603fc08e82eb05ee0c5c8f681e518062f0c618824904e253ac576872107951db61dc87350eca2f5c0bf8c2b03d20f44029809b17d2050401d82f925fe04745b98009002a4b6c38a80410e922bb412881ca8ecb026c5f4811929ca2ea497f8b73292e4e1a0f4c09b17d2033c07180d701ba03845eb8b1115da2e340f4809917860a6406243b982fe480c1dc47278436162614c8ff2877300ec0bf8c2b07a2026c5f48141209601345e1800901362fa42a183b9062e2ea417c884287a30f4c1f183d729ce30b21dcc2eb247905fe0bf8b7301fe026c5f483b905d60f421dcc09b02fe2dcc07f8be907720f46165923c8797024406d80ae877305fc5b9809b17d20b2c0a081190076192432a86570c9e150c2a285490a8e190417c82f71752300c02294e503c647b401381e5062e09c45eb8089186209245e18aed01b6013495a87230e324834a648c29252242da0bfc17f02de2e320bfc17f01b2034c5768b11008201449c592db185e06645ac417f81362fa416585430a9205fc17582f905ee2ea46018045004e079418b827104922f0c57683b9015e0234814810d29ba2d621dcc7230e4e1d941dc42cb8a861514101821718620fe42d6417f81362fa40a0817f183a00ec2a285490a8e0b2c391876107962ea41e887eb17863f9c1419387162206740ca8c2f16b24c548f28c2d18520f64836824905990f4604d81190cae19041898ba917d205045eb83d10b1205dc57645898076094405791f1103200448f9871487a3176c2e4827b02ea09e21e5c09b0232150c2a494e517ae0f2c0f2831704921fec5e182bf05060a3487a8b108797026c08c8be9028200ec32b85430a9219041888345247a1dbc004800f01fa412c0ba8b5929922bb461880af049251aa165c09b05962fa21dcc09b17d20464a728bd70426050401d85430a8a15242a391ed03ca0c5c0f18c3104922f0c044920d057e30a414683cb085e2c42165c76d29c10a060a0828082ff067c0cd8c2f27162c4204dcc3301360ee45c6813f07a205fc01d85451fbe30c45eb821501be53a42ed85430b9215140bb817915da09f41658589123142460bc8c028e7f023c05743b982de0f4204dc3d107721cc42a185490e7e2bb4020809b235605d45d48c0305f605b45c6813f023a03ec07e902900a62d6239fc17f07721c848e690911622023c39f80aea1234734877817f298230c41e883b90e62014496180a1175208448e38b8d027e47c408e824901f603f48148b59212253249f2828321ce2f0a8e6c0d929e946de14e90f4a1df0bac2bb8ba905f6300c0bc83d08e7f0924a6343d187a20ee45b980ff0e62047a1e8c3d1171a0bac2bb8ba905f6060c60143d196e60ee4398809e82ff00ec39f8bc3009a480c0bf8bd7040e46dc5c6813f07a20a0c1468b11257e47348db873f178605fc5eb8207009a43bc01d8aed059650c28e6c17f17ae1cfc5e1803b009a0ee49018207236e2e3409f83d1051a2c4402882830e6215242a390f5014201dc01a80fb27310f4661583d121de43721e8c3d1186546de0bf8bd70772480c39094df05964ad48db42cb8a8615241248251239a2ea20bfc3b90e921cfc5e192030e420b2c588817f15da023c9638b8d015e0924a48924d17514b1e1658b1103363074a7b92c682ff0b2c588931902ea2dcc0bf818f17194c662a485432356)))) (q (q (q (ReplayFast.packedGroup 6 0x151407080df03962f6c39394d11441212e3a281b501791e6e01d803d0072254c56b45f190620c8c5ad4589893e02f40a3809b20e230dc02784a716ba053c8c98b7714da125c59d454f9096026a250c09b0a86151ca6780bd028e026c83892a109422bdc62180e1236a30ec02780390e2a1cc4188849706062d0424f81032732053c07d8132894330ec02780bd013641c462180e12542051c8da8497168200ec2504311813641c48da80bd0a86151c2c4899b0a9e0c446278c4315ee4a84070849716820ed401d83e91876013c250c3030e2a040c398817f013e2df2188c09b1336153c05e858920e246d42a18547092e0c445f98bef15ca2cb429980e100760ed41f48beb009e0c0c38a84a70e622d5404f817f16d50c4604d84971336153c32486410d7e02f42c49071236a150c2a383b507d226741888c3f167a2bcc07081770e3603fc5bc43118cae150c3208699144a14bc299929f15e230dc0bb818925b2302418880ff05ee263c4db89ad26a617c4250879a933b026c2a185470c820ed41f490710c921afc05e804f1872267461b4a6d81fe1c6a4cec6990a6628924cdc6490bb6195c2a185c90a8a1524101899d042a085c108820b17a22e845dd81e303c2524ca7280550e4e266c7f7499d8406150c2a48bf7042608241078bdf179a2ecc02a872703c6524ca7294a9133705cc970454f8a9e02f406c809b20e246d44cd849726262d024cdc09b20e2266c2a780bd01b200e42c491b510962fac0278a709337153c32486410d7e026c4cd899d092e2cf24cdc54f017a192432086bf0b12026c83891b51096266c4cec6991449266e4cd8c388a9f02f42c4809b20e246d42a28c4d2542265c94f854f17e6085c4cd8c391fb613049158b5e9337085c05e80d90072150c2a4804f241a1c543918731273204849c2800f05d62ec49b580ae8a9f02f404d90712542265c94f8c4d01b200e42c491b5008e14cc5f78699042e153c4cd8c37009e1c5403687310f3217442ec91fd09be2d7424f805325b61104292499b817a026c2a28fdb098248ac5ae454f817a026c8388c4d01b202b42a292d9133630dc2b884390a9d266e07f804f0e35265e24b809a932b150c2a285ac92ab08ac826421d8ba2176c2a28549043a08047f5831d01ee44224a9cadf06122b9222ec3e308ba41a426e490781be03645714831809e01345e247f1a106289a2c4c14707e705145f9426b84063fcc84b41cb81c22c5a081cc4f25be30ea080c087267d02f6081809b017a2c0c2a1854724ce41c424b8b9717220f9459281cb15ba037413581010282050c5c3943b172504060808b810e4e2e0c0dc804d172e084401e87150e620fcc8f38b6287e71c9c5c180e901424912135cb9103962b7406e8b25172e0f940808b81042200f402880470bb6172496794b904f620c413592db12d62d2a135c83115ba2c945b192b50e4609ac38c41cb964a072c135c14309122e4a0e5c0510a8e15240238099006a03ec5928b91172e04045c082110cae0fcc0718b850e4e2e0c0dc92bf0b124b6c3f8826b023a1cd43a681cb0492470a135cb2517020bac17d8b8b04d60e0a2c4cb810e4e2e0c0dc80fb0132039459286550cae045c0ba923117161cbc91743f387e601442a38549008e026401a80fb164a2e5c5c883e5020229a45c043f38a86151c02794cf171d04065cb8101170e41c4324864109122e4c35f869907e6125ca7243f3a59e28f2080cb9720e22e441f285430a92151c1118577061207841758307164a00ec2448b93028604048d583b5170a0fa496580e3042a2e3c0279414820300ec12483e50bb6172456e827d01ba47c4a758589170502f604d80bd0202040e04d85430a8e0ed404190aa8203151420a8571171e106408140bd813602f4080884b171d040604d9071013624c40be81810172212c59b85d90ba2110408080d70092011c2a1854715de023c1da807501120fcc61c8143293a05bc0c190b316ea52ac07d91e7120e1cd41248725015d212e2a18547299d04062a18547299e30da05ec09b0202040c0be893120e2310c1ed85d9076e174405c84410bb615144ce8c21017a212ca688bc905620a444aa484b864606ac5ae40bd98422cec01d8c4307b617641db85d10172110402485db0a862fbc10b814110962f6c15692b3051e02f486e858512a5212e5f78b3b1886011c32486570a86151432094e5175e0c4c17c8997132a212ca6685870436266c35f83f320e9267659d85d90ba202e422086570a8a1524320899d0fd653448e38bef29ca2ebc18982f9132d2676621804901722f6c9598215133a25ac18f8b5c933b12245f78c430c92150c2a28641187e1afc34c8a8929aa2a124b5c1372865243607a81a115b21a060a681b68aa7150c2a29072820741c45c84101876e012405c809b0c9217442ec86550a86151422480d707ae11044868489172624c45cb849702022c945a584cd0286129ca198a6d0b1629ba080c90d013611242ec83b70ba202e42208931172e12245c986490a86151432081011502532c1918b870d7e1a645424101813611242ec83b70ba202e4220890d092e2c942448931172e2e4c56880d7009219242a2864102022a2ca658587151e0c8c35f4101828600ec1eb8663223a154c4018211261e01b400b810302021e1c1df8681268924c62a1854724cd) (ReplayFast.packedGroup 6 0xfdc8d5854f0f362e04a618b8303122e2c17d811d23be4baa0e5c65500060e9c320849c82ff060400a4065808215242a38918802b04ac00183a70caa19040bf80db071200548e48b84802b52a40bf80d10256033c00a87271fba2c0a00ad4a9088a153c1c481cb03d204ac030806500c6033c001846b1fba2e4c5c194cb171e0e6c25383c124461e5c00a92f688d752a409580cf1fba2d2a0e5c6490caa072c2664389871211160bf80dd02562e440678fdd02fe037406d94a917b50e26067933d07ee05fc06d80d10256033c5818b85071210c42354389894204ac2a7872729962e5c5c7805116960fdc0678003074e192432a85430a8a2e5426884a9154a233c9459065044253940ab906683970fac900417f82562b740be817f15de072c57a8ad902562b741c4816f15b50e2606781a303422bac56a84a108722bc406580e3053a2b8a0e5c17f15de04ac56e80cf0c92195427b81cb267a132a0e5c003074e192432a86570c9e151432090b907da12720bfcad902fe2b5c07e81cb071211140d68ad4888b12a4001839b00c2019406790d5082a0ef43c3874102590e260d28ada839704ac56e81cb15e2038c571838902b252a21c4c12b15ba033c0db41cb95ea04ac56e81cb15aa05fc2188003074e1954320931f0939072e06b8af102562b740b7890d15b505fe095817d15b904ae06c80d302fe4a9c56a812b15b2072c0c68ada83974e2c0cc8af4825703640bf812b254e153c57b80d315aa1c9c57084a115de15a41c4805125b6072a1c4c0030a86151402288f10a9a2b7a0e5c0d902fe2b6c0bf80d90256034c56a92a70396064457541cb853a43140c98af482ff04ac07080cf02fe072c04c817716ee154c0c88c20868b1dac1a2417f8a9204ac0698545071211143f58b0f0b1205fc0c88b008b132c3c0cb8afe888b034c1c484450eca2c4c001812b0a9e2c6c2a4854323562c142a6806500c6033c58385690b12212c2d087d70e92531c12493909097089c2e885db0d2e2c7416882b1072a1bfa2c4cb19163619242a185450c821afc5858699158d11161fb87b30006034c1c4876516260e6c095854f163615242a191ab160a15340208065019e10544258053088a0fdc0a8808b075a086c3c28b070f224c32222c0d30712000c1d386550c8211142c4484b882a034c58980030256153c58d854d0c9219542a18aff10960fdc58c84cd094e06cc54e484b81a62bfc001839b0256153c58d854d00ca212c58c84a7077a1e4c3a983ac9097034c001812b00c6033c3cd8b07261a15a43cb875923651e6e02a906529511d961f58d288b13061457e44a1885e12821c4c177071115de00183a7175615a45ce4389813204ac1c49050894315142a3921487130264095854f086212841c4819316f90e262a4812b0a8646ac04c8415086210bc25080cf03261c9c00186490ba2176c32b854516ce2d945ba930d0372154c2b487970df60db45b889c70eb2523c1c492368aa70a7406244a18256033c2508b7a8a9f0fe42a944a18322031414e8c22876b0e6c1de412b81be038432a865729ae241c5ed80510132010481483b5025605dc0c28116876b2d4c0bf90f316d2064c5ee409b81be06d2001c09b0912000a188c0d9013e040e8d09346817b0f5c825401787b6412a007c1210e624cda001c09b1262026c83880bd03620c440018017189e003c25092d70e0e314200bc0030622026c83880bd0a8615242a38017042a084408183b507d215dc18e83230a9e46ac5ed8b5317b214cc25392268aef150c2a48bb92356425a081c003002e082c4cb8311013641c405e8577179214cc0814577817a000c00b82110622026c83881b1064615dc6288533175e4b5c3834577863a02f4250854f974e065c5a744a1a5ae1d92081c10317722d440c68b67032a065c58383571781040e03380630406150c2a4832316522b8484b857703c20bac1249350802f265c001806700c6080c188809b20e202f42a1854925422d0400b857703c20bac124810326a22bda1abc0e9236d040e05e83110006026c83892a1002e150c2a4854723560ed45dc83e9244e0c8c0814017817a425c18e8323184a065c5b0400f989e08445d840038136125c001854f1872003c05e809b20e230fc0708c4f25822cf401d920d1095003e001809b20e246d405e8545189a0d5c579800f1fb6130424b8b5f24564a7a007c31106820d5c3cd800315e6026c83891b50be230e405e809b20e230fc07085430a8e0ed424b808725824a7c38a806d245629b439087870e362d7c96c800f002e464c058849f08964d121abc0bd013641c40018c3f01c20c448da85430a8e125c960929f076a0fa42f88a6d02ee4b62001c0bd000606cc05e80030a660c4404d9071236a153c2f8814706ae00ec38a806d0e621e1c2c48a6d25b212840bb8af0894330dc9cc922b002e2d741e0832329a10d5e05e8003013641c424b929e80070c4404d9071236a153c2f880bd028e0d042a18547076a125c043895300061e6c181849f06ae2c848c98b2303220c7c59943578be2051c1a0879b20d61a5c38a873102420bac94c4003813641c48da854f12a6150c2a383b500ea125c18884a1017a051c023854502ee0624a55931316462cc44cd800311d6219c47088e506e60d5c2c38bcb063a2cca4cdc5f12945254e04d9071017a)) (q (ReplayFast.packedGroup 6 0x11684d801c8087226c00e8045008e179491287648043128400ec86b0f1e21bc2a88021003a112c474401d804223f42fa88410cca1b14307807700fa1e3c2338589003a007c064807b01762c5486688050ffa4f54a0482d110d234cc1c882871a85008644d85eb10821b1433286d1089a17ac30783fd00ee01f43c784670b12007400f80c91082008403d88050ffa1e843e786250c42160c0218425162a0edc3ee93df050a08046964043889a17ac0218045051e0a2414687dd178e307c59c8bad063a0be45f648238cca50323c7c0410f1e228a40bc5e927e5202e1bf82768f1f223c44d878f1082007c41b85e9070a45e41c8885e8f1f4c0c44d86171f6613dc420866510e621ec864886a8dfb007c1c388368d8f3ce465d82571de9188e1948fe080cb01947ad82fb1b81162602088a2897f1f3c022804727ba158c2f293ae8083010444d406585ea0192205c037097d01063c7801f0086011c020840b0ffa3edc41c88ad288a22a43ca882f1175102e020878f0bd21804a06911d0cca102c40987cf003e011402388391166211c90e91270b06188c411440b808e010c020878f281a197c45d87950c52162482240418f1e17a436d807700820114023807d08da220422a88350dfa3c34669840b100a44e486688170dae202c47a8257224e20ca205c07700fa1e3c23680411102115436d88350dfa334c0238f93081601147868c450c0220b42f486c7003e1f3c3ec86210c4a160c2a6921d11ea20ec14384be906b22043c78601105a511402180470f2a21ca416c4550bd2007c02280471026203c3e7870f0c42189440b86d70b060acc1b7921d279220ec15a882c8f1f20d442b8665003e20f4306886b11d243343fe8fb7109a234433f878e909b007c41e8043008e1e544178a3c906b20d451e865f0cee19cc00f883d0c1a21ac022804711d2433446387fd0b063edc90e86dd132e23cc2818953118920d600f883d0c1a21ac02180470f2a234431988dc905f19dca0048258cfe140c88646df86ea1b7a405c65f0cca21623c7c5030db9154600f8836894319cc84e4079a08a00de80b940c803f226c03c8047006e010c3ca85510cd620bc2f4801f21361b5c1b78fa7210608dc95e85f9110d01e62a88037008e010c3ca85ef223a007e03d807900ee01f4250801f100a1ff43e78fb720a61e3c447860128861c7c4128385046e41723c7c01f119e510c47c4551806e011c0218795213601ec03c807700fa128400f85510f1e414c46788550cfe199436e88b5219220d23c7c0372136203c387880a8aa317dc01b909b00f601e403b807d0942007c87192070b061e3c409880f0e1e3f1c42b88510c02198c2a890a28f1f22dc3c788572886213245bc8f32886233241ac01f0c022372417c045008e23cc2b285f9105d20a6025896a902f198c866480b9f8e21023fcc6010bd24432319c3ff21f900de03d807d006e152c2d98633006e007c03c807700f601f42509207116a414ca0788be8d370b64a30463390f600dc319869b0cc2007c03c807700f601f43fc88c311da433488f87fd11963edc3e488e70942414a3fcd03111d91a6e34d889a8d3b467417087c903fe1a4c3fc469b803e13f401b86330cc219dc2a5807b00fa40c4864901d24b6414c46285b3123118ce00f86db006e289445d854b00ee0114023807b00fa28f42d9846d0dfa11544058fac849b18cc82240379336007c36d86c700ee0104022804700fa00dc51288f5117619bc2b286fd0bca17e451e846d049a20ca01bc99b003e1b6c03b8041006e0114023807d0cee20d440b88e3115a19bc2b286fd11da17e4474846d0cbe20a4300902522960acc15d82bd10061ff4a4187c31f6e114c34d869d280e052428e8302906b007c33b899b0db601dc0208045008e01f4443866f0aca1bf42f285f908da20d445f8823116e197c8a58601204a200c3fe82b30f863edca41869b0a5a501a41ac6c7008201140238835118e23f4126c60108aa334c7868f93188a1884205824d2765231e33b8043008e197c89c88030ffa1f0c81f869b2022134c24e846f08e6504c4634835906a20bc89c8601136f1154939499d89fa501a4cdc045008e160c90e8886932f141ca2049538b06164c2c3891991a245fc51a48e188aa3eb2432c53b20f1007e00f88a28b8717a436b401f8086010400f801d0b8621941b7818b11c205a2432c89b11c221ec440886502c6217a432c4ff0db221943df8807232a21aa432c4ff09e213bc1ff88648b8701e403b81b689df41642e184ee921b17d487049078352068470248f19a3e069467848eb881a4d9a472ce9d05f63af2470c39305c2457246cce5f1a2e37ea433c21110970f84915479b8bc20ac23b2c5ef0bee20b23a0c65f24ed16262c485030a1e23622c4c8c709fa232a268c67305b24fa2250c4a1011613dc9e3887b0a2e228a250c4f7278e128446f84ff11dd12a602a80530cb2192c19f44a18a2e142c46d444581d61112240c21f07de15cc2d6446b87d2508a222c3eb085e119a1c4c03900924a5a0fbd24b23be4bfa0f4c4810926196a0bfc2132091019617c8dca802b04ac00a806503022d2a08ec69903ed045e9598b0901ae2f6a032c015030a00540bb81cb002a01040958061019e000c1d386550cae150c2a4811700ca05fc5928b0301fa035c06a8b91170a) (ReplayFast.packedGroup 6 0x414c2f7866522ae18f416b83ab10061ea41b7818302f220942fe860d0ec215e41db84ad0346065c2938e628ec325648cc89c685db18f416b911d100a1f4440185ef0cca160ca1a85f30ec20bcc17687a713b60dfc49947a79b9a1acc6dd47578956093c239846f0ead1d8687c88648eaf281c3ab89a7130e18cc30089b08eaf1994a338a108517168c14544ab83d611f42558757144912ae12781eb08fa12ac3abc70322e11b8633f8a0513d218a627e90c6895711cc2378a3d095616f6314867f057e2a5a255ca1924b627d215fc4fd1f76199c8638a52849f11cc12784ab057e27da255c50309fa2a6215fc64308de192c239847d03d6093c15f90950f7e20542da9053070a28343258659213e51143068a3512ce07fc19f42bf95322ad4559867f0bd6115482288130f9e507c2c1828b8e061ae2127caa1155a298c1ff90fd0c022b0a0f5c1eb08de1964239824f0dc219dc1458811101e20543d4902d0e220afc26b8537095616f40c687e28b7b135c2de46e18a06143c55645bd94b63f4c55942bf955a4254531428b8cee0a2c556850f213e1b84306838512c645748be89e2851719dc28186dd0dc218341c2828b12be45741c589de851719dc28186dd0b7a1b8426b911109da1f143dd85370f52065c255424f9532295455094130f7e20542da88cf070a18344ab915d22fa27620f5c47303d62814127865f101e1c3c866940d14ad093e32f867708de2844281824f0dba1ff48d7424f8f4e197c33b84d70a0612ac88986e1032e14da0f5c65f223e11cc33b846f0756281a00dc24f05ea240a008c6950d263f6a006c251256d002e14580d9040e49ac15f80110ec21d5c0f54007801a002c0048007003647aa474c0fd2591239e06892b491c700e406d904a91bb039c97444098bd61f3c20487d891a303749a348cf8cee13f436e435986e60d623e4d30302650066005801900da1e041d647b9a692103490f477b93e60ad449d46e38a8619a432d463589fa16d437086e30f7e46422dfc5f927190d6e31d835a8b6b13f440a871f100e16fc31a87b90dc21b8c31485b50c1a1b444b38a8d0f922aa231ac4fd102a465a2dfc4fd102a1b8c40a880709fa16d42df918d0dc116fe27e88150dc213f440a85bf0ef618d430488cf0e3e2792467d19912c9231e0a492f8916f027405b4479887a0fe492941fd8d26184c9e89039078e45fc0fe88b708f2101488b844701d648a245bd17f2072087c0fe83c70d26184c9e888b7098e5044098815110f6231c22348cd8d925012465c039007a00fc78491f71999104e01c803f0bea104a1e5c9bd06e625b210ec0db040e41f41e5401d803a0872463c01d20cd231600e92da918700749ba48bf803a52aa45dc01d26c122de00e91a6916b00748ec48b3803a476a456c01d20dd22a600e937685bf007416f48a3803a419244dc01d1fb1225600e9118911f00748d24479803a11e2445c01d216d221e00e90b29103007483a47e9803a1fa243dc01d20790b3e00e82ce90e70074814486f803a3faa435c01d1fc900d600e803481170074045484d84a22132434c253049e32b2203ccc704a23c0a054c0a9080d217e00e94ab1075091e00e91190cb2091c1b38161070a44fa42cc6190c22080242bd0930356066c704401b8076006a05ec04f017918f6331863c90ab0fe44ca42fd8cca0bf2428c0e71fb9213610291e08fa7197c3e94847826e4902420c0ff2591128607584a0876b0f541da4077880a01da2a9c0e90aa51a761c7869c907b08149b242e585ca4f6a41dc673224120e63399258906f19cc931430f8ce60c3a266c473099920d633991c08fe719cc3f9463d8d8a18f2419c6c527a91fb633287ec905f17649ce482d80aa4ac21d5c4fd1f7502c62f593a8803f00741fd822920e9004e20683ab0e4602c40038013003d20861bd85732171156697a928486f719cc2ac40bd81c202f2143c40d050d06be1bd8ed11dd206bc691437b86f63e340cd8d6086f7067c0ce8d4486b31c3c3bb82d724aa16e41ac42db803a0b6c1bd86730252059c7e881d3059d0cfe19f833702224ec2404c5c70b9a1102400c19b03563802266c05700a6139434384cc8fbb129c6ac478f9c8e106472643bb8fc2430c1dd41f7837207da21dc43b086e178a189c67306251d960a792f523dd1bf62ea843b1001154616c85508d37094c1e54589803a4d0a2a8c695230113ce1cd83d5075913461ee803f01c2051438a44bf8072034438644a1885e031a233c0d901c2334a212d3fd0a4d0ce62398687211d0a3e04180810b610a2619a917506710a1e06c9346850b00ec01c8c6c8193180c3e787a1089a502a05dc6870cd6520203ec4550fc213e481f87c5283101ee01e91a280ef090c06180aa808f115422689d4808b1dec3ea87bf101213cc2db86d680870074045906504521aea020c01d01ee3f6483286ba804300740299086803f00fc20683dd21f5007600e869b0042217c02086350dfa007a020c01d09a20dbc44d80430cc617bc36988030f86011400e84d105fe0d0444a80411146226c02186630ce62204876869f1116135c7f0847310e5007e00e84d106de008442f801f106e08cc44d804327a60d62021c02110be00740238043224e221a021c8210086011444d83750aa2226c00e8673110e225432f888f0da6181415a84bf1009))) (q (q (ReplayFast.packedGroup 6 0x195c8aa8312952715341288916952313e4a154017809e005a4a0c915056a250204dc13f0242400404d400f827e003a547c0df01b63262546c61f0566334c7c0869b0c1917be2f782eb14b608544f24a8b825219cc0c48a570cb2458a544cc7d193a2a161f08828950303ac2cd45ef8bde04a45268a8094ab03d452a4a818ce6367459287070e061a0c35f847d106d2956236859b14a929be1f392ba8bdf296c10a82eb13ca29bc52d8a4f0702187c094867315021c1c38185ef0d061afc0c681951b0a4ffc66e4a819bb23624231818f032633b42188ddc8bdf19cc38387030d061afc27484e50d9a11f42f786ed14f21aac6b281931aed29e659f8193164517be8b685ee8d571aac0994a6f82f2293a535cdd91bba4e2c6764a5f832e339252dca4d149e296c7618a5f1c5e06340bc8e7e94bf2fe45fb867302f239fc0c881931ebe3dbc19893210d7e1c1c7b94a5b94b604ec1098a4f149a04a41758a5f1b3647f439b877106961a5c3838eea94bf084c0c689e502f2361a52dc21305d627945268a4f025219cc5a08b431af2366c0bc8d870322373c1988551248e04cc0a8866d0e0e377a52cc73109a1295e694900514ab0fdc24e4a539a0a37c40c78e0694a30acc41483d31a5218340c68fe2949f0b648b14a4d85b2060c8b14a3581222652510c14d267d23ce3398551066223ca503c7230e66047a4f2c141247604824f1cd9b1052381a2eec3ed0972054427544cb899617744f144cb8bba132c366850518a9132e2ee84cb140e279462a4a078a1631522eec6cd0e05132e2ee86510c8e05340ad84ca8bbb17742e9933f0885279636684ff14f1278e6258b9b0a6231524f0c3dd25e1277e66a8e971f2a3e8404887b987ba0e6c3dc49dd809a012468949db93b6277410a82071e3527764ed8f1304163cca4edc209042e084c78b49d99e3a081c79a49d58416085c75449d39d56082476149d187ba023c3dc49cf947a11542278a4c919f13f48ac88ce938f37a472f81951a1926b64d681a70322068c67849ad91b2063c0c68cfa90d323c4434818d0326340a478c9ad10d223c24d6cd091bc206b4731499f9fba06dc0ad86bc933711544874995a05602ba4c2c1410e3525ae6df8dc71b42006c6d949679f263ea46ec8e51250e3e724b2c3a505bd106669b84191e91258ea3d841b082e354a363c20f04263bd234fc3dd0025101e3638caf080d19ee6768d89034235ea2cdc3f108d914de33d84d70cbe503440188070f861c4480894190d3e14dc2cd821708b6051497c4961874a00d24afc163207e3f548988fb892bb19cc2a2869323f5256e0ac80f50b111b7e11b85430bf2178a118c2310dbd256633993ea92af11cc271849c92a70fc490b4951837a077a49bc5d30bba1102499c5d90ba21102497c029018924660a082f928e5241e01d92a491fb156c9be931091f3039c9778439276d23d638e879122351ca63c38728853706ec14d83f50ab63fd498e825a91e7491c93c48ed894e03f49a94869831e241a432cd0b1cba06546f24825828205146b34811a6e212723f7c533195118f622a863c8fc70f8c27047c581d2022a370cd9d1b1206346bd45058a0a1b845518511155d1eee274925102651ea67628f6d0a663daa3d3c7a718ee038463647a781ba03646cb433580a6015419a47618b0a297a3abc055043e022a303c8690c0d1b8628b8a908d3b3ebc7d5464392c211344a8463d889a24ba319c2570a9a245a314c687287d189e02389d313c1011e02389d1089e273a306ce7b1d2a187c74d46079dfa094466145058a16141427f8a9a8a3314c42978fa8807b00fc01e8039195514062858518877329ac1dc8501155d17f6285871e8bdf48247fa8502899f0e2c2858163099d16f616e81e08b77084c538457b874e000a281c2d9069a0c4a256c5850be512ae2f584550c4d0ec61d884e709390eae30a8241071e07fc8ce869d2772028415842f3810e44b2178c4a5094e32942168c9e85df06240c18ca91db6103477142ed844a08ac18942bf8702458a145c6632191093e2f58455284d07ae2fa92650fc100de01b8a29006e093c0f589f8849f00dc50e41eb806e291c0f587e10f7e201c01b85f52272451c5228037090a1b5c1b790d91301091e1ef83ac83d711cc507803788e6093c2558757006e07ac33f89850c52267a0f5c037095625cc239824f09561d5c01b84fd048e496c0f589a4848f11bc88887fd109226342f486d706de091c1e541eb88de093c3ab83ab0cc607ac2558037051618cc92d86070c1a26d449b90e314690a2e4d6898f24b628f201bc24f0eae07ac55b84730cb211bc33280370b7a0afc54b8a590a0617d4866915710061ff41c28fb70dba16ec30687ef12ba0b5c8ae89dc806f093c3ab8ab708fa11cc325846f0c860bb401b867d0cfe0bbc27e90c714a20a2c52742ef952a0a2c54940378cca0eac1778503006e295c86688030ffa3edc82986dd0b7618343f782d70ec22ac4871895a806f00dca2242ef8cca0bc2176c24f0cca1d5c239846f223a1ff47db82ed288a0bbc178c3ab14090bbe23987570dc2093a176c24f0eae12ac55b8473090a192c23786e1223a1ff47db854b0cca0eac31e82d705da28142819053095a1b742fe860d0ec215ec18b852705e20bbc1798dc885e3368c1788efe895b44743fe8fb70a06) (ReplayFast.packedGroup 6 0x5e4306800d0c3e08546ec8cd31ca23ea41f3922a8e973f8c3a5861f042a37647d483e715591d2e7f18cd91bbe1d2c04d8735216a1c9412988e122d52abe29987e2955b04fc09087350076037c414904b1c66322412980069553094c059485f8d3a002c2f782b302520bac4ab8fe301be217c0c5860d060e003430f82151bb2334c7d49483027e2aa2006ccd91bbe4aac39a8725001a3c4242fc00b0bde1a744ab8fe301be04a4175817910be187c10a8dd919a63e047d4813f04a62aa61f38007120d217e08685ef063e05e4005869d12ae3f8c06f814f00a604a41758cd91bbe04fc04d8121216a1cd41298ffd0e4a02bc046885e954b19cc093857b248d1a7600585ef056604a433982eb02ee281c7f1860d15521a745524aa981be187c10a8dd91f5200ec09f92ab07ce1cc453694eb00ba3c940c892bf05463e2234ecfe31bbe315c04d81930d3a31643b24aa5831a396a503c5ef12af0d34383403d80aa2b5a005c00b030600f2423c121108e050c72a4943991e250c667474b8242211c0a18e5281ab1654483403d954a04a42f7800b007a29ac4ab8d9d060e0acc17593ff1dd608546918ea71952521c06a808f015e1c8c399874b258a047a4abc03d07ee281c4ab82eb027e048439a872500762a9406f85ef001600f4535830702f2122485e821500ba412c1f08e8f199a0034784495792ae17bc01e83f714d604a45038aa8954b0624005495781be17bc005803d14d60c1c1c0812905d606249ff8957007604fc090873502f2122485e821500ba412c1f08d4f031e3a3a503c0eb08d9255e4ab8aa5091248746ea8da5152631ea4abc31f262a06ba01ec03d01d6033c00581890bde0c1c175895700762ab40bc8a9d140e085402e8e671dca0f9ca0a4a079cca3a946538d2101fe094450388e6955b255c01d803d01d6033c00581890bde0c1c175813f02421cd43928179153a42f410a805d20960f9c66a8f0f001a3a5a547c67318b247ba4abc12912ae2a746ce4957807a03ac0678129001606242f7830702f22a9454e82151b1231ec6ed8da500ba00e400682f1828e0f9c83e403d8252002c0c484630bde0c1c1c0867305d62acc23683eb07e2255c556803d15422abc0908735151e036c15e891118fa0bc4651403d955a118c094846d07e219cc24e800b0bde0c1c0bc8189007a2acc56882eb027e048439a80df07d60f4c56a8215002e20a4825804919fd2b5654e90bc955b17bc005830708da0fc490e812903120e045568d8b18da366c5498d94955b11b409483f10ce61274231800b0bde05e41e98ab3155a2b462188a9d156d2ab62618215153a2ab2557cca701b62aba559c1290ce6053c23683f1024e255c099412d81fa04b2557cea51c0e329c106825123d220a2547caa10076085400b8edd15ca37fa4a1c3db1051002e00580f51fba17ba142c917056a250a005c46305e617bc09482eb151e062c00583f7091211b406780eb050a29ac5578ab315a22bac10a8e09150a3b6a568c03b027e1cfc09082150e6a017482583e11ef633347228ae11a9d2ace6ce8d7b03323772557c31f035d29ae35a8706850b0fdc22482eb09ee10b498a828514d636747698aeb042a20a47044a6b94d600ec09f81210e6a1cfc10a805d2096005c1f08f9094d729ac0ca8d7a898735e40ca8cea850b1c0c35a852109d5002e547846302520bac54e800b09862adc89e859b019e03ac55782851b3a2acc56d4ab78c96402c01b4aaf81be2abc01d813f02421cd455b821500ba412c1f38cd51f0639545708d5c956f2b4404d4aaf95aa33b2261c00b153a118c2f7831f156e00dc89e859b01d606ba005ca9d02522a3c23185ef05d610c4216800b09860a146ce8aeb155e2aca575ce071d96348465380d515c11cfe72d81951ac5130e06f8aa9007604fc09087350e4a130c66c8f871ac6094c39f44c3842a017400b904b07ce3e82005c12903160bcc339831f232611cc2618323227a0b64838865b184e306c57d8b9b179e094c0054ab3842a2acc68e8cf115cb0f9c4144ab3842a012455983e719463b247018ae184a62b7e047899495b73b9c70381ad1a412b4656c8ad11ab52b660ce81951cad2b5e16f803503760c5256ac19d032a35da568c52f1abd2ade30b831f1f652ace55081210e6a412c47180d518b92a860a181371c052a6e0ca819b1ae1217e0b48245059e217a547c46305e617bc094867305d605dc6948a5707a60fdc32886590c96195423b80370c2e2a8480586f526de13dc2188a9b063a2a3a54dc21500ba2ab46cc8a9b155f03546914aad80ba037c554813f105229b46f94aa99af606546764a8fa17a2a3a552cd87031e33aa550cd2907ee2a763368706953700ec4148de1282a380a54cc239016a0b3a547cfed1a4203544f14a8b9f62396c0d68d6294b74c8c9c145ef825219cc1758a5b0c3e17bc545816f0302060c8b1865914aa36fc73e8cbd1eb203fc503869a951717bc52d861f025219cc1758a8b1ed62fbc5f88dbf1d8204fc09087350e4a293c0bc81890e061c1c73e8cbd0d061afc006847d12b23be2545c5ef14b6085409482eb1516118c5478415149e0e040bc8a991d8a370c6608e81027e00ec955872f0e6a1cac3928017256e3d9c15a844523ae34ea54cc6730e061c1c34186bf091211f49838081152f20dc54ac5490b92)) (q (ReplayFast.packedGroup 6 0xf94414453790023b3a265c195033234d2182c0fd07ca29a217fcd57032a394216ac145027235b2154c86910c90a9e366813311c21a3c80142a5a37a46ec699423d8b1a2ae20ffc9cf0b26292a0ebca9b14be336a0e1c221044e0c4a04dc3f1013506f64d6886481e3198c86d40ab9a6e3aec0c78e7a80170aa41a6800a813b32a46ce89951c11026e0788a5a801707fc23e81ff0cb20aa40de800b025200dc04d8183030205bc18a93a30fea02741478fdc813b11cc23b864b05d651dc308911528be22dc27b852510a221ec055823d128242ec02e81c3013a0a920e1c81f123a14dc488409d856a420204dc1ff090600dc23984750c96002c154822b037a04a433981c321d216a49a783f90a96449c04d836f060e06240bc85610fea171c4a090bb0dea0c7c49382a512ce126c3f789de813707fc241800b038616a489382a921d20fe403a847508e64d3c01b8659037a04a417583150aae075c167809d0c32185c153818b0142149404d42a783fe120c00581c30b52449c15490e907f20a3c01b84730caa19640de81772386190c0f5cee31d2a063c6ab409b813617bc4b182b505a9026e7718fab1bb2146404d41c383fe00dc23982a9037a002c153836f07020c1c0c4817903d64454a3b84730cb2070c16780770a490a9e01b90630c22192c32c8129062a22dc04e855728aa0c742c0409d8caa194404e93f483ff0b640ff82a9037a002c09486730306060452a831523ea12741fd9205241e48442a5927d186a2bec60d8c4b04a6126a0ffc2d903fe0aa40de800b0252122415341ff83fe002c094913d074e47d416c831506de0e0449341ff80160aa40de812903fe122416c82a782ba0fec27592050a96483c175927d186a2d1c5cd813f02421cd43c5809b09e630f425983c708c6132a0ffc00b055208ac094913d12620fd47de93a50c2a15540ff865305fe0a9c49293f483ff44f400582a904563ef42b391f5037a04a41758315031225740ff8afb176e21345e742a98d4211f4527818305510b5631e892285531a840de800b02520bac16a869709d242a41548a8c85ab293c0de838105aa42ec2f4836f0016160c094927b0dae20143fe87cf1f6e20dc4a082eb154249ec4a59261288a15444f442ed856a251a16aca4f00161a841fd837d037a04a417582ed0d2e13a485486a505521a1432b87bb0ef6186486986f5091206240bc852500ee25941c2830505aa0e04175869c92cb11b4216842900de2592503cd971aea0654674477b82520bb40de90a905d61a5c50342ed85b20bb234ec2b30ef60aeca4386e12906026c06a869d08aa48cc64742ed80161a841fd81bd02520bac17685b112ba2a865a38bfd04262792546c2d90d0b1a941fd82ed0d0a1b8c2d64a51a3ea0a9c18942a9968e253c5fe42a7854e16a41548fbc854f185415349258c9a194c2d985b107661854492809d05bd281e29385051ee2253c6ee49d19b8638c46608adf1a75266e9948722929f084c42f494d9f2e3e8c6b08fab19ae0e6c4e849258c2a4f42408ce951dc6063472846a1837a002c09486730d421af4408864d0626458c176838111f91a860de86a10cb211cc8b1836f070200dc3fa81ea916f192ca3b945f059d1a86094800b0d4244f23bdc36f122a505c485913512251a868fa88b6855301cc1d982de854f19341fa93d105be0e741d991030b0106f600581bd0d661c1a0dec00b001a06f2053c0a7059d06f6527838106de002c38186cd124a0c1438386a10af611cc0de81eb928242ec152890f122607ac48842a5856a1dec49f81eb127906f65278925060a1c0c366800b0e0e1a842bd83810566195423a84770486186415281bd072a0aa20dec051014606f416742a5872a0a9a121c6190d9a01540dd8ff5006a155c12182a5072a0ab2495c13f1541249e4a090bb0bd21b5c402879d1256243c493891292570ad43bd893f124f11542074925825222de16c831290bf050491c834a8e8333746be81951ac91a6e22a844d13f9190e30e8129062a1b340058583016e00ac8e78557116e185c30c85ef056a18f44968925124e1d0449545ef929a190c4a7400d8d621c1a005c2b302520bac2f7800b10be281c306800d0d36187c6ec8cd301fe036c08f87350e4a2a3495a830729051a6e1758cd91bbe036c07f811f0e6a1c9495a869b04a23c441838f868af719cc89e857b0cb50fa602b83e9011500360c0800c90bf05bc006469d81c6035441482bb1336245206ac45308b227b2006c00b0bde0acc09482eb0d3a217c7f180df01aa1834528818b060e1224006861f042a37646698f93290604fc56b4a518016217c7f182b301aa183409485ef1552187c6ec8c4b188e085406f867314a2064c72887651f552aa67f182b30c1a315c339818d0326316472d87651f610356005885f1fc6037c34e85ef056604a417581771552187c10a8dd919a604fc09087350e9a2b841838f0d2906074400380d495c304a46ec813f19a6085406f82eb1f0212241298f9315af001c1f0890695530bac66c81791bbe3f8c09f81210e6a1c9406f8ad71f5a11545548f8695af3f8c56b861f0136376256bcfe30136377a56ac9ad15a3343c559c1951bd92ab66ba818d1b09238636681330dce491a42fc69d14d617ba3a5c551055d1a7600585ef056604a4175869d10be281c7f1874b060e) (ReplayFast.packedGroup 6 0x3422000c47d001604a4339800107ee2954236921701d602ac53586730d0a0b64193811f97c62f8432d40ab80020fdc23680eb019e01bc040921708c619cc094847d14aa0bcc244800b05d6047c0de949f01561a142d8934d0bba12dc5f186910c2646044548478815700043398129001611f452a811f01560aa60bc90d881570fdc23680eb242e02aa0decf571d763cd47a28db900ba085c09f803f07c24a8a08fc3f708da0204094847d09121c1c381800d21b20e0454b40b3837a1bb41544017996231c465c8cb312c63202000c47d001602cc535883905ba20e40598a6b002e05bc0c08489001604a41758db91976183407f811f0e6a1c943c580011ea120e600b815b20c1207e1ee83ac8f8b3ce47a88f351e8a36e465d8e7b10820374206810281f336cc7a78f411e5e258c71140b3949a005e094800b091203e48938839240a29ac00b8db905d63aec09f81210e6200ec23e867301662f8c5f087c505b24d7a3e2cf571ea20c2e52d8f1881673aec0708f50802f122407c9127107248145358381049211f40948673103e251c0c582d921b20c544eb8467002e31ec5a38b451bbe37646ea895d23de0f942cb8d7b0272004a00bca6b08ce19cc175813f02421cd4392801700a60434193830b015e02cc046908d10e647ba00bc13f14d6119c902801718963e4c7d68cd31ca225741f085972455005e17581210e6a1c9453588cb240a266c1f287c507da482c7da8597002e20a472545978b3a165c2c78ac68f8b29ac0ae82ef09d61a543e249d79dbe32a46ce8b9b1db62e647718eeb01ba47bc24d8e090b2e20a23e2c7c506172bec57c830a933733649668f98928f04a407c838104ce248e16c8314907303e41c08a4e8f8b4b34057808f1a9d02766918ca9011e02722afc14502421cd4392855f015e023c6aa8d491a02085c425455f99a233244b18c88875f35cc0ca8ce685df01443e24287819e1a94028808a81f311f400582ef01f229ac14382dda41e2f8c4ae428781f229ac1778489001604a4175855f1ea236e475d813f02421cd43c58725197600067ab8f4507ca1034000934881f30bbc005812901f200346dc82ef0016122407c800d107204a41758923027e048439a8725050e458c18682dd044a07847a8854b027e048439a878b001a32ec7a283dd081a0eba143c00d02f23d4473d8cbb050e3d12491c00d1d7520e6005855f82ee470c0554389a64602da07cc37d05de122423e800b0252157c3bd86a912b204fc491818b107203e465d8f571ea23cd44a38f4481f31dec3548959289603e41c449238252002c24482ef0abe1dec354895908fa05e449149599b6636dc6388dab12b236c2491c6a905d604fc09087350e4a248c65d860d01223d449a48f4492471aa43838703152e248c5ed88369247080c27384e505d604fc0908735007602f441b85470a8a0f345ec43898e0e1c0c27384e90712080c4ed874b80aa022a1c4c2eb027e048439a87250e621d2c49193670712114c7a783e11e81248e58488368e9732c465a8c5f1966012426846a98ef63ad47598edf1d5e363c7fc899b192d157e0c48a4e85df0b342d58923276a292453582ef277a1adc907934d0aa23ed458f8b9b0966067462a42ef949229ac491943902520bbc169874b0abe31ec5a386a9025229ac5a3848908fa19cc4eb8301243a37346ef8dd50c6636922afca6b019e122409482eb007604fc09087310abe1aa423e81291495157e33985cb0ca6157c18a8ff518b2312c5e78a5b87ca53aa525c67305b2275e18a94910cb51d2e5248a6b124650e417782d319522e6c4eb86a98c921aa43a549d794d62e6c244847d0ce6275c180921d1dd63b3476d86331d4d29261778a4e93bf3b146548ee31a4605044e7c4af0241266e0a0801292c7085c542494388aa003a400cc8b0dda3212257c72f0e6a1cac392880123ad0bbe49193b5287204a40bc84af14d605e4094896714d605e424482eb128603fc08f87350e4a259417749439cce258c09f899a895f4ed4a1c8489095e00344a1896792ce36224e3c9c7031e063466d49c79ace068466f49679b3a063c6764943801a0bac4a1813f02421cd4392896592c6063c6ab8d4f050e31a24b1ce95192634444758e8e928700341758ca91d8a3b6c7718e67012205044cd9348895f0b4c0679439091211f454a84af128636746e18ddf1baa376463d8959828a251e10b83e10025250e23e8926909b365c76f8d911ace31b46cd8d9502762132257ca9505a6033c04193b528720b342d5867305d6250c16c8313128e39b414b8ff5035e157c2e58959095e13ac3418526928f017401d8947027e42f4090820b0e6a412c1f283e11f25251e76f8ca91d8a3b6c77181410412004a177cca905de23447714943952a249e41b8702924b26b44e3819b032e33ba491c12903870b640e148f591ea3eb41ed8f9c91eb0f941eb8fa4916f034406e8d3290cb47f409081431c49213610b8012903f0884113830c900311349b347bb8f7631c23f7ccd318d2336406b89428f77317c65c8cb51902035c2b0445188b6115c2288a488ef71dec06c80e119691dee64b80dd1d691bd643d8fd68d4b1a9437a80dd01ae317237acca101a2346a352c0d901c2034c63246a187b623d234ece671a46068470446859d7634dc0ca8e288c873ad475c8df70ac3))))) (q (q (q (ReplayFast.packedGroup 6 0x32ec73d83e30076219402580dd0122505439a899504061c941248407268e4d2422a8f45144a23f42ce8f5683b3039c341899e83af118c075859b08622adc24e41d3807a01dc0038001001604a47a98ebb1b7238a47a883e30a6603f483f849f094a129c7aa8f49087214920afd22714e103960e98e7a807b000403b8703007a03ac9148a9c807b1c1c094803d0306436201ec7070d061a5c3668077000e0004005812905d600f4154877b02be075c43287350e721c943cc892b01c9075e6c78d7f031a35aa0afceb51cea063471140e5813a03949a384550fc63adc0c68e2481cb325c0c68c80813b39dc5578e5c807b0144094818901ca02648e1809d06a20d3c045815f08ea11dc01e8a9882bf04a4339857b07620b7a04ec1290ce6458c186815f0d7e19640ec904d227901de0eb809d00ee05bc003800b17c62f8469b8e7b034e23cc79e41d7813a01dc0b78007001602a2093c45511a1027603b87070306495a031c063116e1eea03bc127013a01dc231841505e6001c000800b025219cc17581d7006e295c7a98ebb1b7234dc65d814302421cbc39591d703360a0c79e8397063e0df20ebd0c11d7634dc0c791931cf5074e75d818d1c51049e04e800700161a12054cd371c52068473d409d80ee0bcc00081290ce602a424e812708e604cc4ab809c835f36d43768dae813b19cc00081290152127401b8659000e002c04e9162815301dc2419071124d01de00081290016001c17580a912ae01da04ec179016501de3838673000204a403b849d006e11d432a864b0cb2049c003800b22c61afc1898381031205e404e81bb04863fd42d194b6813b19cc24e86590c961c1c34b8473024e0bac19d83370dda04cc09a809d1d6a39d40c98f4c813b39bc04e81210e6a1cdc39c87250ee21e643f78347155e082478a40778016001c000812905d601dc054c2a51ea63aec7a88db9014f14cc007409d9b1e35fc0c78ce080ef0e9c0018483124d004642b8d451da2065471d400780ee471c03b8227000204a415f801100a203a49da82d1070222d414c8239013a062c05082cf227a254c11380e905a20a7c14c86c108d615f41d38003276a08e402880a1059e0a7414a82490ce60bac491830104d2001c323825b073e02a498e887b08760f4c08686f9099214146ee8fab1cb23c9c7d885dd0c25001e35c865b17362bec5a38c5911ea119c003813f035d027614c8051025211e41378a9903ae44f2008c077000204a433986bd0022254c23194c7242e12741c080751d5a194432c8315014e062a008c2bf00ee089c000812905b2004404e82cd24160e0433891710b65027600882d90d7a0afc03b8001025219cc1758283013a10941138673090624c41fa865b0d4e25742d8409d97362bec5a3813f163e273c62540118d7a1a9415f8077044e0004094867305a60c1c0c58011093a1944325847508e600dc35c87f5059a0b44905824903ba074c03780a710b2184430b946f022a149404e894d1516146411e401180ee0b4c18382d90d7a0afc0948673074e120c0018011059a077423590d90a460c9c8f78323151e312c49b857f03fd148e47a805d0252436412486a505d602742918693064214da291c00102520bac2bd85d318a62d1c62c8579169a06be2cb81c280230e9c001848300ee19cc2ef8283074e000c24186bd025201dc16c82bf000219cc17587410cb620dc999855100220c940d793890c361e6a0d7c523035d0b4e16c86bd057e01dc00081290ce60c541c082cd05a6109624e87f5006d0b4e11382d301060b3433984830fbe10942efc31f23de0c8c2e985df0561109611382d301061f7c16682830ce60bac3a093330aa210940d74741968e2bec58f8c4b095e211a360c3f508d6452235ec12905b211e2053c65504d2074c0534653938e1d02294c04919e111e60c491f706290afe4ab807683d720a40e180491a0101de526807683af195c3298051260222a49e041c380764a8a03bc001025219cc03b8953242e12740448659057e4eea055c21714dd01de5278001015604a441c838102f201dc0e193b480ef07ac4b3805d0d4a0b3414182eb0076277c09f81210e6a1c944b283a70906000c0eb904b04061fd435e8479035e14a403b8a51217a085c2ce87a9144911e6339829708f239b410482d906622ff432d46bd8ce61af4360864d11fa0c4a23cce6d041251620ebc3e308a635749b38cd48157000409486730e0e1c0c36686830d7e02ac8b1830d0cae196489e83f50ab60a6c839846b22bd02ae00086730e0e1c0c34186bf015608a41c082cd0c324ef42d593b502f21b34439847903ae1bb44348ad083af398468d81a11c0102ae00086730e0e1c0c34186bf04520e041668619277a16ac9da81790d9a04a405581d710e72a941ca88cb2879075e439839503ad21ce66f8d7d0342359a055c0010ce61c1c38186830d7e08a41c082cd0c320a0c9de85ab276a05e43668129107221cca1e80ab154a232e16c936e81571a5c17582dd02421ce43cc80ab155e26b46f781971d1102ae05584af18fa32440d18c9a90e71c0c1c08395059920e60c491f706191fbe64b8eb311d63452309c20b1051177606e80e1195107fe0ff823d847a289229bc05d0e7e075c2cb813f120e1fba23ccad5135a14dc68442dd828204fc09b8df8837b27544e940ab935a) (q (ReplayFast.packedGroup 6 0x139c03b8d291d8101de04e800b0d461ad427386b10cd61a5c366800708fa34a4967807702ea196a04ec48900161a8c35a86b10cd61a5c003809d037206f407082dd024e187c7178f65009603f41ee871b040608344ed928f1df5049e07086cd1c363cb40e08bd1009603f41ee847d0e36196c10181bf2695027604e812703a2187c6bc818d02ee361a0e8cd6b02ee06346bf412781c206240bb812701aa0744109885f10520bdc71a41d19cf20634713409d8892001c7fc8edf03a6074407181890139074e6c7861f1b35074622489e30c3e190a0e0ce1b1dde3ccc0258304837b36ac30f8dc083733abc30f8ec281333d3c79b8217013105d67fc8e011b2e05d404c8ec682eb05d41388e610706068c1b18ece824f038430f83e5042e20a404c8e1c813b3ac432182f7037901de7fc8d9700ee3a8a04cc2f710bd00f6107807680171a8c358866b000e002c01e809d01321234093866b0d621a8c04e86b509124ab47168dbf1ed23d8c77c88671979049e33586b109ce1a8c04e86b50912049c0b892ad1cfa06347164127a43a06246948dbf1eb23da47b18ef905f64c5a04ec6cd091211f40ee4099807a002c27486a30d6a139c27286b10cd61a5c3668007091a11f424492ad243a46e412081270132086c0eb91ff05de0a1c32d81c10372375c7bf8cd104ae02720dcc1b927be0744124809d140d074636682cd0bf60a5c1498ff71fe248820e0c21b0382216402a86cd02f2074412e826d0592178c87b820110f64f7c1d083c883a30e0c17482388133051400385c1013207440dcc20f0372371c7198cc310963de204cc1790131049e0a28126813305140e982490132375c74981f71e45026610780991aea1e9c6e88da700960f848d893908483001c0c4817701de075c2e082411c2206347354241841e090417a81b910be375a120ce33031a3a0a11cc2cd070617ec3db904110f614920e8cf7f19a2095c0e841d38d9a0b341c185fb0c321edc8cd82410726195c1589041087603a485741d1841e3dfc79182f50ebd06e617a89790b0a25da093ce111b4232b47838f0b009603f406c83e1042e1c6a04ec2f90abd026610782f9270a1cd43a681d1235a1534790407785f2217a01ec00b0d461ad427286b10cd61b342698007091a11f424492ad03ba48746cb8ec11dc23a8c76a82f90a9a26244d189af13722a444d44019897e1cac8eb400b89d21a8c35a84e709ca1ac433586970d9a001c246847d091207740058019007a080c1778077013a018410881951a4901860ca8d38807b03848dc8061007a0f7404c8d6d19060b74009409987ba038409c80130131018607091b9243a001c0a2806107ba004c04c8c6b18fe323417c854d10a6070a04cc04b10521c5c0368c7918de1dfc3c0854d0b420eb4279856707320f3463a4061a43a0184229845907ca298c1658a5c80c30514070800700c235cc6438e0f05f2070c9198455109d01860a280e11052367c0c68d8302f2018200cc0070d9a11f424481dd091a06240bb80ef0032080ca1c829f2025006607781d701c2006401e83dd013235b470a8de705ba01345364099905206346c0403d9b7a3d942b08e2a803303bc0eb91b9007a0064177809923860b1c06240a7809e013470c401987ba051407080a7035e294c00c8d6914da378a00cc54d0032049a0d7c04d009233ca093d04b0e2e1cd43a79385035e073a053c0e11052194a01ec0ef03ae038406a803d238609240538d731c2e383c0fb8dea814f0514414829500c3371417a8126807b051407083af105200f467e80490385002e90e84491dbe002c03082391d86084474e406188923b7c05380610486096a053c4491dbe278c42682dd151220a4134400b831203bc00581d703a6359c6c58d931b1a06e46c8813b05ea029c1a3809924621da20e9c2dd03a50aa63b08a5c854b06640cb819518c21bb4633429f8116097c30c839510590a560c68e6884d3004c6fe425b992a3a8406e80128487037422d8457194e32742a68a5c8473083c10b8ea483bb474411093ef26950766025852883af015410d808a83a7074c47282f705f23a7a0e9c03b02421cc40e9882913c653ac6fa41d3800e06f622d8974835f0bd46b74127867a4ae2053c0a71ace36446cd8d8b13ba04ec1f2807b2571029e06b80e119bd027671782111c1501de10782171c260654693403d85ee0be4706400b84061d2c0de4007807a01dc510800100ee0274339812903ae001c00582eb1ea636e47a88ebb01c2029a04ec03d00ee288438187070d9a00f403b80010ce61a0c552809d05e6118c07592290f920c7c35f409d800e0004005812905d602747a58db31d6a074c3bd81271cea003c2978f4d0dda064479d409d8d2e001c000800b02520bac0e9877b024e02746c78d7f0322064c0d7412782f2495a04ec1d907c6050c09087350e721c943cc809d155e13840938c9683b33adc73b8cb712860c420e9c1290312436201ec077000e000400581290ce60bac01e81d703a6060c0c0816f03b200dc89e81dd1ea636e47148f51197639ec1f1886501ba02444148735132a080c3928249080e234447e84551eae167451241dd8d2e3d4c6dc8e291ea20f8c07e88ed26a63d2424f84a525ce3d520ecc2eb0016001c0008673025201dc01e81d703a605bc0c1818103b23d4c6dc8e291ea2) (ReplayFast.packedGroup 6 0x18e03180f8822f060c005400d8016056c3668053001a1bb437284b725f6043c19b811709ce1aac0db9061203d045e005815b001a12dc89940658c3e0192006c0530016056c3668007036e418404080cf01ea039c076848d091611f424481830e0e003427286ab24f215242a192d3023222fc49992a9278e03ec87b812504d60a2494e81d3130a07045f740c1a53213aa005ca6b0016054400381170dda1b9425b848903ba030405992fb021e0cda060c00b02a2045c25b80c103bb1ac49a640c18016045c37286e9096e1bb40a880530d9a1c1c33584e725f64c8497a8029021e176c08c91cb0a4a07740fa808b018243da0fac08103ea4c1c062893283bb176439392ad088104969a5866f03c5045e0058151001a045c09282cb0265045e1658007053e002c15f84890166170437386eb02a21b34099802f01f611dc08793c70e0e19ac27386ab2696077485c85d910622ee4040892f24a64aa49678117253a26145fa42cb89ca1c1a15fc00b02a21b3438384e5287a174435542b1833a063c748429f853e1c1a149c2b10526371c17c8efc85630a4c17b82f51b4101960328f00854f2b2c5668ac8853f002c0a8866b09ca0a7ca1e85d1054d0a964fb8455144d0a7e358848909ce1394335800b02a2001c37588e10266176408c8125021a494c954843d053e2ebc5c88b771676310c61b82110256013c14a429f82660434228825b0aea4a4c1978831212e29e414ac13f14d90a4e77c8dbf05f63d62144c04f009a0124695428787f6411a121c03b007e00e463941bda69647e40de424184860902122c0a1289610dc122896084e3033c00a86a50cb6044c02880a125d2512c17392f312c104ee16e8d6702763642134c2690322063470f42699ce6065c6f2425b9326113c4c1421b87f616cc882808503a106be0d78a2b145d032e2d5821a814b03a417782c7018a032c01680a5079a514a04cc0610131090e06f877a84831dec07180db194108e601693c484370abc82b84ea8403188c2e041f7887e0fb404e41d9a98652e448b41d3800609dc5718bd517be18cc5cf41d187da42c203bc92500ed070630e80470bde0ad431e892d27e624120dfc68f051106be2c98a3681674a0c9448316814f012c0d7409d8c2e110c21f8403079901ee02580a68017002c383407791b226b468481ab1bc1005e09f82d480270be44f2400b800e19ac35886b50016122400b806100ee01ec00980b280c30854106821302ea3bea009c6a30d6a139c27286b10cd61a5c0098069037e0f741f083d5013a4c1c231808101d607040308e2e838307046828e49085a2b620e0c007032a35440e08d27007a1234261409d813a3da20e0d34b006606ec08a409d8d2e1234727809d1bad06fe0df8e430c3e0f6c71f8e3d08c611142168cfd033a39020dfc1bf260e118c07581951a9a0f6c6a3842d0332352a0dfc1d100d2070404ed1fd0e6e1dc41a44013837e074c009930708c603ac20a81d903ee33dc024809d027e123416a41f7800e07dc0a2803f209602743b7834b091a336c53682f719de05e467c41d998b6066c0ce88008027001c0ec80131c5e187c7164013802607de4368883113a21d44218665219a1ff481f87e110f9004e0a28013007e412c3b7834b091a35d453682f71bda05e471941d99912187c64641d3807e012c09c882903b24c1c23180eb082a0a9404e81d3091a338a0ecc829027200fc0ec801303a612346df41d983a632f430f8cbe83a704e40259008837f06fc0e98e2b1c86051430f8e3f260e118c075841519fa012404e41d3809604e40e9930708c603ac20a809d0332065c6a586ed1a81074e41481c1891a07020e8cf630c3e3d920e0cdd10c3e374a0dfcc871996187c664930701d6065463140b380ee122400b807b00161ad43588ff9016606fc76f8ed307c2118c222842d15b506fe34b86b10d6a01dc244801700f6002c7fc80b3037e07046fc8e070c3e3804983846301d610540ec8cf1013a123441241c19ff220a40e0813b091a36420e0c8290096004c0e0930708c603ac20a809d091a337a0e0c48d1b2d06fe059803f193231f4025813b201102ce64e8dfd1db23afc025813b0c3e3b54983846301d6105468c809d1da610b49e18ed6813b023c01c871900321c8c15a80ae80f7033c06f80e301b64c1c6504017891a122403b800b0d6a139c358866b000e070400b8dab1e5a386c79982dd23fa0f840258735105201ec0ba8eee802f139c00580770382122435a86b10cd6001c04c80170166051404e80f908c64c1c0758179016606fc6b5819519c106fe0a281bf1c4e388467a8e1d07c2012417b81c2837f20a40df842d099506fe0df8f4307aa3d1a0dfc3e107b63cfa04ec449013a256441481bf190102ce6c78eb31bee2a1475c40178cd61ac435a809909ce070400b80f9260e03ac05941c1819e11b43bd4017889202743bd86a9002e25640a281be813305d404c41bf9052004c7104077830a01da00dcf0700363de20dec5490cb505d6101928f13b502761ee83e51e85026610782171de501de00586b509ce1ac434b8489013a01dc04c81771a522ab204cc09902ea037c69481b99ec638b47b483e1042a20a20bacd291e5d026604c821301be217c17b81891a523dfc7198a851ef1049e7088f0b150a3c1a04cc1891a52026203bc09d0d6a))) (q (q (ReplayFast.packedGroup 6 0x18c3418017011a1bdc378802b0cd61b3405f92290bf6527c88040bf8016018c341808d0dee1b3418040a7802e00ac046868300c6002c37b87f50b4e4eec341866b0d9a150c37883850602440400085e50aae0e0c01ec40700790236005802b002e099416e86830cd61aeca6386cd260e0204000847d09121fd418c82df0dc606f40e994c5050900ae00b83f7242e002c031808d0cd61a0c36685250dee185c16e8277037208941c88113220205a400085f90055023600586830cd61aec274801707ee018c04680f7044e0b4499193250f0605a2046c063011a05e40dc408d80161a0c33586f70d9a11f416f401780c605dc00b403d9202247c48591791205005e366806304d6099417f830100021bc41c286ad0d6e160c3419315001605e423e848904e20c1400b83572896044c00180bf04da47b47e582cb057e25ac1018977294e0ea441440178d9a018c341826b04ca1bc417f8301060a4c5423e86ad091209c4121882f0a4a000435b8697001607ac22082fb0226440492784810b4a05a42fd91f9011a092414f80d5014e005ca2c908900790c1635685430b46044ca2582fa857f0b2c22a82be86030d9423e924f1a5e230a17fc16f00c50bee29282ed8472440411f880885cf0bfc771426b80160994031852508fa09ac0f583570ed909ae33586830d9a044c32d836504d50b760bc806284d71a0c33586bb20aa1bc4292944b105e08e4220831d02290996341800b0ded046608c8f5683eb190432b865511150706a698b4882333c642b48f48807b3bb46d4803d1e3903e607c818f156503e6687818d1a0101967d68f871bbe3dcc17b81c080c7019400581f50a4a185c246806300ca0abc99e818b00160224134848909161b34136826501f210dc8e18119224a086c16940f98a4a0194157933d001609a424580f880cb002c246806300ca062c13587f5257d09ae29284e7091a018c032818b1a52122c00580f983d604ec12e4065891212340c08243091611f452a84e90d061a5c000806300161b3499e85250dee4d0483080cf03d604ec16f86b70f8a0b9c16e826b01f21e0c032426b85ce017412489d104260354852867a80cb09ac03242e79f0239446698e951bb2094c51a42dfa6661aea16ecd3f1c6e068474342d5853a1752021c0ef00850b4e13f860d031a2044072861f1cb501ee03a807109d5018e031807b001607d63fa804680c7002c03d808904d209b4244847d09160abc366800103060b4c132852525e6185c21c82d52436183413f81f5031a1bbc32d8063243a06bc72d42d5a0c61a2c7f083290b010b4e0c1807b04d2122c04482af04ca002c12e41f583ea09fa134c3f705e613aa0fac60d04d207d40c8861f1f1101ee0c3807a859725b44f789bd0f96243a031c06322150afe50f8975122a1f2c4e2425d8d3a097468881951be50a4e3fa87da84db15142a1948b0ed9099600592fb02a204ec99283fb0ed909760c7818d1a0d01ee000800b00f60a4a120c0e9008501ee273866b0d06002c36685250c2e1bdc03d826d242e11f4244825d03d6523402880e9114501ee005852500020624132843100f602fe2e485db0eda47b413d407b8d06002c29286f704ca10dc244847d08720e940c4818308620904028824909d2139c33586970d9a04ec32d9333065222cc04680bf2646080c03d829f9ca237644ca8cd280f701ec12180d50dc20a7c4148e3084cb149400084e704ca07ac3fd846c84cb1a0c00585250dee0624244847d0306185c12484e70cd61a5c366813b0cb64ccc19486bb014e0afc408846d085210b40408063224a452212ec25d04ca178c8928403080a10d432d9333065222cc35d807322910afe8dd8653007602a44e88213053f03548524293a3120e0a144c69b13ce113c4f6427f9fc63aea0fac1f51d16063471c4275807629c2139d12f0b7a0c32131c2df225d026615285ef0c4e205c12d40618132018477782111e6504ee0a8813a8113022490c42619da62e1c4c28b24845308a417741f58322065c6f840c182ba03020f5d0e5126507760a29006805700ac0f141bf8b92176c13f41b98b92176c13e413b8d9a04cc3479246824f173489b41258b8e4fe200bc0170275045e332897c813b0fb41e7406384c209ca023d19f241613aa00dc5e70cc21f34937400d85da2472005ca6b0596045c006800b02b6001c0ee81f504c619ac0db9061019e03d407380ed008e1704941848d08fa12240b7921d06d202744b58063052606e403086070036050448b8905075207aa04ec0f90402049430f8d3d1d0a069c7ba40478016056c13181b701da039c07a80cf00de020483086a309ce19ac34b81f503ba045c00681b10d9a001c246847d091205bc445910b243a011c04e84f70dda049c03182930c0e25fc48b87ff1211049e88582e101f206fc14181250c3e34f46e58f011eb633142579384808f011c4b580630372018401e8126808f0b84023426b88aa2502032c96d054a0ddc487404784b6011c13a806504d509d68418371123d09ae7788f2b05f236b2131d2ed001507060e08a2508aa263a0e0c1c1132211544d941c1838243c44c541f58016056c0ee81170d9a001c245847d0912060494492d10e0e1a8c0db90610cb602048fc82768383115451289a721962682092cd311c3a0684738411984ea098a07cd0830549) (ReplayFast.packedGroup 6 0x6141848187037e176c32b836b02aa192432086b90ee6153c00e821d03820fcc09191c48383014c02881c087e716240758886843b000c01f8c0d16de0fcc5748ba517aa2efc1ef8251009a0872154c1cb02e610a40e583090006150c22186b3055210140c392af037e0ea4950863308690aa60e583090852110c359818705520ea60df80030a860ea2154c4290396110c0c38309037e1acc34b81290bb6195c1b58003074e150c2a287f1181a52ec6048c1305521182221c42918a210dc2ed865706d6072c18481bf02521fc460b4437830e072a21acbb10a662eba214c185039506f600183a70c92195432785430c82088c18381bc884b000c2a18ae9174a2a4c609412b82562e1406d8adc880b4b7456e440380060e9c2e48549044645521fdc12b1722038c5c243f5800600fc38a8a710e422e445b1935715b90fce5c5814718190f3e431884506e6227a1d0c3a1203208345d043a5874a0fcc5c94049809e012458943c98a8615248f6838128d50ec600183dd07be30fa1d7c6490c9e0154393832303e90d2e001803f0e2e1dc41a58bd1295e40d21d4cb8117162b743198b96874b05240a38b86874340645e8407580ea01bc236439fa98a529448b439b8862118a188c31113b10e5e87b92848727084c1068ef686e304cc017810f24d90c3601d803f1ba909ae35a826a860b103422e400d801a28f2147c3050ae60a3a144c30d0512288a1b6c3e30605096e12d899286d318a43834365935613e44d2425b84b626621b1c6770cbe01e21aed485142d0d6e3fb90c720890abe23882ae86a327ec22689ea869f0ad449e42598bda0ad411782588037164c00d434786b60d7219fc66512190cee2c985f2866f3e0c71b84a51f0903262f580c88653250451140198092006217dc08f051a0bea18cc03b22522102188c20904263c6216fc0390426094c16f430d851227fc22589f2860319ac8c282e106010c161f792fd0ead0c0644a836c835f06bc516945b147908e6895823904c50bfe36f823710b50b7e07182df08aa40d217dc21324d50bb632086490d7d0b9e437811485bf038c1098fc085bb0b6489742d3894200b49ae42d18bd2454a165c0f724510b2635786a70cb50b1e2808aa30a3629fa04ac5930fe5024e04a80930fb10afe33991fa8157052405542ab8b9e0aaa157c60108d213d214fc9730fc225b2142d489245108161a8820484ff40bc3334273944e27141b9897484e3141c7e4899684db0be4128890484d70574827426980060f841ea8c3a84cb000c57a8b95167e2dec620840d062109161c387ec848713fc2848a7484830e547fd421b8716272a102c34f01150806028824083ff17a438941f78bd2408c2e141ab83ee06ac0d181a71a0d06ae68881ab1be507de6a28e3b03423a320f5c39b07aa0f02052cff507020c5a00bc017014a51220f3c4310139076e06e869e833b196419f417582c221a209dc049097d04b610291b2813307ac04c4103826e04b206ac22511f9032e102938e80c7169c03140c180a22312020c3f7008102fe27f84ee816f17fca3e409d81d650b204cc5d90ba2110a030c17500c1023633586ba81130374081407b8a8e15142ec85d1289d019616482c70115018e0ed85be808f4084312402b84e6079a008c0111cce38240d28ee88023018c0c681931cb10006246800b0022030400587f500ca011c0058011222a00040158151026600a4032807b08c61db4046407b851e02fc05b40658056002c008868321a21744335807a805702640058011222a00ac80680888057000404c81770056002c008809d00c902960ce81991a0d02660158001014a09a40058011222a02640bb91c305a602fe24480be8133002c04c40c18d1e402a05fc2870b52122c89240a58022002c806800123aa00ac04cc17704b900ae0c08000802f382477481ad1a450006008800b013200ac000800b0022445400b8089a65a09a40fb829d059a482c8cf80a4802f002c008802b013a0224000911504d2122490d80170195027616a90cf0ba9005e9448016805700041348011001600ac04e87f50d1e402c3ed409d811200ac000800b00224454157921b05a61fd487a402b8016004401580998d1e1bcc2e8808d891604ea015c00b00224454000921b001600ac044c00125d901ee366815126750196478886900c737cc0cc8e9880030004008800b21a2018c8a7930b21a6403486f86830cd617443669115013a11f4244865b06ca118c4a680991aae06b4728406380021b34008800b21a21744341866b08fa196c09d80630316453c1b190d3201a118c04c881080c7004400590d10ba2175c2e39115229e1a0c36681830cd611f432d848909ce13a499e9061010209f416f910b0aca16b201ed4691d990046031817300c605dc0084017817e1cfc0ff82e680230044377801701120234134806300161b3401e8357289609b42458112807b149400b800100221bc43778385011a09a4031800b0d9a07ac23e817909160bb488082010bca1fd410d80470bf2155c01e401181aa005c00590632436000403d8089011a09a4031931509ee134c060847d091205e424585250472019411f8011048a00bc9a58563035d035600b92ec817f3bac0ff8ee2814f38a40cb8f3c811b149430b800b231500ae13f873f0d0a187c1734017802e0fdc69480a70016)) (q (ReplayFast.packedGroup 6 0xc0f441bf80064cba0dec003090d06e6001883a8227000c089419d800610aa0c3c0032665055600192468257000c94241238006461208fc00324a103c600185e281df000c32d40c1800651c205bc6650cc625da052c65f281a200c3e188050f9e17a487887d3016e3cc49e5804d040e115c05240af8a2e0d6a03dc67900f502960a4836c8133145c0ff4081a4ea08b203dc5ff0ad501961a7891080c3000c99c40498a1e0aba021c64b033901061f78820804f17dc118401d841e246200ac3d911d9000e00e80030a86151400a401d80061c1a00ac1af2805000e020802700061ad496a4003804e4b5400e80150302000c0208fc300860054013807120c1010e2e4802700e6176c2a1854904fa07840304003803a01042ed8657002a05bc1b58043004e218c0c0817d00060e9c024912f29ca4b447e5884910ba206c1ba94ba8093471c00a4027802a012492f8027002a01241768855010a4972013c015009203d400e85db0b92056402083f70d6a022c10287e9044622fc13c80268093007445f80150082056c8308043802a06040be85db0cae150c2e4854904fa012489781e5238a010a024c5db0b9209f435a86b708060182021c657225e4b4400183a717aa2cc45d28ae9297609b45f34041802a000c1d386550c82472200ec183002b02bc24680af0086000c1d38041003a00543ca94e51f96195c18985430e0600044d589bb136226d44d2836505162632021c01d291a01061a6801d044e02bc0ae86b50c92190402184e704020124956804080c3000c2a18c1718ae2be43198bb4808300748e880af0d6e005435a809905120104604404981de0e22021c0af003a089c0ae801523a206fc07788bb0cae172440686410d6a1adc32485430a8a139c02181d7111222341e785771825009e8e28c16803b02bc00e848d0d6a005432b912f004e0fdc2a185490092079469481b88093000c1d380af003a1ac432086b5002a195c246912f00c215142a38795047e009c05786b5002a3f2c358826907ee1a5c001803f260e4ffc69480cf00920ea40ee81c903862cb2013c0af091a02bc00e86b100060e9c95483fb002a1ad401f86570a8615142a485470c8244bc0308795047e01940f281e3004e086412481b9106202d401a80fb04c250bc0e48b2b1682492459d406580060e9c057801d0d62190435a80150cae44bc03092a90b920fec34b85db0a863f2c13c80652386062c1d481d3018207245ad81c306962d0430f8b3a80cb0264024812304b607240e18b3a8083000c2a18af1176a18cc62b401d803a1234057401d80ca02bc32486410d7600741fb85c9002a176c6948040803b019432486410d76172400a85db003a010613e84030081007605784e50c92190403286bb25ae151405780650eda172400a85db0cae150c13c831502ee470c1b5809900f600745418aa7158a29941dd8ab080f7298455d8a9f15862aac3f880f114f5019605786b7037a047a00ac187015e019495685450a8e02bc03284e5047e0fdc2e885d924a606240bc807b015e019427280150c9217442ed864f0a8a149c37681e7055a13a4983807501020dc40fa407b8c92190400a86bb0792047a032c015015e19242e885450a92151c09584e5047e0294a7281cb000205e40c4806500f61bec3f581d904ad019609580af0c92190400a86bb014a539432b8313039605e42e885db0dda070441684e709d20194a5991ca8247195c1898154814b15142a380af0c92190400a812b0d76139411f8003074e4aa42a183fb02f206240e58001024602945dc8831043a01ec94e8265044a2ddc5b38b75150e2df2112c003074e03fc14a8260843b195c37691ca82471924320801502561aec0e580af09ca00042e4818902f2176c32b831304f60704091807b03b3090c13241cb8256192432080152931072609f8145165904ae05781bd02f204aa0dec5430a8a0894a45412b802a02bc358812b0a8a151c272823f043a000c5cc8c47176a2d145bf8bfb041e296497f412b802a02bc358811e8247000c1d3854314c20724a5f411f8d2e192432a86570c82047c5a28bfb2942253a00ac179002901062ed85c904f6000c1d38543073d007600190991769005605786b7037a057435a86490a8a151c320812307ee00742729097047e17c4134818902560104029801503962e62095d09700060e9c2ed85430b9204ac13d81d903972d1414a8b7e824702bc35b81bd0d6a15142a384e5047e17c40c48123075e425c0e5425780060e9c2a1854514c22afc55d94bf29a215342068af68397000c01f8b99188e2d145bf8af9027e2782091c0af0d6e1ad400185430eda2ed462b854d145902be0e5817302460bb42a18545050a02ba10ec0490e4e20c2057c0af02460bb49de81cb086e061409492d0815f0ec42ed8657086e0dac09183a505da150c2e4854907f60874957842904fa1014a35830f074202bc5c88b87296a2e04a5e8b8510320b7a057c3b1000600fc96c84350122095c05787230e32209c0b1881c843b048c21b83fb0762072c1d282ed00060e9c2ed86570a8617242a4818504fa51ac18783a107ea20ac457884f295e52fc17a94ba8383176c32b838327c21c0a0aacb910aea096a091c1cb02e60d340e582a9030a0c240c381bf02461acc2a194c703a610942ed865706d64712091c1cb0552) (ReplayFast.packedGroup 6 0x3e4813844b102a3e6c38884a71f7d05760288057087e21c20a9c4fb20b504be9f38f8482570b344a58002824f3f6c13640ab86f603ba03ec96912fe02ac4b7827300fa133c4b8898108e61b3486093030a421c1c1b4866b00c102ae055897e80fb25fc24f897b12e247144b983cb04e601f44be84550fc213e43de90c90f3a1f3c331840f12ee0e9c2fc90d70b46160c127897881db13f43de8813049a13b2072c14501be16ea06ac77d22b50036006800280930ffc02440a9a176000a016c4990315000e06a802d1d76039400180a901ce054c0db40e5805a3aec0c18db9005a3aec00180d5015238a44288f351e7223a4397873b0206127c0168ebb000638a406a8e7b034a3d5405480e7268206dc7a98087272a23e47a440d5805a05bc75d40a781da4cf2050c15721fe0cac0e0408f89320762041d1e30f25000e001816f1cf5000e0a68a2101ca1a04041925d1ea2049c0be8db917c64da418f8f35028234dc0768cbb011e033c01d80ff03523d5497a80a723ae0a0c05087232692239c7a2824903063ce420392c901aa12543988f5700060c2a050c17d1b72028407240a782fa36e4072872d01431ccc05380a0824f34dc20a841b08323d549b684c128e903965108d3702de039208cc277024a049c17f40e59e7a069c73d40cd87f21d5a062c74506861eba053c841063e3cd2050c1831e7101fe2169106805b06c401680e5019a00b471481b101ca1a140cc8f5502e636e407e80a7018a4e2c7a8807f01420ab4025812b1eae0464a17412b805a06c407281731b7203140d8802d0d0a039471481991eaa4e2c7a880a1055a0a2407e91fd0e621d0c0da85331ea6057435b81d109123d249098f448233082c18e8f18818b3cd40d8802d01ca1a140628e2903323d549c58f5100fe0284156805100960a240c48cbb02e605e46dc82391e7223a439a8725067a412c77a8311042e06ec9418f570f1209249668f44818b00ec01c8db902e232ea03fc3e307ae0f747a98f491e8a10e42599106805b0a2c0168f550326067c73d8f3d02e60c7c7a98f550a5e01fc06280cd82ee32ea062cdb901b2003a03fcdb9018a3cd2016c12b05163d4c01684c11e920f640278289023239ec0b98db9019a14cc7a8938b1a6e066c79e831f02f23cd479c82f700fe070a066c28b1ea600b42608f49023239ec0b98db9007604ac1ec804f05120334538412b81c203640698f51197643cc69b40cd805a12f40668be303963cd418882170d8e3d5c1bd812f0255072e01684bd17c6053c0ec8323063619cc78c820b1eae07d49954119851600b42608f49097a127c5f181911e7a0c7c03f81191b72126403041199ea60f64027811903660a5208ccf5307b2044607f907e80ff0cbc188402d819a04cc043802d1ea24dec1458f53005a3d4403f9335019a04cc0a78f351b7200ec144805d1a6e034c0c7819b1cf63cf4197831125f2031617b81791e7101fe1ef83d91e8a3d241ce91e4805b4cd40668133029e0a2c7a982890a660f8c0fc802d006601fc02e8d3703363cf41978311022101fe7a983e30a6603840a78f35266a36e401d807f010a021c1448be325e60314063861b08723d247da804f02320a8419981cb0222085c3638f5706f6155c13d85ae82333d240278fb505063d4c1f18085010e2f8c78c83110e2e1d640f8883d02323bd426285b10ab6155c36f917124fd07e6066813300fe014c13a8f3d0322066c73d8d3701424e4c87a81f9006909d61458f5307c614cc0668133029e4cd4144832f1e320c44026811181c209d46dc40cd85163d4c1448029021a39ec0c781911a6e3cf415680cd086210e47a88f4907c6013c18f83311e6a041c6dc811101f600bc5f1815503d219bc38d820303c61b1a066c10d1cf6063c69b81070052033417282b085170a2c14d82a91e7a3cd498a92fb096e39ec01480fb020e0cbc0c78db91e320c4469b804d055a0abc06682b18fea14aa157c43108723d447a483d713090ab606780e1018e10c47a842a985163cf40a88be31eaa064c73d91930962122c030429b85160c7c79e428b8322067c73d93151ea90a265f18147028a04e409f8f531e6a38a40df8db884a70c9c18d8493096203ba0c4c1891eaa064c1294189a3aa06c421884391ea23d2402783d702ee06140c48e7b01ca36e479c81911e7a0c7c1978f3506220c62129c1771cf50596115886a81f31e3c68140b985d2059487540ab84a625b44bd844d0c0640c44c086cd082a17d41ff883f108625d423184fb22c250ac3cf87c70fce109c29c94290172034c05590bf0562063c07c865d03b239f2129c96d12f6113430185f507fe05844ba84fb201e13c48b089770f7a1efc3f3879d100e50a4a1093cd26e646542c18253074e4a2448142858c3618542b8427ba14e079a13cc053215909b62238a81087909a617090ea84cb1a1c335826188e603ba12dc4710a22257a12bcfc721160cea00bd3350315004600b80108487145c28e8a0484230844781423f8d1219cc0f38ffa84630dcc4b9422d871a24fa112c38d127508761199173043318e44664205a7361f9200bd0f5002d080607590d48007000c1cb41ff80060c020fac003059107a600182be83cf000c99d41e580060a6a0f0c0030ab10766001876483af000c37e41d3800615420e5c0030875072600191ee8383)))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c04f8c0101570f7c02f409f97ca00745de82090a8214f40f787550e9202ac59780b317460b740098c0b0eb61ed404f80c7182102ce2a0853b05f2073a055cbe5003a2ef4104801f012f125c600401f8a8214f400e8bbd03de1c7402680131816016401f83df0e1a05f40c28b8901b22b9a00ec01318162b4c29f853b06460cb41998be5003a06f460083df075a1e343bf809f1822007c1bd848501dd007e0098c0b06462f9429d853f065a0ccc569801d037a30041ef83ad0f1a1dfc04f8c110ea61e0401f814b065e2ffc02c8ba3041e05f45c48097019e01b4027819f003e30142608c0e812f087c43580cd180a301c02784d0803b0c8c5f28333065a004c6058b2f05ba025c3b587d7003a300404f8c11283a0a045d1409f8a7a14ec34c821707ce168200ec01306460cb419982dd012e1e4c5978be518162b4c29f853d0a760e9c1ef83ad0f1a1e043a78739003a2e8c18b80b30cde29dc0208c0507820efc25184150a4a303a04bcb2f17ca302c569853f0a761cc43a48753003a2e8c18b866f01de120c1238c0080bf14fc29d83ac803f06448c98b6c8027122400f8b8900be2cbc2a0853d0a76300404b801306462ef4098809e8027300423e8097003e2e2402f8b2f0a8214f429d8be5015604e43378013177a027e0f787550e621d4c04f84f316da301425c930a80270c5c0098ba28273300423e80ab15a6150429e814302a2016429f853b0eaa1c743a9876909e60eb41a48c0507c21a5c25c934d182102ae5698209042e083c5de8c1117460cb419980aa8263081c5e9826b1829025e02f8b2f00b2150429f853d0a760bac16e8323177a048439787350e3a1e2c0f7806b0759007e0a88ad3003e074c0c1401f80be2cbc02c8ad30a8214ec0988c11003e2f4c09c8781012e3004247847f018e07245d1839317ca0be47f481ce827304c4608805f165e2b4c29d87390ea206fc5b682c1096204e4600848f018e07245d1801d17c904e60869243180a0b0424f853f0a7a025c1ea9304826304e402f8b2f02ca300404b87850f021ce40df879116da04c416041bf80b2479a0b2cad30a8214f4247847f03922f9410b814383de2ef4196833301dd04e602f8b2f00b22b4c29d87550eb61cc43a487530f0e025c600848f08fe07245f2801d1746031c6088131058204d68f38b6c826314fc29e849f097230141ed83c0818f1e240199310812f14fc29d83ad103e0f4c9c08c0680bf031c02f8be515a6082404b8bbc818f041c56985410a7a14ec2488c01012e2ef40f787550ea613cc9218c04812f0cb419981c080bf2b4c0df405995a601645c4813f028e051409c8b2f18162f940df8b5680b30164605814300bd016602c8b57026e017a034c17b15cd019e0b58b6c80bf05f4597405980be016403385410a7e14f40638b0d00d203ec086810716da2cbc04b81410e162f943aa832303de2ef2034c06900ce04d456985410a7e14f493c92431ffa127c60283c10f2e1d640f78130818f01a4033813515a614fc29e80e7018e49e49218ffd093e30141e087970eb207fc098cbbd06460cb45f281c102822cba063c06900ce04d42a0853f0a7a00c40148131125e041c0638283165e10540a08be506460c9c5de81ed0eb61e1c1df8c0507da059417341ff8a8214f40f741fb80624bba039c39100e649a20fcc23324d507d60708417000907c625d8689264d079e1c384010a2a058c3bc86370c5618c431c8360804f0e2c013412b8e0604aa0e8c9cb138a07444e089c91386001c4b49167137e14849e341d19392001c4e189690cca50da0e5c6650cbe25f40038a3c83870e2c2fe41b78a2e285a0c4c17704d1060e16c8673266a18fc0f341758d2a07a20b8c14d24b905a68be863b071644ea000c00112b5057600081fe82a70004131408b8002255203cc00105b5007e000801e80ef000445a40758002226a039c001112901c6000904c80df000444740578002220202ac00110f5014e00082ce806b000401a40518002022a023c001207245fc1e382a303f61ac4263847b0de900963008046800301d444f88850002229c44885e9004a19940038844804b21fc02a84fd1f9a199c03c887110ee19f481c888c80030004012807100de014402981b702a60972012c68f0722015a011d2eb0e8e20f2000c0010046009202bc2e120f500960ae87008047000437486ed00e601c403781b700ae014402984cd0a4a110403b85e1004a008c0b4817924d101ce00086e50dda1b3419a807100e60d4c25481e882bb13342934153804a008c0b440f987fe233a005c41d276500060288057087e21c443f800109f62212000c15300ae014400080f91ab2002c02b805311a61a3498440f982a6000402b805309a6132443b4001910a014402b805301f2127c0ae844f00021f747cd415d910a51dc47d83bb1171054e0ae8171030605d40a9827f1109054e028805700a6143407c847111de054c3de87bf0f3a201c88e88c10bea432c225937328f24a347cd417582e2060c0ae817511de235c13c84d328f223020bac171030605740c48175036209e42699031099a22c413888bc831340c44f4417582e205740c1903100a2014c3058401099a22c445e8175119d060e0ae8189030623520c4d44711fd05c60b88183899a1c020b8c8db02ba014402b843f00a6237c1dc88c91156) (ReplayFast.packedGroup 6 0x3a00ececd0066127c25b84c11f063df40a3804f07b200746e6803b005a0184663806d02bd01a60348f0280db3e0c1ec804f1d9a051c85a806d1d9a3e0c85a8f5d1b9a051c001800b0426238c9c5873523ce3a1a036cf5d1b9a00ec7c182cb1f0e4fb410b893480c3007425b84c11efa3b3403090b521e634fc0bb818f1d0d01866e68f8307b2127c83f80ff011100b6016808900c200746e684b71f0613047be83d9093e0442030c02d096e3b3485a90f31a7e066c01fc31f1eed00b625b8c1b03b200fc85a802d1d9a0c7c9c58060807f3b3400e8c1b03b219140c5831f021a00fc030cf77033634fa01fd44b27420d9c7d385cf03ae0ca4001401d9d9a00cc60d803f011e007201fc03f092e3dea02bc32b1eed00ce07080d901a63e0466390f31a7d00767ae84b71f0613047be83d9009e3b340a384bd093e306c00e8303216a00cc24c80611eed00ce7668f5d023a3e1c0cd83f900574dec69f401d8296041c60d8209042e083c78f8f871e060dec0f0401987c6015c8f28f80801734fc02e8ecd1eba000c60c8c1b000202b40cd8f77031e00f40978e87021a4bec7c1806d1e3e0bec12484070662002c7be936d098202140a5802b0032021c7f882dd079a04544a8856f0aae03c200cc033074607a40ef400b85f60954125828d0072084c0a280df07b2007409d90dd0032402426b86a128521084005406d9d9a066c1978f76802b04f42538f7b1f0e0f6c01c804b01363ce400a84f3251a1e143c0879103d60ed42b385690b22105478f809f00d900560258f871ef6129c09e809b1e720f6c01c80ab0f221eac26f85990e1a0364766817d002902ae04d8f3907b600e40f583b50ace15a42c3858b082a3c7c49a809fa5ca034469f409b87b600e406d82150e2a1c3449a87530f2213cc2c381ea802b37348e384d327da005204bc09703023b3204bc46308623e14045c193011305dc74340719836038406f80d31f023ce469f91c304be09bc0ce40699eba306c1048213042e3c7c79c81e51f0d019e027805d25ce3df202fc17d1b9901660b78e8680af0f641ef8f7d073a3dea026c37b1836015c0268f5d063a3ddc192811302aa3a1c0d18e3680af0dec1108c1b020e042408590f705320a5c0d5404d868200a4018822102a64a0c133804d05963e02026ccc70376078c2a592830492126a00fc08923cd007602783d901c9004e11080568003007c0008c0107e201c45c480f508ca105402c8c0b00ce004c5ab801d165e03f4026804b0a8214fc29e818115ce01a460283c50f261c2c048805e80d3007c2168c0f00262d5c00f842f035a2c32033c49f003e0004600801316ae12942538c0f00fe3012026c03b00720134597401f803e302c02cc0010912300200fc01316ae01645c4801f01fa04140338b2e803f01645c4801f00be05f4597806900262d5c02585410a7e060457380910e161cf40814069807600e40348b2e803f01645c4801316ae007c58681a100bf05bc5b6401f80262d5c252801f181d016660383e300262d5c299801d165e01640cc8c0e80b3004c5ab803b00be0654586801f00b21e6426e401f800230040098b57093e129c9738c04803b025c000c01d000202ac6054001803a14fc29d83ad0136301c1fb809f1712056c07a80510406022c59783e107aa007c6088c050eaa0004998874917ca02cc5d1409f813601c4603409b8a7e14ec00e881e8117007429f853b011630441f083ac8117007429f853b075a055c2a0853b00d60f741ea8c07180a01d45e980711712007c07a875526621d245d181cd04a201a2038c01316ae06340ca819916da2c349c58c0e80bf004c5ab804b00b206340ca819716da2c345ff835717a6037c0368213040e2f9418e8bbc803b00745c487810e72004c5ab805f165e03f49cc405f803a2e2402f817316d9017e009818d16ad01360c28ae6803f14f41ef83dd07c20f546058c07182230140ad80f5019a4cc45de812d174500763c0873900262d5c00e91fd165d00763c2803f00262d5c02585410a7e05ec0b58ae716da02440828708802700745de809f029e0c7c5ff801f1802004c101820b040e30445e9807101e603a404d8b888027017c597803b003e300404f814f003a2ef40268013181601642a0853f0a7a07bc3ad871d0eb21e1c045822301962f4c0108c0707c648b438b8ae7019e035c1f48b0d180a475420a83be80430fc407b80208197027c04582230a8214f400e8bbd03de1c7402f8b2f0076007c600831f17fe01340098c0b00b24e5c60383f1115a00845c480eb0137066c586408b8a8214f400e8bbd03de1d543a4801f1802027c0a78013181614ec5d180cb0492022c1f183e7180e304403a822b17a6026c1288ae68117150429e801d177a07bc3aa87490a762e8c065809f0636017c18a875b0f6a1d64597803b003e30040a7804d00b21c5c067808b182216842cf8697057a4f645e9405f803e300404f832706362b4c0de401f813e0c7c5ff814f003a2ef40098c0b0a8214fc29e853b07be017c5978107003e082c1038c1117a60eb43c687850eb21e440f98291161a08a41f78c050782127c099405f8026302c1ef809f063e2ffc00e8bbd00b2150429e805f0f1a1e043ac873903de07cc103828305222f4c58680e921ea04d204fc01d177a004c60585410a7a2f9410481ef0eaa)) (q (ReplayFast.packedGroup 6 0x3e0c2538f7d066e127c03584e10d2e007476680311eba4fb4104828f1e3d00c60188f87042a471c79c4031800a38dc1f788f91a7e00ae0d08058803b06c40098f83000a38dc2538f7d066e00f40c6819708723a1c7bb801d21bd00a60d28e868027004c7c280051c6e00a49a08013000a4f8a009c03102de00c4009802b1f02001471b800b1b9a03f409b803b1d9a00f40cb938721be3ddc001843902363df439a80bd040e084c78f831d1eb900c60028e371d0e00c40c68ecc80633a1c009802b1f02056c0028e370016373407e81370096068469f92bf235241844288cc70872000c7ae80dd1efa084ca58401380563e040028e370016373407e8137009600c40ad80331d0e06840d18d3f1eee418442882a300063d7418880e30e36046c4f283d300261cd2019c16f006300ac7c08005007a001471b800b1b9a3b34070828301fa04dc025811b0e6a1cc40cb87630e863ddc0da829d0546000c78f8207285e1164161401385d6001471b800b1b9a04dc01d804b1eba4284009800301c6084c825936307ca3dec0638f8680570fdc0188e87000a38dc0d281a100563e12018c03124be4e2c002803c80633e140028e3702de00a60cc8ecc804308447c3401d85aa0a8c0148002801705f4005401982da3a1a00bc3eb08c9003e03f8f7a80173b340028e3702e606347434005802e002c097800b1f0a005c76681931d0e0014a2693a30a0900260268ecc800b002c7c280171d9a022c0058f85002e3b3400e8f830a5e051c24f80091ef600147be8019198e036418280211f01002600b8ecd003a3e0c0a3800b1f0a14bc24f80311f020f8c26e87ad0e620f8c00b8ecd01c2002c7c2852f092e37349cc8009033e00fc0074031800a3df4010c44500b9001600b8ecd003a3e0c0058f850a5e0edc0028339144900160198f81093e00747c183d90032005c766814700163e1429784dd0f561e441de8399076a3dec1e187b1004200c400240218406164401680211f0e000c988820d1e0500ce24f8019003a3e0c1ec80171d9a051c0058f850a5e13743d587910786159c1da8f7b0f621e941db84b5183603840fa845f0406163c7c382651f79007600b8ecd003a04fc019401d802e3b340058f85096212ec60d801d0cde03bc0cf8056803b005c766800b1f0a00e47c0853101c2007427284e309723df402784bb02a2306c02e805b0006067c0c98f771d0e028418f8dcd1eba00ec2dd405d802e002c097405b802e3b340058f850a623df400c82ef04524a0411382211f0e08f47ae87a31e0500e600b8ecd007200c400e84b91efa013c25884bb093e006460d848d0912122c6e68f7b061a03bc1da87930f221cc43a9870d024213cc10181c705d6152c8fc8f02803b12e47be83d50039013606c8071198d00e600b8ecd1836051409f8f5d04a6373200cc0390032105400b8ecd00163e1402685310a5e3e047c183f70f664c2c0c5404d802e002c7c282c705264f9a01cc415002e3b340058f8500723e0c29793e70326147c74390df208628a201cc41500163e1425c8f7d082e107c7c0809d1a7d00c606c80d3198e025c69f4019802e3b340058f85003214bc2468f828033105400b800b00323e0409780171d9a002c7c2820103263a1a00cd335093e005c766800b1f0a038420b8f7d09723e0c0a383e314e5005e0be801902e2002c00b80591f06373424f8f8107c63e142968110805f10bc7be4029840e3c7a00cc0a7003205bc7438cc70122005c25c8f7d093e002c7c2841709123dec1da8729269100762448f7a8033497c7c04017829a04cc1608e8700163e1400b80e7125e1fd42824017835234fa005cc1b0016053497a801d1eba005c1e892fb1b9a00c407d810f02824d547be804f00323e041eb802f0052029c663402f9eba08241098217041e00b478f8f391f0e3c0c0268f7a8053037438d4019896e4c9c0f8811f0119005e00580170032331c06e81711f01005e00b8cc7003306040054017803a3d747c1814900523a1c005814d002e3df4260801926da4cd401880fb1b9a47947c0801f081a3dec033802d0e35005e00e8f5d1f0605241ec8039009e005c825873500523a1c00591e700bd005e0148e87012200747ae800b029a084c10b802d1e723e1c00b80751f01007618f8f77003a34fc01481a71d0d00a60b7800a803b288400540178f723dea005c01d005200bc85a800b28de0c7c7438f7700b643cc00b405b834e34fa005c029005e42d400e805b232605dc9c58cc70a4e002c3fa919e80b7007499a8ecd005200bc85a8e87031e34fc879818a805f007498a802f07a2062c95f87f50a4d00be98a8e87005e3b32019c48d1b9900be0c78d3e80533b3400e806d00523df400e8ecd00663d740a2802f1f06006402e843925ce0b4c8ea93351ef63e04663806100b6076a02ec0291efa00bc7c180191d9a0074019805d266a0182017c0291efa4c5474383ed003a3b340c792fb03f634fa014cecd1836013c0428151262a3a1c0438dcd007601a47ae818f03224bec97a8d3f1eee00bc014810f066203bc2a9800301ca05fc1ed90a1106a3e1a034c085262a3a1c0348ecc810f007499a4085803a4cd47c183d91d9a013c00e803300c201b6a378e8700d3064401f40619b9a003c7c1402d9eba083c034400f9d9a00ec0a38a711eba3b340a381b5018a) (ReplayFast.packedGroup 6 0xffc22a80590f7a1e743e788cd28364f34a108621046608d42c7926a804b0dcc031402380521b4200dca01089a27da007c00f04760dfc7ff86730d9e01e40c3837c801f0014010801b143a003c01480210036008c134816113f2228486694370ffa0204507903f140640dc02c84f7014a07f451d40238042291200dc00f003609a40b080991431006e00780290046102a007c00f0042291a007c9f706fe003c2f5801b231e0e1401282a50079009633b80b906fe08ec36785830b26163455e8ac10bf219bc9449235076601bc01a851314fa02d401282b324e1006e300837f001e00ac50d816101f100461bf8fa6801f00845678ab514ce289430083ff0bd6115487e80ed14161e743e793cd24c2508405685830566003c93881250036004415382a32285008e1bf83852741006e8b7827727f6006a00ac4ff003a170a009c0150fea247c5238601004625fc009919d02c20eac51c8a1b0cfa145c36e88130fa212b4518802d1f9e2832016c04913ed008e00a802314720eac0324023802a1fd452380430046459410d4023802a1fd4523856705d6247c2f68899113a0a0c81d8c27102600b43ba87cf14861634798803d0ada01ec7c782bb057a0f5c2d4854b00463c141438f8b118e3d8418393ad00c9010e00a838f00c9010615a890a8063001c002402b8e0e01c2014c65f022d00661c58018803f17ac01840098d0e011a002c08500fe00244bd8005148100260338a1705ae00242dc85b7003e01d2004ca3f142e019c92a87fd207e3f5405f8a22800b1a3c3668673025207a416c81d308de11dc0028503069a00241ca93c7048200a4021823f0a4a0144029866d00820bcc02a80c32711002650b816300ce00248c389448013019c50b8045147d00160338129000a0e0436681d30d1e285c51f870703961bdc3fa8073070a00ac0044005800a43643834067942e28fc042835502c60dcc033807d010601dc516900f13e5021604280211391021603f8a408107285c27f8a2280ff285c28b8a3f2306285c28b8a3f00fe40744f9407f942e145c8bd407585a228fa039ca3f12521b4a038d19d04d20052036ca1b1402272c0f38948805b19cc3448ffb22e200b413d40518d1e0142035c6171f6501a6430816310f9019e1ba891a80cb001c009406380fa25ca025c605009501864db90cc80bf0d644078373237e417c7e2405d847617e40319015274d016e06a860880b30ffca3f400f9432001c5218059056606241bf89f51016003c93881c509ee28bc18b943506b6160c0d785c114890086010870722a100861c8815d02f2008202cc70700190026383800880af059c875405182aa4efa027c70300290036166800c80130b34004404d8b0612aa025c22f0eba102412c403f8d2a098201ec601040a1882001c2cd06ba000a01dd207142900e636a86d70c5a18bc2dc804506bd002600480028067074449c40318c0a0ae2017c00712e500b625881748057096c3fe402985c64fda00dc5c70555004611b827d0b960462007d37f002208ec015864d06ce0dac014802d22560e1433a864b04fa179413b81c524e21bfc001801b02d61bfc3678ee9005e00c4522942512ba003a018cee92036145c50c8095142500be0db8a4080371bfc002821305d60d5412480df058a0514175823b0c9a0d9c1c28675005e406c52288a1114a28cc00d869525f2136c507402f901e1c3c0178a3113de44e4517402f90261f441758095112e290c44981dd0b2a4eaa016c011005200ac325937f24e21b3c4ae86ff0b5206bc7b94029a4e200ac01486930b5100a6016937f0dfe004413b9271062e0c4401582490d2600a2016c23b005619348a0402b847600ac0b9939e805700449bf812524e209dc124912b062e51742d489db0dfe00a60d780031ee633646ef802901b605048f883448053001417b8dde802308ec938827726360dac0b7927104764dfc13b931b06ce0c7c1908fa70dfe00dc0dc929b0021008633580730245007e82c877d22d1007636c87fd207e02fa00cc635101e1ddc2da87bf02d1005e3de87c10faa087200ac2cd0151004e1c191c50009003e2d48eea80170ff436582330d86183c2e2400980ca2822002c00b0012002c0028e37001e34fc06881a10032331a007c16f000a38dc74381a51f0a06040058cc701ba0e6c7c0400b801634fc0028e37005600f2005c00f00263e0c00a8f850a5a3e0400583d307b200bc9bc400b80263e0c00780151f0a14b47c090330a5e3b340028337002e105421784331efa132400583c3076a159c0938f7a8017001471b800b1b9a03f409b8082802f001471b8f9f005100560098f83002a0f4c1f1937b1f0100560078013002e3df400a8f81216a05bc0738e870302331c080801d001637340028e371052080c016815900a100560098f83000a38dc21891d526f6331c1f883f90029005e00780130872007c00b90b4803f10e4073935b11ba4fc49798cc723523a1c051801f07d64dea00fc0051c6e002c6e680fd026e012c60d8f81003a0a14078846b0aaa1574010871a803b001471b800b1b9a04dc7bd840d003d005e0758016801f003c0028e370016373407e813723b9003e0098f83000a38dc0058dcd01fa04dc025849f066e129c7be811b0e6a007498792e3001e3e0200ec0051c6e002c6e680fd026e046c39c87990026))) (q (q (ReplayFast.packedGroup 5 0x3c0068009143a2484003898106ee3f1c3fe903f1faa004c1bc8a0f0022291412b8fcf146500460068a1d001e2484004800713023f1c3fe8fd506ee40fc00983790182283a007c011143a003c0038009139a00944c086650bd21b4c3fe903f1faa004e4e680bf1451004600780090bd2001c0088973138649543fe8fb703862842008c009015e0032007c007001e1b3c0068009002202dc0098a1d0cd60b8401f9437141d004e004800f06fe1b3c00685e9015e25cc335866505c23e9c01f822d140a090c33f91568023003c334837f05c2048c7d3805700ba0754029400b842a11341fe80090bd21e74058841107c2002c29d853d0a7e31141d687070f1a1a5c9eb400b87fa180c2f486c5283620cc04981f8801300545238009141a002c51340098012005438180128013286c5138009002a291c00c80111395002600a8a470a2e25241c68015148e25248bb88130f9e002400e801e8013002400ac6db00420052004ca43148e289c00d88130f9e002400fd2610019002600f849f1486160c2c680091471007e5138a0d148e002ea22880f205a002c006401b933a286a004ca0d22fe280430186910e0e290c006801b0bd60ff45138463188a31240048a470a0e265c40987a10f9e00ac3ec8f290c2a252200ec0090b061c0c05d400980420022001c60509fe201c38887fd207e20143e7879d0bd211542099037279e007ca10942b0a72188403492b7056e0bc2000c00700061b241c191c50b86000440284ff003a24e4485804100960032001c021000619ac01b8122803b058c00e8038802f06448914015948e002400685eb144e00541ca89491436002c4e58605002d00560068009144e17ac00a8525278e01b200aca1b00d6002c4e587bd0f8200a43e787d51472001c4bf82d722e62524a31920705660132005ca0d0fc2286a004c00b001a005486085211396008ca2b8009144e286c0148a388047286c0068949070a17ac1198605144e456c02d82190f790056005800d0bd60e54036400b8d1a00342f593030036118c4e58a01144e002c1fe85091292186450d905900521ef40648a3880170e1c60f800a801b27dc00689bd13d6058c0188025000a00544f6400d801a00844fc400d800a27dc01a800d070a08948b2896d0cca3e9c1d5836f13e227ac33e85170ff1003601189e913ee003438f880f0e1e40b40038823053e261a011c9f7001a1c7c407870f000e17a401a80c1004500d64de838b006227dc4de800d00be25b2006c50b13d9000e0108705001e013c001812b001a13f41b1402d841a0bf2015c0c914c6113c30187a10f9e108c8879428805317fc29e81630bd6) (ReplayFast.packedGroup 3 0xe000800f00422712000c00d0012002c003800f004200440e8803312d20004411824900050046004800d0016001c0078021004a170c3fe903f22b5002e003800f0042003400485e9005e270c1188665002227ec1a886031422118c3698061100a002c0fb40119422003c004802f0cca001c01089c3046221e443e800d08aa4334122880510061ff4403893f0f9e1d9c7ea87110fea0e549e38707260613dc34b8a050a6a14e426a84d9036600440099421095617fc2c1803a802723dc842802c8023005c91f400f80120044300800f001a02bc01789131f8e009c3fe89c31f6e514450280c11f9e286412b8a128023)) (q (ReplayFast.packedGroup 1 0x2c0008003004a00444ba81630cca0cfc8a284f70ffa40fc7ea8347070a01aa008c00f0042001c0048003004a0004005800d02c627f428a833f12e9) (ReplayFast.packedGroup 0 0x5001200340078021000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27309 : (runProg 6 (evenMask 217) (s27309,get4 s27309 0) p27309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h91 h96 h106 h110 h112 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27309 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z966,(R (R (R Z5606 u32 32) u96 96) u126 126),Z966,Z966⟩,⟨(R u53 Z1885 53),Z6537,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),Z7196,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z169 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1128,Z5738,Z1128,Z1128⟩,⟨(R u106 Z2166 106),Z6752,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3013 57),(R Z7352 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z5060 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1316,Z6038,Z1316,Z1316⟩,⟨Z2406,Z6911,Z2406,Z2406⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),Z7529,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z5351 u32 32) u96 96),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u78 Z1543 78),Z6294,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2665,Z7057,Z2665,Z2665⟩,⟨Z3613,(R Z7758 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4138 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1996,Z6578,Z1996,Z1996⟩,⟨(R Z2880 u64 64),Z7230,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4465 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1167,(R (R Z5800 u112 112) u126 126),Z1167,Z1167⟩,⟨Z2191,Z6787,Z2191,Z2191⟩,⟨Z3083,Z7403,Z3083,Z3083⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5126 u32 32) u96 96),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1374 91),Z6102,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2444,Z6944,Z2444,Z2444⟩,⟨Z3373,Z7606,Z3373,Z3373⟩⟩,⟨⟨(R u15 Z716 15),(R Z5383 u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1698 65),Z6358,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2690,Z7089,Z2690,Z2690⟩,⟨Z3684,(R Z7826 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4262 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2026,Z6662,Z2026,Z2026⟩,⟨(R u121 Z2932 121),Z7269,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z317,(R Z4512 u102 102),Z317,Z317⟩,⟨Z1205,(R (R Z5845 u112 112) u126 126),Z1205,Z1205⟩,⟨Z2233,(R Z6838 u64 64),Z2233,Z2233⟩,⟨Z3103,Z7438,Z3103,Z3103⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,Z6162,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7001,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3430,Z7661,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5512 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z6414,Z1789,Z1789⟩,⟨(R u53 Z2732 53),Z7126,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4371 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1107,(R (R (R Z5689 u102 102) u112 112) u120 120),Z1107,Z1107⟩,⟨Z2056,Z6722,Z2056,Z2056⟩,⟨(R u57 Z2948 57),Z7301,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4649 u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5978,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2268 u42 42),Z6889,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3234 u64 64),Z7477,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,(R (R Z5294 u112 112) u120 120),Z599,Z599⟩,⟨Z1473,Z6226,Z1473,Z1473⟩,⟨Z2608,(R Z7035 u64 64),Z2608,Z2608⟩,⟨Z3547,(R Z7704 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z913,(R (R Z5568 u112 112) u120 120),Z913,Z913⟩,⟨(R u4 Z1834 4),(R Z6490 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),Z7173,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1928,Z6546,Z1928,Z1928⟩,⟨(R u53 Z2818 53),(R Z7201 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4448 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1132,Z5744,Z1132,Z1132⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6758,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7365,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5081 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1328,Z6054,Z1328,Z1328⟩,⟨(R u15 Z2410 15),Z6917,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3317,(R Z7545 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z5357 u102 102),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1568,Z6309,Z1568,Z1568⟩,⟨Z2669,(R Z7067 u64 64),Z2669,Z2669⟩,⟨Z3635,(R Z7786 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4162 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2005,Z6602,Z2005,Z2005⟩,⟨(R u57 Z2914 57),(R Z7237 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4478 u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,(R (R Z5812 u120 120) u126 126),Z1177,Z1177⟩,⟨Z2207,(R Z6792 u64 64),Z2207,Z2207⟩,⟨Z3088,Z7412,Z3088,Z3088⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z5134 u102 102) u120 120),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u91 Z1378 91),Z6118,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),(R Z6958 u64 64),(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,⟨Z3380,(R Z7632 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z720 15),(R Z5391 u109 109),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1724,Z6370,Z1724,Z1724⟩,⟨(R Z2713 u120 120),(R Z7106 u64 64),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3719,(R Z7836 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4268 u102 102),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,(R (R Z5656 u102 102) u112 112),Z1076,Z1076⟩,⟨Z2030,(R Z6671 u64 64),Z2030,Z2030⟩,⟨(R u121 Z2936 121),Z7276,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z330,(R Z4592 u109 109),Z330,Z330⟩,⟨Z1211,(R Z5855 u126 126),Z1211,Z1211⟩,⟨Z2237,Z6857,Z2237,Z2237⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7448,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5245 u32 32) u96 96) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6170,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7010,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,(R Z7672 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z882,(R (R (R Z5517 u32 32) u96 96) u120 120),Z882,Z882⟩,⟨Z1813,Z6426,Z1813,Z1813⟩,⟨(R u117 Z2738 117),Z7134,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4406 u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1115,(R Z5717 u109 109),Z1115,Z1115⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),(R Z6730 u64 64),(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u121 Z2974 121),Z7312,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4658 u112 112) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z5990,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2284 106),Z6895,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3245,(R Z7487 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z5327 u32 32) u96 96),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1496,Z6246,Z1496,Z1496⟩,⟨Z2623,Z7039,Z2623,Z2623⟩,⟨Z3581,Z7721,Z3581,Z3581⟩⟩,⟨⟨Z917,(R (R (R Z5589 u32 32) u96 96) u102 102),Z917,Z917⟩,⟨(R u68 Z1848 68),Z6502,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),Z7179,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3883,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z986 4),(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1948 u46 46),Z6561,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2843 117),Z7209,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,(R (R Z5789 u109 109) u112 112),Z1146,Z1146⟩,⟨(R u106 Z2177 106),Z6764,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3039 121),Z7385,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5118 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1337,Z6070,Z1337,Z1337⟩,⟨(R u15 Z2414 15),(R Z6931 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3337,(R Z7566 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z5361 u102 102) u126 126),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u91 Z1592 91),Z6326,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2675,Z7071,Z2675,Z2675⟩,⟨Z3642,(R Z7802 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4175 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5641 u32 32) u96 96) u126 126),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2012,Z6622,Z2012,Z2012⟩,⟨(R u57 Z2920 57),(R Z7247 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4488 u102 102) u112 112),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1181,(R (R Z5824 u109 109) u120 120),Z1181,Z1181⟩,⟨Z2219,Z6818,Z2219,Z2219⟩,⟨Z3095,Z7424,Z3095,Z3095⟩⟩,⟨⟨(R u91 Z535 91),(R Z5146 u126 126),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1386 91),Z6130,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2463,Z6972,Z2463,Z2463⟩,⟨Z3413,Z7640,Z3413,Z3413⟩⟩,⟨⟨Z758,(R (R Z5399 u112 112) u120 120),Z758,Z758⟩,⟨(R u106 Z1740 106),Z6382,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2717 u120 120),Z7110,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3729,(R Z7852 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4290,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R Z5675 u102 102),Z1088,Z1088⟩,⟨Z2040,(R Z6686 u64 64),Z2040,Z2040⟩,⟨(R u121 Z2940 121),(R Z7282 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4606 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5895,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2241,Z6872,Z2241,Z2241⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7460 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z5261 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1436,Z6182,Z1436,Z1436⟩,⟨Z2582,Z7020,Z2582,Z2582⟩,⟨Z3496,(R Z7677 u64 64),Z3496,Z3496⟩⟩,⟨⟨Z890,(R (R Z5525 u102 102) u112 112),Z890,Z890⟩,⟨Z1817,Z6450,Z1817,Z1817⟩,⟨(R u117 Z2742 117),Z7146,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4428 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1119,Z5724,Z1119,Z1119⟩,⟨(R u57 Z2095 57),Z6736,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2981 121),Z7333,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4674,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1294,Z6006,Z1294,Z1294⟩,⟨(R Z2319 u46 46),Z6902,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3257,Z7502,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5343 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1505,Z6258,Z1505,Z1505⟩,⟨Z2646,Z7044,Z2646,Z2646⟩,⟨Z3586,(R Z7731 u64 64),Z3586,Z3586⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5593 u32 32) u96 96) u102 102),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u68 Z1857 68),Z6512,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),Z7186,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4127,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z999 68),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1984,(R Z6567 u64 64),Z1984,Z1984⟩,⟨(R u117 Z2847 117),Z7220,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4461 u32 32) u96 96) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1161,(R (R Z5794 u109 109) u126 126),Z1161,Z1161⟩,⟨(R u110 (R u106 Z2181 106) 110),Z6782,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3072,(R Z7396 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z440,(R (R Z5122 u32 32) u96 96),Z440,Z440⟩,⟨(R u91 Z1368 91),Z6082,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2418,Z6938,Z2418,Z2418⟩,⟨Z3353,(R Z7577 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z712 15),(R Z5369 u120 120),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1659,(R Z6346 u64 64),Z1659,Z1659⟩,⟨Z2681,Z7079,Z2681,Z2681⟩,⟨Z3651,(R Z7817 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4206 u102 102),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1056 117),(R (R (R Z5645 u32 32) u96 96) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2021,Z6634,Z2021,Z2021⟩,⟨(R u57 Z2927 57),Z7263,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z281,(R (R Z4500 u102 102) u120 120),Z281,Z281⟩,⟨Z1192,(R Z5838 u112 112),Z1192,Z1192⟩,⟨Z2224,Z6827,Z2224,Z2224⟩,⟨Z3099,Z7432,Z3099,Z3099⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z5222 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1390 91),Z6145,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6990,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3420,(R Z7651 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z814 1),(R Z5406 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z6402,Z1773,Z1773⟩,⟨(R u53 Z2725 53),(R Z7117 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4302,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1100,(R (R Z5684 u102 102) u109 109),Z1100,Z1100⟩,⟨Z2047,(R Z6712 u64 64),Z2047,Z2047⟩,⟨(R u121 Z2944 121),(R Z7291 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4622 u109 109) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5962,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2249,(R Z6883 u64 64),Z2249,Z2249⟩,⟨(R Z3183 u46 46),Z7466,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z589 68),(R Z5287 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1469,Z6202,Z1469,Z1469⟩,⟨Z2601,Z7028,Z2601,Z2601⟩,⟨Z3505,Z7691,Z3505,Z3505⟩⟩,⟨⟨Z901,(R Z5557 u126 126),Z901,Z901⟩,⟨(R u4 Z1827 4),Z6466,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z7162 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1124,(R Z5731 u109 109),Z1124,Z1124⟩,⟨(R u121 Z2123 121),Z6746,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3001 57),Z7341,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z384,(R Z4694 u120 120),Z384,Z384⟩,⟨Z1302,(R Z6026 u64 64),Z1302,Z1302⟩,⟨Z2402,Z6907,Z2402,Z2402⟩,⟨Z3261,Z7516,Z3261,Z3261⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z5347 u32 32) u96 96),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6274,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2660,Z7051,Z2660,Z2660⟩,⟨Z3594,Z7742,Z3594,Z3594⟩⟩,⟨⟨(R u91 Z954 91),(R (R (R Z5597 u32 32) u96 96) u102 102),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1863 68),Z6528,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2786 117),Z7191,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R (R Z5607 u32 32) u96 96),Z970,Z970⟩,⟨(R u117 Z1909 117),Z6538,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),Z7197,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z170 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1129,(R Z5739 u120 120),Z1129,Z1129⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6753,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u121 Z3026 121),Z7356,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5075 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1317,Z6042,Z1317,Z1317⟩,⟨Z2407,Z6914,Z2407,Z2407⟩,⟨(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R Z7530 u64 64),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z5352 u102 102),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R (R Z1548 u96 96) u126 126),Z6298,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨Z2666,Z7060,Z2666,Z2666⟩,⟨Z3620,(R Z7762 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4142 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1010 68),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1998,Z6590,Z1998,Z1998⟩,⟨(R Z2881 u64 64),Z7232,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4466 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,(R Z5801 u112 112),Z1172,Z1172⟩,⟨Z2194,Z6788,Z2194,Z2194⟩,⟨Z3084,Z7405,Z3084,Z3084⟩⟩,⟨⟨(R u78 Z472 78),(R Z5127 u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1375 91),Z6106,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6945 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3375,Z7621,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z717 15),Z5384,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u65 Z1700 65),Z6361,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,Z7092,Z2694,Z2694⟩,⟨Z3691,(R Z7831 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4263 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1065 117),(R (R (R Z5650 u32 32) u96 96) u126 126),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2027,Z6666,Z2027,Z2027⟩,⟨(R u121 Z2933 121),Z7270,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z323,(R Z4526 u112 112),Z323,Z323⟩,⟨(R Z1207 u32 32),(R (R (R Z5848 u112 112) u120 120) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2234,Z6842,Z2234,Z2234⟩,⟨Z3104,Z7442,Z3104,Z3104⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5241 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1409,Z6164,Z1409,Z1409⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7003,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,Z7665,Z3470,Z3470⟩⟩,⟨⟨Z859,(R (R (R Z5513 u32 32) u96 96) u109 109),Z859,Z859⟩,⟨Z1790,Z6418,Z1790,Z1790⟩,⟨(R u53 Z2735 53),(R Z7127 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4372 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1108,(R (R (R Z5691 u102 102) u112 112) u126 126),Z1108,Z1108⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z6723,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R u57 Z2951 57),Z7304,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4650 u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5982,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2270 106),Z6890,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3235 u64 64),(R Z7478 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z5296 u112 112) u126 126),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1474,Z6234,Z1474,Z1474⟩,⟨Z2610,(R Z7036 u64 64),Z2610,Z2610⟩,⟨Z3548,Z7706,Z3548,Z3548⟩⟩,⟨⟨Z914,(R (R Z5570 u112 112) u126 126),Z914,Z914⟩,⟨(R u4 Z1836 4),(R Z6492 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2752 117),Z7174,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3880,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z980 4),(R (R Z5622 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1931,Z6549,Z1931,Z1931⟩,⟨(R u53 Z2820 53),Z7204,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4450 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,(R Z5745 u126 126),Z1134,Z1134⟩,⟨(R u110 (R u106 Z2174 106) 110),Z6761,(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,⟨(R u121 Z3036 121),Z7368,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5102 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1329,Z6058,Z1329,Z1329⟩,⟨(R u15 Z2411 15),Z6920,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3319,Z7555,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z699 78),(R Z5358 u102 102),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u15 Z1569 15),Z6310,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2670,Z7068,Z2670,Z2670⟩,⟨Z3637,(R Z7790 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4163 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),(R (R Z5638 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2007,Z6606,Z2007,Z2007⟩,⟨(R u57 Z2916 57),Z7240,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z225,(R (R Z4484 u102 102) u109 109),Z225,Z225⟩,⟨Z1178,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1178,Z1178⟩,⟨Z2212,Z6798,Z2212,Z2212⟩,⟨Z3090,Z7421,Z3090,Z3090⟩⟩,⟨⟨Z493,(R Z5135 u102 102),Z493,Z493⟩,⟨(R u91 Z1379 91),Z6122,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2452 u79 79) u112 112),Z6964,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3382,Z7633,Z3382,Z3382⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5393 u109 109) u120 120),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z1734 u42 42),Z6374,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2714 u120 120),Z7107,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3725,(R Z7841 u64 64),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4272,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1079,(R Z5657 u102 102),Z1079,Z1079⟩,⟨Z2032,(R Z6672 u64 64),Z2032,Z2032⟩,⟨(R u121 Z2937 121),(R Z7277 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4594 u112 112),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1229 u96 96),(R Z5860 u126 126),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2238,Z6861,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7451,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z5246 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),Z6174,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2560,Z7013,Z2560,Z2560⟩,⟨Z3491,Z7673,Z3491,Z3491⟩⟩,⟨⟨Z885,(R (R (R Z5519 u32 32) u96 96) u126 126),Z885,Z885⟩,⟨Z1814,Z6430,Z1814,Z1814⟩,⟨(R u117 Z2739 117),Z7135,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1116,(R Z5718 u112 112),Z1116,Z1116⟩,⟨(R (R Z2081 u112 112) u120 120),Z6731,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7314,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4665 u112 112) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,Z5994,Z1288,Z1288⟩,⟨(R Z2293 u112 112),Z6899,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3246,(R Z7488 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z679 78),Z5329,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1498,Z6250,Z1498,Z1498⟩,⟨Z2634,Z7041,Z2634,Z2634⟩,⟨Z3582,(R Z7722 u64 64),Z3582,Z3582⟩⟩,⟨⟨(R Z938 u27 27),(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u68 Z1851 68),Z6506,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),Z7180,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3884,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z987 4),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1949 u46 46),Z6562,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2844 117),Z7213,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4457 u32 32) u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1156,(R Z5790 u109 109),Z1156,Z1156⟩,⟨(R u106 Z2178 106),(R Z6778 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7386,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1338,Z6074,Z1338,Z1338⟩,⟨Z2415,Z6933,Z2415,Z2415⟩,⟨Z3341,Z7567,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z709 15),(R Z5366 u112 112),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1594,Z6330,Z1594,Z1594⟩,⟨Z2677,Z7072,Z2677,Z2677⟩,⟨Z3644,(R Z7807 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4178,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R (R Z5642 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2013,(R Z6626 u64 64),Z2013,Z2013⟩,⟨(R u57 Z2921 57),Z7251,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4490 u102 102),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1182,(R (R (R Z5833 u109 109) u120 120) u126 126),Z1182,Z1182⟩,⟨Z2220,Z6821,Z2220,Z2220⟩,⟨Z3096,Z7426,Z3096,Z3096⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z5168 u109 109) u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1387 91),Z6134,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2472,Z6976,Z2472,Z2472⟩,⟨Z3415,Z7641,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5401 u112 112) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z1746 106),Z6394,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2718 u120 120),Z7112,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4291,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,(R Z5677 u102 102),Z1090,Z1090⟩,⟨Z2042,(R Z6688 u64 64),Z2042,Z2042⟩,⟨(R u121 Z2941 121),Z7285,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4608 u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1234 u96 96) u120 120),Z5914,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2242,(R Z6873 u64 64),Z2242,Z2242⟩,⟨(R Z3180 u64 64),Z7461,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z5262,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1446 u96 96),Z6186,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2585,(R Z7021 u64 64),Z2585,Z2585⟩,⟨Z3498,(R Z7681 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z895,(R (R Z5528 u102 102) u120 120),Z895,Z895⟩,⟨Z1818,Z6453,Z1818,Z1818⟩,⟨(R u117 Z2743 117),Z7150,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4434 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1120,(R (R Z5725 u109 109) u112 112),Z1120,Z1120⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6740,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7334,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4678 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1296,Z6010,Z1296,Z1296⟩,⟨(R Z2320 u46 46),Z6904,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3258,Z7510,Z3258,Z3258⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1507,Z6262,Z1507,Z1507⟩,⟨Z2649,Z7045,Z2649,Z2649⟩,⟨Z3587,(R Z7732 u64 64),Z3587,Z3587⟩⟩,⟨⟨(R Z943 u27 27),(R (R (R (R Z5594 u32 32) u96 96) u102 102) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u68 Z1859 68),Z6514,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),(R Z7187 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4128,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1986,(R Z6568 u64 64),Z1986,Z1986⟩,⟨(R u117 Z2848 117),Z7227,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4462 u32 32) u96 96) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1162,(R Z5795 u109 109),Z1162,Z1162⟩,⟨(R u106 Z2182 106),Z6784,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3073 u64 64),(R Z7397 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z5123 u32 32) u96 96) u120 120),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1370 91),Z6094,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u15 Z2419 15),Z6940,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3355,Z7586,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z713 15),Z5370,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u1 Z1663 1),(R Z6348 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2683,Z7080,Z2683,Z2683⟩,⟨Z3671,Z7820,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4230,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5646 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2023,Z6646,Z2023,Z2023⟩,⟨(R u57 Z2928 57),(R Z7264 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z301 15),(R Z4502 u102 102),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1195,(R (R Z5839 u112 112) u120 120),Z1195,Z1195⟩,⟨Z2225,(R Z6828 u64 64),Z2225,Z2225⟩,⟨Z3100,(R Z7433 u64 64),Z3100,Z3100⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1391 91),Z6146,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6991 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3422,Z7654,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5413 u120 120) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1782,Z6406,Z1782,Z1782⟩,⟨(R u53 Z2726 53),Z7118,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4303,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1103,(R (R (R Z5685 u102 102) u109 109) u126 126),Z1103,Z1103⟩,⟨Z2050,Z6714,Z2050,Z2050⟩,⟨(R u121 Z2945 121),(R Z7292 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4624 u109 109) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),Z5966,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2250,Z6884,Z2250,Z2250⟩,⟨Z3211,(R Z7467 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z5288 u109 109) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1470,Z6206,Z1470,Z1470⟩,⟨Z2602,Z7029,Z2602,Z2602⟩,⟨Z3506,Z7695,Z3506,Z3506⟩⟩,⟨⟨Z903,(R (R Z5562 u109 109) u120 120),Z903,Z903⟩,⟨(R u4 Z1828 4),Z6470,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),(R Z7166 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1125,(R (R Z5734 u112 112) u120 120),Z1125,Z1125⟩,⟨(R u121 Z2125 121),(R Z6747 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3002 57),(R Z7342 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z387,(R Z4696 u120 120),Z387,Z387⟩,⟨Z1305,(R Z6028 u64 64),Z1305,Z1305⟩,⟨Z2403,Z6908,Z2403,Z2403⟩,⟨Z3263,Z7520,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1531,Z6282,Z1531,Z1531⟩,⟨Z2661,(R Z7052 u64 64),Z2661,Z2661⟩,⟨Z3595,(R Z7747 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z956,(R (R (R Z5600 u32 32) u96 96) u109 109),Z956,Z956⟩,⟨(R u68 Z1864 68),(R Z6530 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),Z7193,(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z973 4),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),Z6541,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2810 53),Z7199,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z171 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1130,Z5740,Z1130,Z1130⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6755,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u121 Z3027 121),Z7360,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5076 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1319,Z6046,Z1319,Z1319⟩,⟨(R u15 Z2408 15),Z6915,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7538 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z5354 u102 102),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1553,Z6302,Z1553,Z1553⟩,⟨Z2667,Z7062,Z2667,Z2667⟩,⟨Z3632,(R Z7767 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4154,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2000,Z6594,Z2000,Z2000⟩,⟨(R Z2883 u64 64),Z7233,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4467 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1174,Z5802,Z1174,Z1174⟩,⟨Z2196,Z6790,Z2196,Z2196⟩,⟨Z3086,Z7409,Z3086,Z3086⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z5129 u102 102),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1376 91),Z6110,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),Z6948,(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,⟨Z3376,(R Z7622 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z718 15),(R Z5386 u120 120),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1706,Z6362,Z1706,Z1706⟩,⟨Z2701,(R Z7094 u64 64),Z2701,Z2701⟩,⟨Z3692,(R Z7832 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4264 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5651 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2028,(R Z6669 u64 64),Z2028,Z2028⟩,⟨(R u121 Z2934 121),(R Z7271 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4538 u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1208 u32 32),(R Z5853 u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2235,Z6846,Z2235,Z2235⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7443 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z6166 u64 64),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7008 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,(R Z7666 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z864,(R (R (R Z5514 u32 32) u96 96) u112 112),Z864,Z864⟩,⟨Z1791,Z6422,Z1791,Z1791⟩,⟨(R u53 Z2736 53),Z7129,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4374 u102 102),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1113,(R (R Z5694 u102 102) u120 120),Z1113,Z1113⟩,⟨(R (R Z2078 u102 102) u112 112),Z6725,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u57 Z2953 57),Z7305,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4653 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5986,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2271 106),Z6892,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3243,(R Z7482 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z631 78),(R Z5305 u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1485,Z6238,Z1485,Z1485⟩,⟨Z2611,Z7037,Z2611,Z2611⟩,⟨Z3550,Z7710,Z3550,Z3550⟩⟩,⟨⟨Z915,(R (R Z5582 u120 120) u126 126),Z915,Z915⟩,⟨(R u4 Z1837 4),Z6493,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,Z7176,Z2753,Z2753⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3881,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z982 4),(R (R (R Z5623 u32 32) u96 96) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,Z6550,Z1937,Z1937⟩,⟨(R u53 Z2821 53),Z7205,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z175,(R (R Z4452 u32 32) u96 96),Z175,Z175⟩,⟨Z1135,(R (R Z5748 u120 120) u126 126),Z1135,Z1135⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6762,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u121 Z3037 121),(R Z7369 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z424 65),Z5104,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1335,Z6061,Z1335,Z1335⟩,⟨Z2412,Z6923,Z2412,Z2412⟩,⟨Z3321,(R Z7556 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5359 u102 102) u120 120),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1573 15),Z6318,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2671,Z7069,Z2671,Z2671⟩,⟨Z3639,(R Z7795 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4166,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R (R (R Z5639 u32 32) u96 96) u120 120),Z1018,Z1018⟩,⟨Z2008,Z6610,Z2008,Z2008⟩,⟨(R u57 Z2917 57),Z7242,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z228,(R (R Z4486 u102 102) u112 112),Z228,Z228⟩,⟨Z1179,(R (R (R Z5821 u109 109) u112 112) u126 126),Z1179,Z1179⟩,⟨Z2215,Z6800,Z2215,Z2215⟩,⟨Z3092,(R Z7422 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z5136 u102 102) u126 126),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1381 91),Z6126,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2459,Z6965,Z2459,Z2459⟩,⟨Z3385,Z7635,Z3385,Z3385⟩⟩,⟨⟨(R u15 Z723 15),(R Z5394 u109 109),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R Z1736 u42 42),Z6377,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2715 u120 120),Z7108,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3726,(R Z7842 u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4278,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1082,(R Z5660 u102 102),Z1082,Z1082⟩,⟨Z2033,Z6678,Z2033,Z2033⟩,⟨(R u121 Z2938 121),Z7280,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z333 u79 79),Z4598,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5866 u126 126),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2239,(R Z6862 u64 64),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7452 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z5247 u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1424 91),Z6176,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2576,Z7014,Z2576,Z2576⟩,⟨Z3493,Z7675,Z3493,Z3493⟩⟩,⟨⟨Z887,(R (R Z5520 u32 32) u96 96),Z887,Z887⟩,⟨Z1815,Z6442,Z1815,Z1815⟩,⟨(R u117 Z2740 117),(R Z7136 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4423 u32 32) u96 96) u102 102),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1117,Z5719,Z1117,Z1117⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z6733,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u121 Z2976 121),(R Z7331 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4666 u112 112) u126 126),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1290,Z5998,Z1290,Z1290⟩,⟨(R Z2316 u46 46),(R Z6900 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3247,(R Z7500 u64 64),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1499,Z6253,Z1499,Z1499⟩,⟨Z2635,Z7042,Z2635,Z2635⟩,⟨Z3583,(R Z7726 u64 64),Z3583,Z3583⟩⟩,⟨⟨Z940,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z940,Z940⟩,⟨(R u68 Z1853 68),Z6509,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),Z7182,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1977,(R Z6565 u64 64),Z1977,Z1977⟩,⟨(R u117 Z2845 117),Z7216,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4458 u32 32) u96 96),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1158,(R Z5791 u109 109),Z1158,Z1158⟩,⟨(R u110 (R u106 Z2179 106) 110),Z6779,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7387 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1339,Z6077,Z1339,Z1339⟩,⟨(R u15 Z2416 15),Z6934,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3351,Z7573,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z710 15),Z5367,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u91 Z1597 91),Z6338,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2678,Z7074,Z2678,Z2678⟩,⟨Z3647,(R Z7811 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4182 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2014,(R Z6628 u64 64),Z2014,Z2014⟩,⟨(R u57 Z2922 57),Z7255,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4494 u102 102),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1186,(R (R Z5835 u109 109) u126 126),Z1186,Z1186⟩,⟨Z2221,Z6823,Z2221,Z2221⟩,⟨Z3097,Z7428,Z3097,Z3097⟩⟩,⟨⟨Z546,(R (R Z5174 u112 112) u120 120),Z546,Z546⟩,⟨(R u91 Z1388 91),Z6138,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6979,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3417,(R Z7642 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5404 u120 120),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1761 u102 102),(R Z6398 u64 64),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2721 53),Z7115,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4294,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1092,(R (R Z5678 u102 102) u126 126),Z1092,Z1092⟩,⟨Z2044,(R Z6708 u64 64),Z2044,Z2044⟩,⟨(R u121 Z2942 121),(R Z7286 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4616 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1235,Z5954,Z1235,Z1235⟩,⟨Z2247,(R Z6877 u64 64),Z2247,Z2247⟩,⟨(R (R Z3181 u46 46) u64 64),Z7462,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z5263,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,Z6190,Z1447,Z1447⟩,⟨Z2598,Z7025,Z2598,Z2598⟩,⟨Z3500,(R Z7686 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z897,(R Z5535 u112 112),Z897,Z897⟩,⟨(R u4 Z1822 4),Z6454,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),(R Z7151 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4435 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1121,(R (R Z5728 u109 109) u120 120),Z1121,Z1121⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6741,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2999,Z7337,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z378 68),Z4682,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1299,Z6018,Z1299,Z1299⟩,⟨Z2321,Z6905,Z2321,Z2321⟩,⟨Z3259,(R Z7511 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1509,Z6266,Z1509,Z1509⟩,⟨Z2658,Z7047,Z2658,Z2658⟩,⟨Z3589,Z7739,Z3589,Z3589⟩⟩,⟨⟨(R u91 Z948 91),(R (R (R Z5595 u32 32) u96 96) u102 102),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1860 68),Z6522,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),Z7189,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4135,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1990,Z6570,Z1990,Z1990⟩,⟨Z2875,Z7228,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4463 u32 32) u96 96) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1163,(R Z5796 u112 112),Z1163,Z1163⟩,⟨(R u106 Z2186 106),Z6785,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3074 u64 64),Z7400,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z5124 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1372 91),(R Z6098 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u15 Z2420 15),Z6941,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3357,(R Z7587 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z714 15),(R Z5371 u126 126),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1689 65),Z6350,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2684,(R Z7081 u64 64),Z2684,Z2684⟩,⟨Z3675,(R Z7822 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4238 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1059 117),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2024,(R Z6652 u64 64),Z2024,Z2024⟩,⟨(R u57 Z2929 57),Z7265,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z304,(R Z4504 u102 102),Z304,Z304⟩,⟨Z1198,(R (R Z5841 u112 112) u126 126),Z1198,Z1198⟩,⟨Z2228,Z6833,Z2228,Z2228⟩,⟨Z3101,Z7434,Z3101,Z3101⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5238 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1392 91),Z6150,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6999,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3424,(R Z7659 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5509 u32 32) u96 96) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1787,Z6409,Z1787,Z1787⟩,⟨(R u53 Z2728 53),Z7120,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4308 u126 126),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1104,(R (R Z5687 u102 102) u112 112),Z1104,Z1104⟩,⟨Z2052,Z6716,Z2052,Z2052⟩,⟨Z2946,Z7295,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4634 u109 109) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z5970,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2264 u42 42),Z6885,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3232 u64 64),Z7469,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R Z5289 u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1471,Z6210,Z1471,Z1471⟩,⟨Z2605,(R Z7030 u64 64),Z2605,Z2605⟩,⟨Z3531,(R Z7696 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z908,(R Z5563 u109 109),Z908,Z908⟩,⟨(R u4 Z1831 4),Z6482,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2749 117),(R Z7171 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1126,(R (R Z5736 u112 112) u126 126),Z1126,Z1126⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6749,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u57 Z3010 57),Z7347,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4714 u120 120) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1310,Z6030,Z1310,Z1310⟩,⟨Z2404,Z6909,Z2404,Z2404⟩,⟨(R (R (R Z3311 u112 112) u120 120) u126 126),Z7525,(R (R (R Z3311 u112 112) u120 120) u126 126),(R (R (R Z3311 u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z5349 u32 32) u96 96),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u78 Z1532 78),Z6286,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2662,Z7053,Z2662,Z2662⟩,⟨Z3596,(R Z7753 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u91 Z958 91),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u53 Z1874 53),(R Z6532 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2806,Z7194,Z2806,Z2806⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z1919 u102 102) u109 109),Z6545,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2817 53),Z7200,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4446 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1131,(R Z5743 u120 120),Z1131,Z1131⟩,⟨(R u106 Z2171 106),Z6756,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z3028 121),(R Z7361 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u65 Z415 65),Z5077,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1325,Z6050,Z1325,Z1325⟩,⟨Z2409,(R Z6916 u64 64),Z2409,Z2409⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),Z7540,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u126 126)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z5356 u102 102) u112 112),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u15 Z1567 15),Z6306,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2668,Z7066,Z2668,Z2668⟩,⟨Z3633,(R Z7768 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4159 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1013 68),(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2001,(R Z6600 u64 64),Z2001,Z2001⟩,⟨(R Z2885 u64 64),Z7236,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4468 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,(R Z5803 u120 120),Z1176,Z1176⟩,⟨Z2198,Z6791,Z2198,Z2198⟩,⟨Z3087,(R Z7410 u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z5131 u102 102) u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1377 91),Z6114,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),Z6957,(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,⟨Z3378,(R Z7631 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z5390 u109 109) u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1712,Z6366,Z1712,Z1712⟩,⟨Z2707,Z7101,Z2707,Z2707⟩,⟨Z3716,Z7834,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4266 u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2029,(R Z6670 u64 64),Z2029,Z2029⟩,⟨(R u121 Z2935 121),Z7275,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4590 u109 109),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1209,Z5854,Z1209,Z1209⟩,⟨Z2236,(R Z6847 u64 64),Z2236,Z2236⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7447,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z5244 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1418 u27 27),(R Z6168 u64 64),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7009,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3488,Z7671,Z3488,Z3488⟩⟩,⟨⟨Z879,(R (R Z5516 u32 32) u96 96),Z879,Z879⟩,⟨Z1808,Z6425,Z1808,Z1808⟩,⟨(R u117 Z2737 117),Z7131,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4393 u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1114,(R (R Z5705 u102 102) u126 126),Z1114,Z1114⟩,⟨(R (R Z2079 u102 102) u120 120),Z6728,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z2955 57),(R Z7306 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4654 u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z5989,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2282 106),Z6893,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3244,Z7486,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5308 u120 120) u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1495,Z6242,Z1495,Z1495⟩,⟨Z2613,Z7038,Z2613,Z2613⟩,⟨Z3566,(R Z7717 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z916,(R (R (R Z5587 u32 32) u96 96) u102 102),Z916,Z916⟩,⟨(R u4 Z1838 4),Z6494,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),Z7177,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3882,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z984 4),(R (R Z5624 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1945 u46 46),Z6557,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2822 53),Z7207,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,(R Z5750 u126 126),Z1137,Z1137⟩,⟨(R u106 Z2176 106),(R Z6763 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7376 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1336,Z6066,Z1336,Z1336⟩,⟨Z2413,Z6926,Z2413,Z2413⟩,⟨Z3331,(R Z7560 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z707 15),(R Z5360 u102 102),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u91 Z1590 91),Z6322,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2673,Z7070,Z2673,Z2673⟩,⟨Z3641,(R Z7796 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4174 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1027 53),(R (R Z5640 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2010,Z6618,Z2010,Z2010⟩,⟨(R u57 Z2918 57),Z7246,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4487 u102 102) u112 112),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1180,(R (R Z5822 u109 109) u112 112),Z1180,Z1180⟩,⟨Z2216,(R Z6805 u64 64),Z2216,Z2216⟩,⟨Z3093,Z7423,Z3093,Z3093⟩⟩,⟨⟨(R u91 Z529 91),(R Z5141 u112 112),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1384 91),Z6129,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2461,(R Z6970 u64 64),Z2461,Z2461⟩,⟨Z3412,Z7637,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z725 15),(R Z5397 u112 112),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R Z1738 u42 42),Z6378,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2716,Z7109,Z2716,Z2716⟩,⟨Z3727,(R Z7847 u64 64),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4287 u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,(R Z5674 u102 102),Z1087,Z1087⟩,⟨Z2038,Z6682,Z2038,Z2038⟩,⟨(R u121 Z2939 121),Z7281,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z334,Z4602,Z334,Z334⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5872 u126 126),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2240,(R Z6868 u64 64),Z2240,Z2240⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7455,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5251 u102 102) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1435,Z6178,Z1435,Z1435⟩,⟨Z2581,(R Z7015 u64 64),Z2581,Z2581⟩,⟨Z3495,Z7676,Z3495,Z3495⟩⟩,⟨⟨Z888,(R Z5521 u102 102),Z888,Z888⟩,⟨Z1816,(R Z6448 u64 64),Z1816,Z1816⟩,⟨(R u117 Z2741 117),Z7143,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4426 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1118,Z5720,Z1118,Z1118⟩,⟨Z2083,Z6734,Z2083,Z2083⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7332,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4672 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1293,Z6002,Z1293,Z1293⟩,⟨(R Z2318 u46 46),Z6901,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3256,Z7501,Z3256,Z3256⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z5341 u32 32) u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1500,Z6254,Z1500,Z1500⟩,⟨Z2645,Z7043,Z2645,Z2645⟩,⟨Z3585,Z7730,Z3585,Z3585⟩⟩,⟨⟨(R Z941 u27 27),(R (R (R Z5592 u32 32) u96 96) u102 102),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u68 Z1854 68),Z6510,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),Z7183,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3947 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z990 4),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1982,(R Z6566 u64 64),Z1982,Z1982⟩,⟨(R u117 Z2846 117),Z7219,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4459 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1160,(R Z5793 u109 109),Z1160,Z1160⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6781,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3052,(R Z7391 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z436,(R (R Z5121 u32 32) u96 96),Z436,Z436⟩,⟨Z1340,Z6078,Z1340,Z1340⟩,⟨(R u15 Z2417 15),Z6937,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3352,Z7576,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z711 15),Z5368,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6342,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2679,Z7076,Z2679,Z2679⟩,⟨Z3649,(R Z7816 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4202 u32 32) u96 96),Z35,Z35⟩,⟨(R u117 Z1053 117),(R (R Z5644 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2018,Z6630,Z2018,Z2018⟩,⟨(R u57 Z2926 57),(R Z7256 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4498 u102 102) u120 120),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1189,(R (R Z5837 u109 109) u126 126),Z1189,Z1189⟩,⟨Z2222,Z6824,Z2222,Z2222⟩,⟨Z3098,Z7429,Z3098,Z3098⟩⟩,⟨⟨(R u4 Z548 4),(R Z5204 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1389 91),Z6142,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6981 u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3418,Z7646,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5405,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1765,(R Z6400 u64 64),Z1765,Z1765⟩,⟨(R u53 Z2724 53),Z7116,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4298 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R (R (R Z5683 u102 102) u109 109) u120 120),Z1093,Z1093⟩,⟨Z2046,(R Z6710 u64 64),Z2046,Z2046⟩,⟨(R u121 Z2943 121),Z7290,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4620,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1242 57),Z5958,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R Z6882 u64 64),Z2248,Z2248⟩,⟨(R (R Z3182 u46 46) u64 64),Z7465,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z5283 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1450,Z6193,Z1450,Z1450⟩,⟨Z2599,(R Z7026 u64 64),Z2599,Z2599⟩,⟨Z3501,(R Z7687 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z899,(R Z5538 u120 120),Z899,Z899⟩,⟨(R u4 Z1825 4),Z6462,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),Z7161,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4436 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1123,(R (R Z5730 u109 109) u126 126),Z1123,Z1123⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6742,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3000 57),Z7338,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4683,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1300,Z6022,Z1300,Z1300⟩,⟨Z2401,Z6906,Z2401,Z2401⟩,⟨Z3260,Z7512,Z3260,Z3260⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z5346 u32 32) u96 96),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1518,Z6270,Z1518,Z1518⟩,⟨Z2659,Z7050,Z2659,Z2659⟩,⟨Z3591,(R Z7740 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u91 Z952 91),(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1862 68),Z6526,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),Z7190,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4137 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1995,Z6577,Z1995,Z1995⟩,⟨Z2878,Z7229,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4464 u32 32) u96 96) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1165,(R (R Z5798 u112 112) u120 120),Z1165,Z1165⟩,⟨Z2189,Z6786,Z2189,Z2189⟩,⟨(R Z3075 u64 64),Z7401,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R (R Z5125 u32 32) u96 96) u126 126),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1373 91),(R Z6100 u64 64),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u15 Z2421 15),Z6943,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3359,(R Z7596 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z715 15),(R Z5382 u109 109),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u65 Z1692 65),Z6354,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2689,Z7087,Z2689,Z2689⟩,⟨Z3682,Z7824,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4261 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1062 117),(R (R (R (R Z5648 u32 32) u96 96) u120 120) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2025,Z6654,Z2025,Z2025⟩,⟨(R u121 Z2930 121),Z7266,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z311,(R (R Z4506 u102 102) u126 126),Z311,Z311⟩,⟨(R Z1203 u32 32),(R (R Z5843 u112 112) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2230,Z6837,Z2230,Z2230⟩,⟨Z3102,Z7436,Z3102,Z3102⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1393 91),Z6158,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7000 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3427,Z7660,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5510 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,Z6410,Z1788,Z1788⟩,⟨(R u53 Z2729 53),Z7122,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z4370 u32 32) u96 96),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1105,(R (R Z5688 u102 102) u112 112),Z1105,Z1105⟩,⟨Z2055,Z6719,Z2055,Z2055⟩,⟨(R u57 Z2947 57),Z7298,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4648 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z5974,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2266 u42 42),Z6886,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3233 u64 64),Z7472,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z595,(R (R Z5290 u109 109) u126 126),Z595,Z595⟩,⟨Z1472,Z6214,Z1472,Z1472⟩,⟨Z2607,Z7034,Z2607,Z2607⟩,⟨Z3546,Z7703,Z3546,Z3546⟩⟩,⟨⟨Z911,(R (R Z5564 u109 109) u126 126),Z911,Z911⟩,⟨(R u4 Z1833 4),Z6486,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2750 117),(R Z7172 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1127,(R Z5737 u112 112),Z1127,Z1127⟩,⟨(R u106 Z2164 106),Z6750,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3011 57),Z7351,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4732 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1315,Z6034,Z1315,Z1315⟩,⟨(R u15 Z2405 15),Z6910,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u126 126),Z7528,(R (R (R Z3312 u96 96) u120 120) u126 126),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5350 u32 32) u96 96) u126 126),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1534 78),(R Z6290 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2663,Z7056,Z2663,Z2663⟩,⟨Z3599,Z7757,Z3599,Z3599⟩⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1879 53),Z6533,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),Z7195,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27309 ok27309)
