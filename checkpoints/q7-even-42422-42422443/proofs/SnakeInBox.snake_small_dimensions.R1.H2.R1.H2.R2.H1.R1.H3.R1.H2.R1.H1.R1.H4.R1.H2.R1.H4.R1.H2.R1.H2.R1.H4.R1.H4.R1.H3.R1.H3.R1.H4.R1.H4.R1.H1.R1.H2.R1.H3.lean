import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s37170 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 114852565098911132447113276) (lf 8560081961807954444302) (lf 90117)) (node (lf 52231030431771) (lf 981883683739484212) (lf 52231030431771) (lf 52231030431771)) (node (lf 833265998702641304) (lf 9371765743541136310324) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384921) (lf 1144046255204139120) (lf 14564384921) (lf 14564384921))) (node (node (lf 1646725) (lf 3293463) (lf 693636812295585814) (lf 1646725)) (node (lf 88859811120682653817520134) (lf 1026937272199315540) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228259873) (lf 8855401025763917086774) (lf 4228259873) (lf 4228259873)) (node (lf 65428391796839) (lf 855766399216762902) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 1204243) (lf 3342663) (lf 972862188082102298) (lf 1204243)) (node (lf 103915460010125) (lf 139646433427461) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490512069) (lf 9372080998813587701818) (lf 13490512069) (lf 13490512069)) (node (lf 1941613) (lf 124806381682736) (lf 1941613) (lf 1941613))) (node (node (lf 10805780629) (lf 3473779) (lf 7010609521500759752752) (lf 10805780629)) (node (lf 93091568025198314593337364) (lf 9298194927933650157598) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586627) (lf 8855419056655101018196) (lf 6107586627) (lf 6107586627)) (node (lf 2023603) (lf 5903633720499123699724) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1138823) (lf 1148555360443678910) (lf 6493929535256949604372) (lf 1138823)) (node (lf 105014032031887) (lf 1144014369836744758) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548349) (lf 8412670159695316156468) (lf 1548349) (lf 1548349)) (node (lf 51133398294605) (lf 1022424876948422668) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 13624254603) (lf 3178789) (lf 7305703369191469744150) (lf 13624254603)) (node (lf 3825541159) (lf 1080981567239487574) (lf 3825541159) (lf 3825541159)) (node (lf 13356277955) (lf 9298239977124063477814) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243941) (lf 1022435873004388378) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 46732801122323) (lf 3473751) (lf 792721501521838112) (lf 46732801122323)) (node (lf 16040468623) (lf 810734802398773278) (lf 16040468623) (lf 16040468623)) (node (lf 13758980291) (lf 9298122895628379537484) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 1130531062167699512) (lf 15906676909) (lf 15906676909))) (node (node (lf 10404369013426501148682) (lf 3539325) (lf 882806688343162936) (lf 10404369013426501148682)) (node (lf 6936804533563976614036) (lf 819749698234925100) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 1135023662652391508) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564565) (lf 8560081960708442816524) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1220741) (lf 3326211) (lf 6494001592850987663380) (lf 1220741)) (node (lf 87650737709102135901454371) (lf 1144016568994218042) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12685058221) (lf 9371972909123995729972) (lf 12685058221) (lf 12685058221)) (node (lf 12913148743045081579550) (lf 1022424877082640398) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 13758734477) (lf 3424565) (lf 855766398881218582) (lf 13758734477)) (node (lf 15637815465) (lf 1135026961791287386) (lf 15637815465) (lf 15637815465)) (node (lf 117111747322053) (lf 7896161328929044070458) (lf 117111747322053) (lf 117111747322053)) (node (lf 132506789388457) (lf 137999447474208) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 84023517438318590189256710) (lf 3342685) (lf 855771896439357472) (lf 84023517438318590189256710)) (node (lf 62125695672337) (lf 7896125284738862252062) (lf 62125695672337) (lf 62125695672337)) (node (lf 13758980237) (lf 9372026965513663807564) (lf 13758980237) (lf 13758980237)) (node (lf 17114718439) (lf 1022425979815510078) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805797013) (lf 954849991347306526) (lf 891816086621175868) (lf 10805797013)) (node (lf 93696104730988573316399126) (lf 7896161321232462676012) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9002984002601856041108) (lf 9372026971011221946454) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 5682272792713718054926) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 335877) (lf 3162383) (lf 846758099980615700) (lf 335877)) (node (lf 125905424130211) (lf 963883578881130574) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325111) (lf 7822338321638029361206) (lf 12819325111) (lf 12819325111)) (node (lf 57731139018789) (lf 1022424877485293588) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1140973581) (lf 3522875) (lf 720660608948895770) (lf 1140973581)) (node (lf 1417261) (lf 126452897874022) (lf 1417261) (lf 1417261)) (node (lf 127007486173379) (lf 9298140900131284402234) (lf 127007486173379) (lf 127007486173379)) (node (lf 811051) (lf 1022420480646676518) (lf 811051) (lf 811051))) (node (node (lf 7896026205551422750854) (lf 3211625) (lf 7231970443788607258660) (lf 7896026205551422750854)) (node (lf 12550840499) (lf 8043744273325080887326) (lf 12550840499) (lf 12550840499)) (node (lf 1695949) (lf 9371927887421373104206) (lf 1695949) (lf 1695949)) (node (lf 958515) (lf 1044959922616074328) (lf 958515) (lf 958515))) (node (node (lf 1302559) (lf 810742499986800684) (lf 108857960136774) (lf 1302559)) (node (lf 9076626847213796245654) (lf 9298185928430976794668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 118211661586583) (lf 1035953266674679908) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121032793) (lf 693632414114856974) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 90119) (lf 139105000063164) (lf 8560117990604973473806) (lf 90119)) (node (lf 52231030431759) (lf 1135006071204577332) (lf 52231030431759) (lf 52231030431759)) (node (lf 34638710399003) (lf 837768494790950964) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 1022395190134030348) (lf 1794139) (lf 1794139))) (node (node (lf 1384601) (lf 3277083) (lf 6789122477532624715798) (lf 1384601)) (node (lf 100616656707747) (lf 116557159006292) (lf 100616656707747) (lf 100616656707747)) (node (lf 4094107681) (lf 981884782378696758) (lf 4094107681) (lf 4094107681)) (node (lf 108203214782563847118798918) (lf 1022435872735952918) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812127763) (lf 3457357) (lf 6125057710773940551712) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 1144052852273938437) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1646789) (lf 7896161338824648720460) (lf 1646789) (lf 1646789)) (node (lf 8389501029) (lf 1022420481854636088) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563942553) (lf 3375481) (lf 1044931877553291312) (lf 14563942553)) (node (lf 101716973740197) (lf 1134993975838441502) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916739) (lf 8486529211176512684116) (lf 14295916739) (lf 14295916739)) (node (lf 1859795) (lf 8559964867118130970636) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1204363) (lf 8523817073) (lf 7010456383720266088468) (lf 1204363)) (node (lf 855771900802187414) (lf 954865384510095418) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 33539064504365) (lf 9371900851529957670964) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567303803656110156) (lf 124803965763596) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 11476885643) (lf 3309861) (lf 6936804516513626652694) (lf 11476885643)) (node (lf 7046766629) (lf 117656804851798) (lf 7046766629) (lf 7046766629)) (node (lf 14161600707) (lf 9372080996614564446262) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243913) (lf 1022407286104293408) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10182981059645083369476) (lf 3211609) (lf 7010591498306157215776) (lf 10182981059645083369476)) (node (lf 16040386703) (lf 7527091324072197799966) (lf 16040386703) (lf 16040386703)) (node (lf 14698537163) (lf 981896877006602316) (lf 14698537163) (lf 14698537163)) (node (lf 9298240007367613317292) (lf 1022424880169648188) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14698143899) (lf 3441023) (lf 972878680756518968) (lf 14698143899)) (node (lf 9002857884217955877012) (lf 7896044227642150830124) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 981902374564741206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549845) (lf 846753702068322316) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 122887) (lf 3178761) (lf 7305703368091958116372) (lf 122887)) (node (lf 11476983971) (lf 981896877879017548) (lf 11476983971) (lf 11476983971)) (node (lf 1135011022429913260) (lf 9371981916323250487348) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859683) (lf 124804099981326) (lf 1859683) (lf 1859683))) (node (node (lf 81605370651179753903570950) (lf 3359031) (lf 8560172038198548529174) (lf 81605370651179753903570950)) (node (lf 3959791659) (lf 1035953265466703877) (lf 3959791659) (lf 3959791659)) (node (lf 8412634141899923931268) (lf 9298113878533520130106) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1049465172316979368) (lf 846766896543399972) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118207768879251) (lf 3514795) (lf 7969885240535582031904) (lf 118207768879251)) (node (lf 11879686289) (lf 9371864810638310735902) (lf 11879686289) (lf 11879686289)) (node (lf 15906480269) (lf 7896161339924160348238) (lf 15906480269) (lf 15906480269)) (node (lf 2089199) (lf 1044959920871243838) (lf 2089199) (lf 2089199))) (node (node (lf 12684845205) (lf 981871589245796382) (lf 103360401997884) (lf 12684845205)) (node (lf 105015777091735) (lf 9298113870836938735660) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775721031) (lf 8486529214475047567450) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 6789077437138304417806) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 598033) (lf 3293455) (lf 882786897133862932) (lf 598033)) (node (lf 99517413531813) (lf 1026933973664432206) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292319) (lf 9298077847537477845046) (lf 12819292319) (lf 12819292319)) (node (lf 107598678076771388835266596) (lf 124804502634516) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288473613) (lf 3490115) (lf 792718203121172506) (lf 3288473613)) (node (lf 33538124849165) (lf 1144040758115811430) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 1026922977675739194) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 1022435873809694758) (lf 1941731) (lf 1941731))) (node (node (lf 3825410071) (lf 3342697) (lf 90166262464548) (lf 3825410071)) (node (lf 12282388643) (lf 9371909846634584522782) (lf 12282388643) (lf 12282388643)) (node (lf 1695889) (lf 1080977168320561230) (lf 1695889) (lf 1695889)) (node (lf 974899) (lf 5460875833932270125068) (lf 974899) (lf 974899))) (node (node (lf 52229017165851) (lf 981879285692973100) (lf 1044953867785846872) (lf 52229017165851)) (node (lf 3825655861) (lf 9371981911925203976236) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270019068054) (lf 9298240002412830916708) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 113643491687329514818043960) (lf 6789122473134578204686) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 548875) (lf 8523735135) (lf 855762000834707470) (lf 548875)) (node (lf 88521357615255) (lf 927841587722567734) (lf 88521357615255) (lf 88521357615255)) (node (lf 94905178124558541550600218) (lf 7896125296833490157620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 1022405085738827788) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 1138699) (lf 3178785) (lf 7305631311597431685142) (lf 1138699)) (node (lf 12282290339) (lf 1144030862511161428) (lf 12282290339) (lf 12282290339)) (node (lf 499745) (lf 8855464076158700388406) (lf 499745) (lf 499745)) (node (lf 131407277777063) (lf 1022405086678351898) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14161191059) (lf 3490127) (lf 8560027928508030550048) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 6862963501421172195358) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1908937) (lf 8855392030659290234956) (lf 1908937) (lf 1908937)) (node (lf 8389500973) (lf 1022424879901212728) (lf 8389500973) (lf 8389500973))) (node (node (lf 32437673615379) (lf 3187075) (lf 846777891324133432) (lf 32437673615379)) (node (lf 103916265447589) (lf 7527082324569524437036) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 9371972926716181774420) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 720652912501719052) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 1024121) (lf 6051252713483388846100) (lf 1597587)) (node (lf 1318945) (lf 981886982274367546) (lf 1318945) (lf 1318945)) (node (lf 8389107765) (lf 9371909858729212428340) (lf 8389107765) (lf 8389107765)) (node (lf 52232909938719) (lf 1022401787338113038) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 9887652990688889487364) (lf 3260711) (lf 828744800982728726) (lf 9887652990688889487364)) (node (lf 11342766245) (lf 1144031962157006934) (lf 11342766245) (lf 11342766245)) (node (lf 55531042054213) (lf 8486421110491804434490) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642313) (lf 846764697520144416) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12147957909) (lf 3342681) (lf 828750298675085344) (lf 12147957909)) (node (lf 1071953479747289230) (lf 9297978755151535980574) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8043708269824413548682) (lf 1026932873280389196) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 1022435875286089788) (lf 7584211023) (lf 7584211023))) (node (node (lf 14698111115) (lf 126452897726469) (lf 1044936275599802424) (lf 14698111115)) (node (lf 34638441930775) (lf 9297996777246626889772) (lf 34638441930775) (lf 34638441930775)) (node (lf 117112149942421) (lf 8855464093750886432854) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443416757) (lf 5534689832924518449166) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1171591) (lf 3293449) (lf 8560081965106489327636) (lf 1171591)) (node (lf 55528894341157) (lf 112159112495180) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341883) (lf 1135006070466347060) (lf 8523341883) (lf 8523341883)) (node (lf 811043) (lf 1022407285298987028) (lf 811043) (lf 811043))) (node (node (lf 9731956875) (lf 3522871) (lf 972859989193064470) (lf 9731956875)) (node (lf 11611234467) (lf 125353252028516) (lf 11611234467) (lf 11611234467)) (node (lf 1630279) (lf 8486466146488078221370) (lf 1630279) (lf 1630279)) (node (lf 893027) (lf 1022425978070679588) (lf 893027) (lf 893027))) (node (node (lf 100615985488019) (lf 3457381) (lf 87967239208992) (lf 100615985488019)) (node (lf 132503030833321) (lf 927828392710619166) (lf 132503030833321) (lf 132503030833321)) (node (lf 12322920488879339946054) (lf 8043744299713359953998) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13577312605488510992432) (lf 124807723860036) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12684894349) (lf 1080950781048127518) (lf 8560172060188781084734) (lf 12684894349)) (node (lf 105015642841239) (lf 9298122878036193493036) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 9298194960918998990938) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 675618015605342222) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 79791760605869320014184452) (lf 3227925) (lf 1044916484390502420) (lf 79791760605869320014184452)) (node (lf 6641602578041397330052) (lf 113258758340686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1144019321196298398) (lf 927841586850152502) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 128108474179749) (lf 1022405086409916438) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456911) (lf 3260741) (lf 8560117997202043240474) (lf 11879456911)) (node (lf 97318390292645) (lf 1135039056419192944) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 1035930176930496570) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 1022418282294476848) (lf 1958115) (lf 1958115))) (node (node (lf 5972893717) (lf 3457387) (lf 7231970444888118886438) (lf 5972893717)) (node (lf 1482805) (lf 9298140884738121613342) (lf 1482805) (lf 1482805)) (node (lf 1679505) (lf 1144027563506466894) (lf 1679505) (lf 1679505)) (node (lf 111830139851395718072385586) (lf 6493893502061884063756) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 34636831121423) (lf 1144008872278605868) (lf 34636831121423) (lf 34636831121423)) (node (lf 3825639449) (lf 1144008871808794668) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 9372081021903331885156) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 7969714093854136991758) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204511772910) (lf 78071634558990) (lf 77978150488493595035746308)) (node (lf 105014166282391) (lf 1035927976698888197) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150620029098) (lf 927840487338524724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 137453652033690) (lf 1022418279878557708) (lf 137453652033690) (lf 137453652033690))) (node (node (lf 2885902347) (lf 3293473) (lf 8560009908611962896406) (lf 2885902347)) (node (lf 8486322021408760414342) (lf 1026938371710943318) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 401441) (lf 8855473083357955145782) (lf 401441) (lf 401441)) (node (lf 9076870068535266394278) (lf 846761398985261082) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013756563) (lf 3490133) (lf 6936768493214165762080) (lf 12013756563)) (node (lf 11879637135) (lf 9371720695450234617886) (lf 11879637135) (lf 11879637135)) (node (lf 6107537483) (lf 8412679180088710447180) (lf 6107537483) (lf 6107537483)) (node (lf 16175177933) (lf 101163324899384) (lf 16175177933) (lf 16175177933))) (node (node (lf 50031738707987) (lf 3416479) (lf 855785090578890808) (lf 50031738707987)) (node (lf 134702591025317) (lf 9297969755648862617644) (lf 134702591025317) (lf 134702591025317)) (node (lf 51133264076883) (lf 9371981933915436531796) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121131061) (lf 8560036924712169029644) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 172037) (lf 3195139) (lf 8560009907512451268628) (lf 172037)) (node (lf 1319071) (lf 102263507845178) (lf 1319071) (lf 1319071)) (node (lf 139100906021045) (lf 8486529193584326639668) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364418639) (lf 1022413881966198798) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 9887797121270329483268) (lf 3440941) (lf 7969840199041750106134) (lf 9887797121270329483268)) (node (lf 11879653541) (lf 1080983766262743130) (lf 11879653541) (lf 11879653541)) (node (lf 97926681115943860034904068) (lf 7896134307331279798330) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108807751488355205353373736) (lf 1022425977802244128) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1237015) (lf 3473755) (lf 846764697184600096) (lf 1237015)) (node (lf 1450033) (lf 837756400163045406) (lf 1450033) (lf 1450033)) (node (lf 12249124496039062568972) (lf 1035940072535146572) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194343) (lf 124807186989116) (lf 16175194343) (lf 16175194343))) (node (node (lf 102815008776331) (lf 837756401035460638) (lf 7969876248729490063420) (lf 102815008776331)) (node (lf 65425170161703) (lf 9371864818334892130348) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470204565) (lf 1035945570093285462) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121147495) (lf 6493920524759159963662) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 139271) (lf 3244301) (lf 828743701471100948) (lf 139271)) (node (lf 88255274414894044026257412) (lf 1144026464464650316) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638576148511) (lf 8855274924974350483510) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859747) (lf 1022418280415428628) (lf 1859747) (lf 1859747))) (node (node (lf 13892706443) (lf 3391803) (lf 6493974574551758274586) (lf 13892706443)) (node (lf 1532075) (lf 1144039658738401380) (lf 1532075) (lf 1532075)) (node (lf 98531217821732469624815622) (lf 8412697184591615311930) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 1044959919126413348) (lf 909411) (lf 909411))) (node (node (lf 6715326495144419672198) (lf 3424615) (lf 792723700679311396) (lf 6715326495144419672198)) (node (lf 3959857203) (lf 8043735266125826129950) (lf 3959857203) (lf 3959857203)) (node (lf 16040714439) (lf 9298122896727891165262) (lf 16040714439) (lf 16040714439)) (node (lf 16175145137) (lf 124807858077766) (lf 16175145137) (lf 16175145137))) (node (node (lf 103364831690900) (lf 1134993976576671774) (lf 107758448508996) (lf 103364831690900)) (node (lf 135801968320663) (lf 9298140892434703007788) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 9372026973210245202010) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147497) (lf 6051225688587089690638) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1646727) (lf 3162391) (lf 7010456384819777716246) (lf 1646727)) (node (lf 8412526040113757855876) (lf 1144027564110495822) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 516157) (lf 954863184614424630) (lf 516157) (lf 516157)) (node (lf 8707908163813707907236) (lf 828744801452490774) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1187981) (lf 3211591) (lf 855768597770256410) (lf 1187981)) (node (lf 97318390243469) (lf 1144046255204073479) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973286981) (lf 9298239979323086733370) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 1022424879364341808) (lf 1859755) (lf 1859755))) (node (node (lf 10268893333) (lf 3482023) (lf 7305739412282139934768) (lf 10268893333)) (node (lf 31339638464533) (lf 1026907584512950302) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 963886876543598676) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 6493920523659648335884) (lf 2007251) (lf 2007251))) (node (node (lf 34636696870935) (lf 927840488210939956) (lf 34636696870935) (lf 34636696870935)) (node (lf 101717107974297) (lf 7896026217641687826484) (lf 101717107974297) (lf 101717107974297)) (node (lf 12691900403601495359512) (lf 1135033558257041510) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056379) (lf 738668410522861582) (lf 2056379) (lf 2056379)))))) (node (node (node (node (node (lf 155653) (lf 139105000128748) (lf 6936804512115580141582) (lf 155653)) (node (lf 34636696838159) (lf 1026919680013271092) (lf 34636696838159) (lf 34636696838159)) (node (lf 101717040758936) (lf 7896044232040197341236) (lf 101717040758936) (lf 101717040758936)) (node (lf 14564368585) (lf 9372081028500401651824) (lf 14564368585) (lf 14564368585))) (node (node (lf 1253521) (lf 3326231) (lf 8559982887014198624278) (lf 1253521)) (node (lf 10847144912192706764806) (lf 1026937272333533268) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 516145) (lf 963870383869182006) (lf 516145) (lf 516145)) (node (lf 61029942616103) (lf 1022421579084578838) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1543675923) (lf 3539273) (lf 972862188216320026) (lf 1543675923)) (node (lf 130303739076749) (lf 139646903238776) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646791) (lf 927853681478058060) (lf 1646791) (lf 1646791)) (node (lf 7584194661) (lf 138000521216048) (lf 7584194661) (lf 7584194661))) (node (node (lf 12416393365) (lf 3506547) (lf 846773493277622320) (lf 12416393365)) (node (lf 93091568007182266614972436) (lf 1080950780041494558) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107586579) (lf 981901275053113428) (lf 6107586579) (lf 6107586579)) (node (lf 2056419) (lf 6051207673089068548108) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1204359) (lf 8523849849) (lf 7969669061156398088212) (lf 1204359)) (node (lf 105014031999119) (lf 1144014369970962486) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094124085) (lf 8486457135990288580660) (lf 4094124085) (lf 4094124085)) (node (lf 68725718605909) (lf 1022425976460066828) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 10403045515) (lf 3195173) (lf 7969786155846221561878) (lf 10403045515)) (node (lf 7046766631) (lf 1080981567373705302) (lf 7046766631) (lf 7046766631)) (node (lf 13624713411) (lf 9372026953419035902006) (lf 13624713411) (lf 13624713411)) (node (lf 66527500755045) (lf 124804905271322) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801155093) (lf 3490135) (lf 792721501656055840) (lf 46732801155093)) (node (lf 11476983951) (lf 9297969747952281223198) (lf 11476983951) (lf 11476983951)) (node (lf 14698520779) (lf 9371909871923351961676) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 855787289937690684) (lf 16980484301) (lf 16980484301))) (node (node (lf 10671579283) (lf 3359103) (lf 8560172056890246201400) (lf 10671579283)) (node (lf 9002857885867424759972) (lf 9297978762848117375020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327672045637) (lf 1144030862041350228) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564533) (lf 828739303424589836) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1351813) (lf 3416479) (lf 8560036929110215540756) (lf 1351813)) (node (lf 11208532131) (lf 927853682350473292) (lf 11208532131) (lf 11208532131)) (node (lf 139100905971885) (lf 8855473082258443518004) (lf 139100905971885) (lf 139100905971885)) (node (lf 12913288357382309134366) (lf 1022425976594284558) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 7527046280383705464964) (lf 3473717) (lf 7969876227838769135638) (lf 7527046280383705464964)) (node (lf 15637881001) (lf 1135026961925505114) (lf 15637881001) (lf 15637881001)) (node (lf 125908377215173) (lf 8043735281518988918842) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080992019110461640) (lf 1044959918857977888) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 84023517546404981246148614) (lf 3244383) (lf 7305793446681575456800) (lf 84023517546404981246148614)) (node (lf 7583703081) (lf 8043699237328807100446) (lf 7583703081) (lf 7583703081)) (node (lf 112713566560397) (lf 1135019264605880396) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 1022435875420307518) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805797005) (lf 963857190602063902) (lf 972880879779774524) (lf 10805797005)) (node (lf 105015777091763) (lf 8043735273822407524396) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098995421161226388) (lf 1135024762164019286) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800631) (lf 5903633721598635327502) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 598021) (lf 3211535) (lf 846758100114833428) (lf 598021)) (node (lf 99517413499043) (lf 963883579015348302) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911309471) (lf 7896125297933001785398) (lf 105015911309471) (lf 105015911309471)) (node (lf 107598678076773038304280644) (lf 1022425976996937748) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2214731791) (lf 3350935) (lf 720660609083113498) (lf 2214731791)) (node (lf 33538393350181) (lf 1135033558256893957) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023044291) (lf 9371927876426256826426) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 1022421580158320678) (lf 614443) (lf 614443))) (node (node (lf 1253401) (lf 3228009) (lf 846766896073637924) (lf 1253401)) (node (lf 12148170915) (lf 8412679154799943008286) (lf 12148170915) (lf 12148170915)) (node (lf 16174932173) (lf 8486529207877977800782) (lf 16174932173) (lf 16174932173)) (node (lf 1007735) (lf 15234482268) (lf 1007735) (lf 1007735))) (node (node (lf 18144022454295) (lf 837764097616855084) (lf 1044943972181180486) (lf 18144022454295)) (node (lf 9076653869361651826838) (lf 9371972904725949218860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 9298194966416557129828) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121032761) (lf 693632414249074702) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 155655) (lf 1139548161054703804) (lf 846754801445732366) (lf 155655)) (node (lf 86441664369572614550798358) (lf 1144013270325116980) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 34638576115739) (lf 9297996781644673400884) (lf 34638576115739) (lf 34638576115739)) (node (lf 52233044189211) (lf 1022398488668962828) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 1646745) (lf 3408159) (lf 6936696430122569564182) (lf 1646745)) (node (lf 12282306727) (lf 116557293224020) (lf 12282306727) (lf 12282306727)) (node (lf 499769) (lf 9298140897932261146678) (lf 499769) (lf 499769)) (node (lf 108203214782563847118798886) (lf 124804636835862) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10134659219) (lf 3490125) (lf 6493992592248802672672) (lf 10134659219)) (node (lf 8707655931444491223180) (lf 1144052852743716988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564270277) (lf 8043735291414593568844) (lf 14564270277) (lf 14564270277)) (node (lf 7315693645) (lf 1130506872911527992) (lf 7315693645) (lf 7315693645))) (node (node (lf 14564139161) (lf 3408249) (lf 7010609525898806263864) (lf 14564139161)) (node (lf 101716973740181) (lf 1144001175227400222) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916691) (lf 8855464092651374805076) (lf 14295916691) (lf 14295916691)) (node (lf 1859763) (lf 7231817308207136849932) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1335435) (lf 1040505) (lf 7231817312605183361044) (lf 1335435)) (node (lf 855771900802187406) (lf 954865384644313146) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 68723570860085) (lf 8855401024664405458996) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846287667276) (lf 1044959917515800588) (lf 1567320846287667276) (lf 1567320846287667276))) (node (node (lf 13624369291) (lf 3162407) (lf 7010591492808599076886) (lf 13624369291)) (node (lf 3825606697) (lf 1135024762768031830) (lf 3825606697) (lf 3825606697)) (node (lf 1613893) (lf 7822338323837052616762) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 1022408385615937568) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10182981059645284720644) (lf 3227993) (lf 7231952427191074488352) (lf 10182981059645284720644)) (node (lf 16040583311) (lf 8412535039611866890270) (lf 16040583311) (lf 16040583311)) (node (lf 13893197963) (lf 9298140910026889052236) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 891816086956720188) (lf 1957999) (lf 1957999))) (node (node (lf 12550627475) (lf 3473791) (lf 972878680890736696) (lf 12550627475)) (node (lf 9002857885867424645268) (lf 8412553061706957799468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 9298140915524447191126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549813) (lf 882782498953134092) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 188423) (lf 3211529) (lf 7969786154746709934100) (lf 188423)) (node (lf 8338730055520019054755) (lf 1026932874287022156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 1080962874669400116) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 1044959917650018318) (lf 827491) (lf 827491))) (node (node (lf 9961593089371192508422) (lf 3408183) (lf 891795195766030358) (lf 9961593089371192508422)) (node (lf 3959775267) (lf 1035953267547095140) (lf 3959775267) (lf 3959775267)) (node (lf 8412670170696942895236) (lf 9371900854828492554298) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1080992019110232232) (lf 1022420480512458788) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 100615985504407) (lf 3375461) (lf 8560181050895361425440) (lf 100615985504407)) (node (lf 16174686381) (lf 7822347315643144585246) (lf 16174686381) (lf 16174686381)) (node (lf 1062962225558880396) (lf 954876378753957966) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958095) (lf 1022425980218163268) (lf 1958095) (lf 1958095))) (node (node (lf 12684845197) (lf 1026907585385365534) (lf 1044938474623057980) (lf 12684845197)) (node (lf 135802505339063) (lf 9371900847131911159852) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232775720983) (lf 8855464095949909688410) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114783975) (lf 6936651389728249266190) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 335897) (lf 3326223) (lf 8560181044298291658772) (lf 335897)) (node (lf 125905692598437) (lf 1035941172919189582) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 9371864823832450269238) (lf 17114325175) (lf 17114325175)) (node (lf 130307766132933) (lf 1044959918052671508) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 3288604689) (lf 3178821) (lf 6936804518712649908250) (lf 3288604689)) (node (lf 90673421238059478307651620) (lf 1144040758250029158) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 9298185936127558189114) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 124805710577702) (lf 2056429) (lf 2056429))) (node (node (lf 5972893719) (lf 3359083) (lf 6789194543922755797030) (lf 5972893719)) (node (lf 12282388627) (lf 8412697169198452523038) (lf 12282388627) (lf 12282388627)) (node (lf 16174932113) (lf 9298239990318203011150) (lf 16174932113) (lf 16174932113)) (node (lf 811091) (lf 5534662810227242549260) (lf 811091) (lf 811091))) (node (node (lf 18144022421519) (lf 1035922479140667397) (lf 127550328914012) (lf 18144022421519)) (node (lf 66524279136309) (lf 1080958476622889004) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076770979996205891734) (lf 9372026978707803340900) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 6936696425724523053070) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 286739) (lf 8523735103) (lf 882783598464761870) (lf 286739)) (node (lf 88521357615247) (lf 954863185486839862) (lf 88521357615247) (lf 88521357615247)) (node (lf 94905178115550791936065562) (lf 918833288083767348) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584816600607743361050) (lf 1022407284762116108) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1006739467) (lf 3211553) (lf 7969714098252183502870) (lf 1006739467)) (node (lf 15503515811) (lf 1144030862041055239) (lf 15503515811) (lf 15503515811)) (node (lf 3825606689) (lf 1026920778652483638) (lf 3825606689) (lf 3825606689)) (node (lf 135805324288167) (lf 1022407285701640218) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10403111059) (lf 3375445) (lf 6494001599448057430048) (lf 10403111059)) (node (lf 12819243179) (lf 8855211861385427648542) (lf 12819243179) (lf 12819243179)) (node (lf 15638143177) (lf 954875279242330188) (lf 15638143177) (lf 15638143177)) (node (lf 7315497005) (lf 882806690289319992) (lf 7315497005) (lf 7315497005))) (node (node (lf 32437673615371) (lf 3219847) (lf 8560136028093227171896) (lf 32437673615371)) (node (lf 103916265447573) (lf 7822230229749414133804) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569923) (lf 8855473099850629562452) (lf 14698569923) (lf 14698569923)) (node (lf 8389599349) (lf 8560009903114404757516) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597603) (lf 1024113) (lf 6493974571253223391252) (lf 1597603)) (node (lf 2214846481) (lf 981886982408585274) (lf 2214846481) (lf 2214846481)) (node (lf 8389107757) (lf 8855419039062914973748) (lf 8389107757) (lf 8389107757)) (node (lf 69825364451407) (lf 1022405085873045518) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9887797105876965343236) (lf 3309863) (lf 828744801116946454) (lf 9887797105876965343236)) (node (lf 11879653543) (lf 1026940570734198874) (lf 11879653543) (lf 11879653543)) (node (lf 55531042086981) (lf 918836586618650682) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807456308923179341512744) (lf 1022420480244023328) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14295441557) (lf 3359067) (lf 8560118000500578123808) (lf 14295441557)) (node (lf 1071961176731369614) (lf 9371765731446508404766) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1679437) (lf 9298185946023162839116) (lf 1679437) (lf 1679437)) (node (lf 8523735143) (lf 103360737542204) (lf 8523735143) (lf 8523735143))) (node (node (lf 14698373275) (lf 774706006252159006) (lf 7231979464182001549372) (lf 14698373275)) (node (lf 65425170178103) (lf 9371783753541599313964) (lf 65425170178103) (lf 65425170178103)) (node (lf 134704738771141) (lf 1026938370838528086) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041811574325428) (lf 5682263785514463297550) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 1237127) (lf 3326217) (lf 7010591491709087449108) (lf 1237127)) (node (lf 88253503491431971867082756) (lf 112159246712908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228309023) (lf 1144013269855305780) (lf 4228309023) (lf 4228309023)) (node (lf 1876195) (lf 1022408384810631188) (lf 1876195) (lf 1876195))) (node (node (lf 10671497359) (lf 3178809) (lf 8560262110191096102934) (lf 10671497359)) (node (lf 12550774955) (lf 125353386246244) (lf 12550774955) (lf 12550774955)) (node (lf 56630687948871) (lf 8855401027962940342330) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007725) (lf 1022435873675477028) (lf 1007725) (lf 1007725))) (node (node (lf 118208171532435) (lf 3506533) (lf 1044923081460269088) (lf 118208171532435)) (node (lf 132503030833297) (lf 9298086841542593069086) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364644899552838074382) (lf 8412679181188222074958) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194289) (lf 1044959921273897028) (lf 16175194289) (lf 16175194289))) (node (node (lf 12684796045) (lf 86870345056286) (lf 891820484667686980) (lf 12684796045)) (node (lf 100617327796375) (lf 9371909854331165917228) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 9371981937213971415130) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 675618015739559950) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1187975) (lf 3277077) (lf 5903651740395191353366) (lf 1187975)) (node (lf 8412490009117514285188) (lf 1135020364721520718) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228358201) (lf 9298086854736732602422) (lf 4228358201) (lf 4228358201)) (node (lf 130307497435301) (lf 1022407285433204758) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187983) (lf 3293509) (lf 846761398515499034) (lf 1187983)) (node (lf 95119232770189) (lf 1135039056553410672) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528773) (lf 9298194943326812946490) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 846773493613166640) (lf 1958091) (lf 1958091))) (node (node (lf 3825475609) (lf 3539307) (lf 6936804530807277813808) (lf 3825475609)) (node (lf 29140480991253) (lf 9371927861033094037534) (lf 29140480991253) (lf 29140480991253)) (node (lf 1974473) (lf 9372081009808703979598) (lf 1974473) (lf 1974473)) (node (lf 2023669) (lf 639588119208902668) (lf 2023669) (lf 2023669))) (node (node (lf 52229017165839) (lf 1144008872412823596) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639541) (lf 9372080991117006307372) (lf 8120639541) (lf 8120639541)) (node (lf 48934106603593) (lf 1080990362460094566) (lf 48934106603593) (lf 48934106603593)) (node (lf 2072827) (lf 720654011879129102) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1138821) (lf 1148555360443678910) (lf 1044913185855619086) (lf 1138821)) (node (lf 105014166282383) (lf 100064484589622) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150619963546) (lf 9298086853637220974644) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 137453651968154) (lf 846753702403866636) (lf 137453651968154) (lf 137453651968154))) (node (node (lf 9597722763) (lf 3359011) (lf 738672808569372694) (lf 9597722763)) (node (lf 1384489) (lf 1026938371845161046) (lf 1384489) (lf 1384489)) (node (lf 11806195463340117327904) (lf 1035927977907241014) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 8781695141208057757862) (lf 1022420479841370138) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161240211) (lf 3539285) (lf 7010555469509138186272) (lf 14161240211)) (node (lf 16040468647) (lf 6715425577628246376478) (lf 16040468647) (lf 16040468647)) (node (lf 6107553867) (lf 8486466156383682871372) (lf 6107553867) (lf 6107553867)) (node (lf 16175177901) (lf 101161714303032) (lf 16175177901) (lf 16175177901))) (node (node (lf 50031738707979) (lf 3441021) (lf 8560145035292481929272) (lf 50031738707979)) (node (lf 134702591025301) (lf 9371756731943835041836) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995625029) (lf 1080980466855444564) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566565) (lf 7305703363693911605260) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 303109) (lf 3227907) (lf 6493992585651732906004) (lf 303109)) (node (lf 1319065) (lf 102263642062906) (lf 1319065) (lf 1319065)) (node (lf 12685107373) (lf 8855464075059188760628) (lf 12685107373) (lf 12685107373)) (node (lf 52232641437727) (lf 1022418280012775438) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 11610988683) (lf 3457325) (lf 846759199492243478) (lf 11610988683)) (node (lf 12416524453) (lf 1080983766396960858) (lf 12416524453) (lf 12416524453)) (node (lf 117111747289283) (lf 8486430117691059191866) (lf 117111747289283) (lf 117111747289283)) (node (lf 132506789404901) (lf 1022435873407041568) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 30238650343447) (lf 3490139) (lf 8560136014899087638560) (lf 30238650343447)) (node (lf 3288703017) (lf 9297996769550045495326) (lf 3288703017) (lf 3288703017)) (node (lf 12249124504285601153036) (lf 9371981929517390020684) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17114734831) (lf 1044938474623098940) (lf 17114734831) (lf 17114734831))) (node (node (lf 120407194820747) (lf 918821194328277022) (lf 882808887232200764) (lf 120407194820747)) (node (lf 93696104730989123407855654) (lf 927836089292013612) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098997070630109380) (lf 9298194958719975735382) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147479) (lf 7969660050658608447502) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 204807) (lf 3260685) (lf 8560117993903508357140) (lf 204807)) (node (lf 88255274414894044227608580) (lf 1144026463994478599) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 69823216705591) (lf 837769594302578742) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 846758100450377748) (lf 1876069) (lf 1876069))) (node (node (lf 13892837519) (lf 3440955) (lf 6789122479731647971354) (lf 13892837519)) (node (lf 1400971) (lf 1080990361923141637) (lf 1400971) (lf 1400971)) (node (lf 98531217821735768226848774) (lf 8486484160886587736122) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 1022413883576811558) (lf 909387) (lf 909387))) (node (node (lf 7895918115861830975622) (lf 3457383) (lf 7010591500505180471332) (lf 7895918115861830975622)) (node (lf 3959873587) (lf 954849990474891294) (lf 3959873587) (lf 3959873587)) (node (lf 13893165199) (lf 9371909873022863589454) (lf 13893165199) (lf 13893165199)) (node (lf 1085498367919587504) (lf 1044959921408114758) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 103364831690892) (lf 1144001175697211422) (lf 1044942872669569092) (lf 103364831690892)) (node (lf 7010591510958326464662) (lf 9371927868729675431980) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 1135026961187274842) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528440295513) (lf 6493947546356924235790) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1187973) (lf 3211543) (lf 7231817313704694988822) (lf 1187973)) (node (lf 1368103) (lf 963886877416013908) (lf 1368103) (lf 1368103)) (node (lf 4228325425) (lf 9298113876334496874550) (lf 4228325425) (lf 4228325425)) (node (lf 9003056068993060733092) (lf 1022418280549646358) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11879587985) (lf 3227975) (lf 855768597904474138) (lf 11879587985)) (node (lf 130304007577765) (lf 1144046255808168048) (lf 130304007577765) (lf 130304007577765)) (node (lf 7047028805) (lf 9372026955618059157562) (lf 7047028805) (lf 7047028805)) (node (lf 2056363) (lf 1022425978875985968) (lf 2056363) (lf 2056363))) (node (node (lf 10805780631) (lf 3359091) (lf 828759094633889840) (lf 10805780631)) (node (lf 33538661720085) (lf 9298185920734395400222) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 9298122900026426048596) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 666609716838957068) (lf 2007219) (lf 2007219))) (node (node (lf 52228882915351) (lf 954862085975212084) (lf 52228882915351) (lf 52228882915351)) (node (lf 833265998702641304) (lf 8043600170231632674868) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12691900403601361141784) (lf 1144040757646000230) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2072701) (lf 8560027918612425900046) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 286725) (lf 1139548161054703804) (lf 828740402936217614) (lf 286725)) (node (lf 52228882882575) (lf 1035926877187244037) (lf 52228882882575) (lf 52228882882575)) (node (lf 101716906541208) (lf 8043618184630142189620) (lf 101716906541208) (lf 101716906541208)) (node (lf 14564368537) (lf 1144052852273938552) (lf 14564368537) (lf 14564368537))) (node (node (lf 1384593) (lf 3162395) (lf 6051252714582900473878) (lf 1384593)) (node (lf 10847144912192639614982) (lf 1035944469373550597) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 516129) (lf 9298122883533751631926) (lf 516129) (lf 516129)) (node (lf 65427989127207) (lf 1022424877619511318) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1812111379) (lf 3375437) (lf 84668704325658) (lf 1812111379)) (node (lf 130304812884109) (lf 139646433427463) (lf 130304812884109) (lf 130304812884109)) (node (lf 14564270279) (lf 9298086866831360507980) (lf 14564270279) (lf 14564270279)) (node (lf 7584194637) (lf 1044959919931719728) (lf 7584194637) (lf 7584194637))) (node (node (lf 14563877013) (lf 3539315) (lf 855780692532379696) (lf 14563877013)) (node (lf 93091568025196665124454420) (lf 9298239963929923944478) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430150867) (lf 9298140914424935563348) (lf 14430150867) (lf 14430150867)) (node (lf 2056403) (lf 6493929530858903093260) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1335431) (lf 8523849841) (lf 675621314274443284) (lf 1335431)) (node (lf 7010483411371519295630) (lf 918836587625283642) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094124077) (lf 954862085102796852) (lf 4094124077) (lf 4094124077)) (node (lf 68725718605901) (lf 1022435872064864268) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 11476787339) (lf 3227941) (lf 792716004097916950) (lf 11476787339)) (node (lf 3288670245) (lf 117655797940229) (lf 3288670245) (lf 3288670245)) (node (lf 14161584323) (lf 1135007169977974838) (lf 14161584323) (lf 14161584323)) (node (lf 57731273498697) (lf 124804905287706) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10182836929063844724740) (lf 3539287) (lf 8560081971703559094304) (lf 10182836929063844724740)) (node (lf 12819193999) (lf 9371756724247253647390) (lf 12819193999) (lf 12819193999)) (node (lf 13758980235) (lf 8412697194487219961932) (lf 13758980235) (lf 13758980235)) (node (lf 16980484269) (lf 1022421581634715708) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671579275) (lf 3383707) (lf 7969885253729721565240) (lf 10671579275)) (node (lf 9002857885867424759956) (lf 9371765739143089799212) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51132995510293) (lf 9372081013107238862932) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852433461) (lf 828739303558807564) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1613957) (lf 3514795) (lf 6789194534027151147028) (lf 1613957)) (node (lf 11476967587) (lf 963882479369502796) (lf 11476967587) (lf 11476967587)) (node (lf 16980091061) (lf 1035926878395613236) (lf 16980091061) (lf 16980091061)) (node (lf 1777825) (lf 1022435872199081998) (lf 1777825) (lf 1777825))) (node (node (lf 1171471) (lf 3506485) (lf 882787996511272982) (lf 1171471)) (node (lf 8560118009301034123428) (lf 1144034161046044762) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125908377247941) (lf 8486457139288823463994) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080992019110461608) (lf 1022408385884373028) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 84023517546408279848181766) (lf 3318163) (lf 882793494203629600) (lf 84023517546408279848181766)) (node (lf 7583703057) (lf 918821193455861790) (lf 7583703057) (lf 7583703057)) (node (lf 15906480325) (lf 1144026463994839116) (lf 15906480325) (lf 15906480325)) (node (lf 1958119) (lf 124807321190462) (lf 1958119) (lf 1958119))) (node (node (lf 12684894363) (lf 963857190736281630) (lf 972880879913992252) (lf 12684894363)) (node (lf 101717107957911) (lf 8412670155297269645356) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098997070629994644) (lf 1144031961552978006) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 7986798679) (lf 6051207674188580175886) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 204817) (lf 3244303) (lf 8560145015501272629268) (lf 204817)) (node (lf 125905692565667) (lf 981897977390645326) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325087) (lf 8855355989767643299894) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304280612) (lf 1022435872601735188) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288473615) (lf 3375425) (lf 8560009910810986151962) (lf 3288473615)) (node (lf 26941055082509) (lf 1135033558995271782) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023109831) (lf 8486529196882861523002) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 1022424878693253158) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1677910037) (lf 3260777) (lf 846766896207855652) (lf 1677910037)) (node (lf 12148170899) (lf 963857189729648670) (lf 12148170899) (lf 12148170899)) (node (lf 1695945) (lf 1026933972792016974) (lf 1695945) (lf 1695945)) (node (lf 974947) (lf 127558583386204) (lf 974947) (lf 974947))) (node (node (lf 18144022454287) (lf 954857687928700972) (lf 1044943972181196870) (lf 18144022454287)) (node (lf 9076653868811560468630) (lf 1035922480349102124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004270019068102) (lf 9371981942711529554020) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8120901689) (lf 6051252710184853962766) (lf 8120901689) (lf 8120901689))))) (node (node (node (node (lf 155659) (lf 2089087) (lf 846754801579950094) (lf 155659)) (node (lf 86441664369572614550798350) (lf 1144013270459334708) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 94905178124558541550665770) (lf 9371783757939645825076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 1022399588180606988) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1646761) (lf 3490079) (lf 7010483406417541988374) (lf 1646761)) (node (lf 15503532199) (lf 1135023663390621780) (lf 15503532199) (lf 15503532199)) (node (lf 4094042145) (lf 9371927874227233570870) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563297027211302) (lf 124804636852246) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403094675) (lf 3440975) (lf 7969732118148251156512) (lf 10403094675)) (node (lf 8707709976289488486540) (lf 1144052852273938439) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012101) (lf 8412670172889455689804) (lf 15638012101) (lf 15638012101)) (node (lf 7315693613) (lf 855785090914435128) (lf 7315693613) (lf 7315693613))) (node (node (lf 7969822190145161576596) (lf 3449251) (lf 7969840217733447778360) (lf 7969822190145161576596)) (node (lf 103915996995733) (lf 9372080983420424912926) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698602707) (lf 1026937271326900308) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 6493974566855176880140) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597579) (lf 1040497) (lf 7969687075554907602964) (lf 1597579)) (node (lf 855771900802154638) (lf 963872583764852794) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 68723570860077) (lf 963869284357554228) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232909938767) (lf 1022398488803180558) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 7453250302387237781643) (lf 3211559) (lf 7305739397988488773654) (lf 7453250302387237781643)) (node (lf 7046832169) (lf 1135024762902249558) (lf 7046832169) (lf 7046832169)) (node (lf 55530505150531) (lf 7896125300132025040954) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454227529) (lf 1022413883174158368) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 12147925139) (lf 3277145) (lf 7305739403486046912544) (lf 12147925139)) (node (lf 855780697633505422) (lf 8855256897381701435422) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14698504387) (lf 9371927886321861476428) (lf 14698504387) (lf 14698504387)) (node (lf 7584211047) (lf 1022425979681292348) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698111123) (lf 3506559) (lf 101161378742328) (lf 14698111123)) (node (lf 1499191) (lf 8855274919476792344620) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 9371927891819419615318) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443547861) (lf 8560181039900245147660) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 319495) (lf 3227913) (lf 792714904452071444) (lf 319495)) (node (lf 1351717) (lf 1035940071326973957) (lf 1351717) (lf 1351717)) (node (lf 4228341815) (lf 9298239976024551850036) (lf 4228341815) (lf 4228341815)) (node (lf 843875) (lf 1022399588717477908) (lf 843875) (lf 843875))) (node (node (lf 9961593097067841052678) (lf 3424567) (lf 891795195900248086) (lf 9961593097067841052678)) (node (lf 3959775243) (lf 1035953267681312868) (lf 3959775243) (lf 3959775243)) (node (lf 8412670172895966150788) (lf 8043744288718243676218) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080992018976014504) (lf 1022421580024102948) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 118208171548823) (lf 3391845) (lf 972865486751203360) (lf 118208171548823)) (node (lf 16174686377) (lf 7896134291938117009438) (lf 16174686377) (lf 16174686377)) (node (lf 1695823) (lf 9298113889528636407886) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 1022435875822960708) (lf 1974385) (lf 1974385))) (node (node (lf 10805747853) (lf 1035914784640122910) (lf 7305793463174249873470) (lf 10805747853)) (node (lf 101717107859607) (lf 8855401020266358947884) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1026940569861783642) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783959) (lf 7010438366023221690382) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 598041) (lf 3178773) (lf 8560262109091584475156) (lf 598041)) (node (lf 125906229469349) (lf 1080977169192976462) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551833759) (lf 7896134305132256542774) (lf 140200551833759) (lf 140200551833759)) (node (lf 130307766132901) (lf 1130531059751780372) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9731956877) (lf 3195205) (lf 828747000005984282) (lf 9731956877)) (node (lf 90673421238059478307651596) (lf 131950321795184) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8486466157489772093574) (lf 9371972912422530613306) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 124805710594086) (lf 1941707) (lf 1941707))) (node (node (lf 2214797333) (lf 3391851) (lf 8560081975002093977638) (lf 2214797333)) (node (lf 12550824099) (lf 8855419026968287068190) (lf 12550824099) (lf 12550824099)) (node (lf 1679561) (lf 9372026966613175435342) (lf 1679561) (lf 1679561)) (node (lf 811059) (lf 5903597691702104670220) (lf 811059) (lf 811059))) (node (node (lf 34636831121431) (lf 94566926450732) (lf 34636831121431) (lf 34636831121431)) (node (lf 8120639543) (lf 9372026947921477763116) (lf 8120639543) (lf 8120639543)) (node (lf 1108004270018969750) (lf 1135032458745413732) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1040507) (lf 7010483402019495477262) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 548883) (lf 8523604031) (lf 882783598598979598) (lf 548883)) (node (lf 105014166282395) (lf 963870384741597238) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124557991190806554) (lf 9298077846437966217268) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 1022408384273760268) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1812045835) (lf 3244321) (lf 720658409925640214) (lf 1812045835)) (node (lf 127005875298467) (lf 1144030862645379156) (lf 127005875298467) (lf 127005875298467)) (node (lf 466993) (lf 9298185933928534933558) (lf 466993) (lf 466993)) (node (lf 128108608413863) (lf 1022408385213284378) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013723795) (lf 3424597) (lf 8560036935707285307424) (lf 12013723795)) (node (lf 11879669903) (lf 774706005379743774) (lf 11879669903) (lf 11879669903)) (node (lf 1663051) (lf 9298113888429124780108) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 101161714286648) (lf 16175177957) (lf 16175177957))) (node (node (lf 50029859659787) (lf 3375485) (lf 7231979461982978293816) (lf 50029859659787)) (node (lf 134702859493557) (lf 8043591158634331406380) (lf 134702859493557) (lf 134702859493557)) (node (lf 14698569875) (lf 1035944470581657684) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 738667311011233804) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 7158066364012550996100) (lf 991345) (lf 7969714097152671875092) (lf 7158066364012550996100)) (node (lf 1297054836638023696) (lf 1026922978682372154) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 68723570810925) (lf 981883682867068980) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232909873183) (lf 1022407284896333838) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 81000834017446539126980612) (lf 3326247) (lf 8560117995003019984918) (lf 81000834017446539126980612)) (node (lf 12416524455) (lf 1035947767908483077) (lf 12416524455) (lf 12416524455)) (node (lf 97926681079912863791333380) (lf 9298077849736501100602) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 1022421579755667488) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14295670933) (lf 3391835) (lf 7010609512704666730528) (lf 14295670933)) (node (lf 1071961176731336846) (lf 8486340030305348829214) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 51132458639373) (lf 9371972922318135263308) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927759) (lf 124807186972732) (lf 7449927759) (lf 7449927759))) (node (node (lf 102815008776339) (lf 810734803271188510) (lf 7969849227131725791292) (lf 102815008776339)) (node (lf 31339772698647) (lf 7896125292435443646508) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 9298185951520720978006) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 5903624714399380570126) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1368199) (lf 3178765) (lf 7231952420594004721684) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 1135019265209892940) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 9372080995515052818484) (lf 8523341879) (lf 8523341879)) (node (lf 1892579) (lf 1022413882368851988) (lf 1892579) (lf 1892579))) (node (node (lf 13892722831) (lf 3277113) (lf 82469681070102) (lf 13892722831)) (node (lf 11611234443) (lf 1135032459483644004) (lf 11611234443) (lf 11611234443)) (node (lf 98530627489893313900199942) (lf 963872582892437562) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 124805576359972) (lf 893003) (lf 893003))) (node (node (lf 118209782145171) (lf 3539301) (lf 7231916400593078714404) (lf 118209782145171)) (node (lf 1080961228892078224) (lf 9371873817837565493278) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 13893198023) (lf 8486466157483194499150) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 1022435875957178438) (lf 16175177961) (lf 16175177961))) (node (node (lf 846764701211852940) (lf 86870479274014) (lf 8560181070686570725444) (lf 846764701211852940)) (node (lf 105015642742935) (lf 8855419034664868462636) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151126) (lf 1080983765390327898) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 8559964868217642598414) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1253511) (lf 3293461) (lf 6493947550754970746902) (lf 1253511)) (node (lf 8412526037914533249156) (lf 1135020364855738446) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228358193) (lf 8043735279319965663286) (lf 4228358193) (lf 4228358193)) (node (lf 9003074085041039229124) (lf 1022408384944848918) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10805715085) (lf 3342661) (lf 846761398649716762) (lf 10805715085)) (node (lf 103915460059277) (lf 1144046255204073477) (lf 103915460059277) (lf 103915460059277)) (node (lf 5973286983) (lf 9371981919621785370682) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 1022420481317765168) (lf 1958059) (lf 1958059))) (node (node (lf 5972959257) (lf 3285391) (lf 7010591507102250238000) (lf 5972959257)) (node (lf 33538930286629) (lf 8486529181489698734110) (lf 33538930286629) (lf 33538930286629)) (node (lf 1974417) (lf 8043744303011894837332) (lf 1974417) (lf 1974417)) (node (lf 2056437) (lf 5534689831825006821388) (lf 2056437) (lf 2056437))) (node (node (lf 52231030448159) (lf 819754097153851444) (lf 52231030448159) (lf 52231030448159)) (node (lf 94300641405253634983526424) (lf 7600878312461798129716) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426882133) (lf 9298240003512342544486) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089211) (lf 720654012013346830) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1204357) (lf 140204511772862) (lf 5682272796012252938260) (lf 1204357)) (node (lf 87421577519247) (lf 100064618807350) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224218816401005428890) (lf 9371873829932193398836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1126020317460381850) (lf 1022420478901846028) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 10403029131) (lf 3424547) (lf 8560027923010472411158) (lf 10403029131)) (node (lf 2751782949) (lf 1035945570965700694) (lf 2751782949) (lf 2751782949)) (node (lf 4765294659) (lf 9298194941127789690934) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1022424877887946778) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 7305703374689027883040) (lf 7748434236364146507923)) (node (lf 12819243151) (lf 6862999530218191224862) (lf 12819243151) (lf 12819243151)) (node (lf 6107521035) (lf 8855401037858544992332) (lf 6107521035) (lf 6107521035)) (node (lf 16980484325) (lf 124806918553656) (lf 16980484325) (lf 16980484325))) (node (node (lf 10404368998033136959498) (lf 3473789) (lf 7969876246530466807864) (lf 10404368998033136959498)) (node (lf 103915996881045) (lf 8412535047308448284716) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076869) (lf 9298239993616737894484) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389566549) (lf 7969786150348663422988) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 565253) (lf 3260675) (lf 6936714443421567451156) (lf 565253)) (node (lf 1319057) (lf 1135009369739460666) (lf 1319057) (lf 1319057)) (node (lf 139100906021037) (lf 1026919679140855860) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418591) (lf 846754801915494414) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 13758472331) (lf 3375413) (lf 846759199626461206) (lf 13758472331)) (node (lf 15637749925) (lf 119855693889626) (lf 15637749925) (lf 15637749925)) (node (lf 125907840311491) (lf 927843785873408058) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404841) (lf 124805307924512) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 47832447049751) (lf 3539291) (lf 7231979448788838760480) (lf 47832447049751)) (node (lf 3288702993) (lf 9371783745845017919518) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939107644646129676) (lf 1080976068808933452) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194319) (lf 1044959920737026108) (lf 16175194319) (lf 16175194319))) (node (node (lf 120409073901723) (lf 927828393583034398) (lf 882808887366418492) (lf 120409073901723)) (node (lf 93696104730989123407855638) (lf 9298086849239174463532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 972894631594852500) (lf 1080981566367072342) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147447) (lf 666610816484802574) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 139269) (lf 3293453) (lf 7231970434992514236436) (lf 139269)) (node (lf 95119098552483) (lf 1144026464598868044) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823216705567) (lf 9297996782744185028662) (lf 69823216705567) (lf 69823216705567)) (node (lf 59930430971973) (lf 1022420479438716948) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 7600770206283894702214) (lf 3473723) (lf 7010483408616565243930) (lf 7600770206283894702214)) (node (lf 12550758563) (lf 1080990363466727526) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821735768159698950) (lf 8855419042361449857082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909355) (lf 1022418281623388198) (lf 909355) (lf 909355))) (node (node (lf 7896026202252887867526) (lf 3506535) (lf 7231952429390097743908) (lf 7896026202252887867526)) (node (lf 3959840803) (lf 9298113863140357341214) (lf 3959840803) (lf 3959840803)) (node (lf 16040714383) (lf 981897976518230094) (lf 16040714383) (lf 16040714383)) (node (lf 958563) (lf 124809066020952) (lf 958563) (lf 958563))) (node (node (lf 103364428988556) (lf 1144001175831429150) (lf 972886377337913414) (lf 103364428988556)) (node (lf 9076653869361651925158) (lf 8855464070661142249516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441649815) (lf 1144034160576233562) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528440295481) (lf 6789095451536813932558) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1253509) (lf 3227927) (lf 7969687076654419230742) (lf 1253509)) (node (lf 10846928731713944436742) (lf 963886877550231636) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4228325409) (lf 9371900852629469298742) (lf 4228325409) (lf 4228325409)) (node (lf 9003074083391570215076) (lf 846759199962005526) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1319057) (lf 3260743) (lf 7969876230037792391194) (lf 1319057)) (node (lf 103915728511117) (lf 138547391594616) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047159881) (lf 1135009369001230394) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 1022435874480783408) (lf 1663147) (lf 1663147))) (node (node (lf 12416393367) (lf 3391859) (lf 828759094768107568) (lf 12416393367)) (node (lf 93089501971846011145191444) (lf 9371972897029367824414) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6107603027) (lf 9371909876321398472788) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 666609716973174796) (lf 2023651) (lf 2023651))) (node (node (lf 34636696870927) (lf 954862086109429812) (lf 34636696870927) (lf 34636696870927)) (node (lf 101717040857256) (lf 819754096281436212) (lf 101717040857256) (lf 101717040857256)) (node (lf 14564384981) (lf 9372081023002843512934) (lf 14564384981) (lf 14564384981)) (node (lf 8389501021) (lf 7969786151448175050766) (lf 8389501021) (lf 8389501021)))))) (node (node (node (node (node (lf 548869) (lf 139105000128700) (lf 828740403070435342) (lf 548869)) (node (lf 52231030431767) (lf 98964972961844) (lf 52231030431767) (lf 52231030431767)) (node (lf 1531963) (lf 8855274923874838855732) (lf 1531963) (lf 1531963)) (node (lf 977398781112287384) (lf 138001326563388) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1646737) (lf 3244315) (lf 6493974572352735019030) (lf 1646737)) (node (lf 11342766243) (lf 1035944471588290644) (lf 11342766243) (lf 11342766243)) (node (lf 4094107697) (lf 8855419040162426601526) (lf 4094107697) (lf 4094107697)) (node (lf 57731273252903) (lf 1022425977131155478) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5570207763) (lf 3440973) (lf 1044919782925385754) (lf 5570207763)) (node (lf 6936768500368374268044) (lf 139647037456504) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012103) (lf 9371873843126332932172) (lf 15638012103) (lf 15638012103)) (node (lf 7584194605) (lf 846777891659677752) (lf 7584194605) (lf 7584194605))) (node (node (lf 12416458905) (lf 3252619) (lf 891809489551409200) (lf 12416458905)) (node (lf 103916265447603) (lf 9372026940224896368670) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698586323) (lf 9371927890719907987540) (lf 14698586323) (lf 14698586323)) (node (lf 2056371) (lf 675616916227932172) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1597575) (lf 1040509) (lf 8559964871516177481748) (lf 1597575)) (node (lf 720663361889681550) (lf 927843786880041018) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 8389107771) (lf 9298113875234985246772) (lf 8389107771) (lf 8389107771)) (node (lf 68725718556749) (lf 124803965747212) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 13624270987) (lf 3260709) (lf 8560081966206000955414) (lf 13624270987)) (node (lf 3825541157) (lf 117656670634070) (lf 3825541157) (lf 3825541157)) (node (lf 13624729795) (lf 1144014369366933558) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 1044959918455324698) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10182981044251920580612) (lf 3178841) (lf 6936804522011184791584) (lf 10182981044251920580612)) (node (lf 12819161231) (lf 6863008537417445982238) (lf 12819161231) (lf 12819161231)) (node (lf 13893198019) (lf 8486484170782192386124) (lf 13893198019) (lf 13893198019)) (node (lf 15906480301) (lf 882808887701962812) (lf 15906480301) (lf 15906480301))) (node (node (lf 12550660251) (lf 3408255) (lf 891813887597920312) (lf 12550660251)) (node (lf 9002839869819446395028) (lf 7822257251347178405932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 8486484176279750525014) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549861) (lf 8560117989505461846028) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1105927) (lf 3383707) (lf 7231916391796985692180) (lf 1105927)) (node (lf 12013838499) (lf 963882479503720524) (lf 12013838499) (lf 12013838499)) (node (lf 16980091053) (lf 9298194940028278063156) (lf 16980091053) (lf 16980091053)) (node (lf 1769632) (lf 124804099964942) (lf 1769632) (lf 1769632))) (node (node (lf 9961376916589078724614) (lf 3522869) (lf 882787996645490710) (lf 9961376916589078724614)) (node (lf 1400875) (lf 1144034161180262490) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 954865383637680186) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8855486620552901755048) (lf 1022418281489170468) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 84023517546408279781031942) (lf 3342687) (lf 8560172043696106668064) (lf 84023517546408279781031942)) (node (lf 11879686313) (lf 9298077834343338311710) (lf 11879686313) (lf 11879686313)) (node (lf 13758931085) (lf 9372081008709192351820) (lf 13758931085) (lf 13758931085)) (node (lf 17114718415) (lf 124807321206846) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403094669) (lf 981871589111578654) (lf 8560262131081817030716) (lf 10403094669)) (node (lf 105015777091751) (lf 954857687056285740) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 9372081014206750490710) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 6493929531958414721038) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 335889) (lf 3260687) (lf 882786896999645204) (lf 335889)) (node (lf 125906229436579) (lf 981897977524863054) (lf 125906229436579) (lf 125906229436579)) (node (lf 17114325179) (lf 918834387595395126) (lf 17114325179) (lf 17114325179)) (node (lf 107598678058756990325784612) (lf 124804502618132) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 2214731789) (lf 3547567) (lf 8560027925209495666714) (lf 2214731789)) (node (lf 33538393350157) (lf 1144040757645852677) (lf 33538393350157) (lf 33538393350157)) (node (lf 7896134315035445444742) (lf 8855464078357723643962) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 1022425978204897318) (lf 1958125) (lf 1958125))) (node (node (lf 2214797335) (lf 3309929) (lf 882795693226885156) (lf 2214797335)) (node (lf 12550856883) (lf 9298122870339612098590) (lf 12550856883) (lf 12550856883)) (node (lf 1974479) (lf 9371972923417646891086) (lf 1974479) (lf 1974479)) (node (lf 974931) (lf 127558583386206) (lf 974931) (lf 974931))) (node (node (lf 34636831121435) (lf 963864887183458348) (lf 118753564786776) (lf 34636831121435)) (node (lf 1515577) (lf 9298194935630231552044) (lf 1515577) (lf 1515577)) (node (lf 972895731106496662) (lf 1080989262948466788) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 66527500640313) (lf 6493974567954688507918) (lf 66527500640313) (lf 66527500640313))))) (node (node (node (node (lf 286731) (lf 8523800687) (lf 855762000700489742) (lf 286731)) (node (lf 86441664369572064459407374) (lf 837769595174993974) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94905178124558541550665754) (lf 7822338320538517733428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 1022401787203895308) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 7379454317793767374980) (lf 3522847) (lf 7231844335302459260950) (lf 7379454317793767374980)) (node (lf 127005875314855) (lf 1144030862041055237) (lf 127005875314855) (lf 127005875314855)) (node (lf 499761) (lf 8486529194683838267446) (lf 499761) (lf 499761)) (node (lf 131407277777095) (lf 1044959918186889238) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013707411) (lf 3457359) (lf 738678306127511584) (lf 12013707411)) (node (lf 8707709974640019669132) (lf 1144052852877934716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777865) (lf 8486457149184428113996) (lf 1777865) (lf 1777865)) (node (lf 8389501005) (lf 1022421581366280248) (lf 8389501005) (lf 8389501005))) (node (node (lf 1269787) (lf 3473785) (lf 846777891189915704) (lf 1269787)) (node (lf 99517816152213) (lf 6862999537914772619308) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134467) (lf 9298185950421209350228) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 7969714092754625363980) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1335443) (lf 8389599345) (lf 8559982885914686996500) (lf 1335443)) (node (lf 855771350710796430) (lf 963872583899070522) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 9298122882434240004148) (lf 4094074925) (lf 4094074925)) (node (lf 69825364451415) (lf 1022399588314824718) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1155085) (lf 3227943) (lf 7969822184643240591382) (lf 1155085)) (node (lf 7046897705) (lf 1144031962022789206) (lf 7046897705) (lf 7046897705)) (node (lf 55531042021443) (lf 8043699252721969889338) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500738633) (lf 1022418281220735008) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14295408787) (lf 3293529) (lf 828750298540867616) (lf 14295408787)) (node (lf 1071961176731369638) (lf 819742001653530654) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14698504331) (lf 8855464088253328293964) (lf 14698504331) (lf 14698504331)) (node (lf 8523751535) (lf 972880880249536572) (lf 8523751535) (lf 8523751535))) (node (node (lf 12550627467) (lf 3539327) (lf 1044936275599786040) (lf 12550627467)) (node (lf 34638441930791) (lf 837764096744439852) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311307530389) (lf 8486529212276024311894) (lf 119311307530389) (lf 119311307530389)) (node (lf 16443547829) (lf 8560262104693537964044) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 581639) (lf 3260681) (lf 792714904586289172) (lf 581639)) (node (lf 29140078338083) (lf 1035940073541779532) (lf 29140078338083) (lf 29140078338083)) (node (lf 4228341791) (lf 9372026952319524274228) (lf 4228341791) (lf 4228341791)) (node (lf 811075) (lf 1022405086275698708) (lf 811075) (lf 811075))) (node (node (lf 9961593097067773902854) (lf 3473719) (lf 972859989058846742) (lf 9961593097067773902854)) (node (lf 1417387) (lf 1080989263955099748) (lf 1417387) (lf 1417387)) (node (lf 8412670172896167501956) (lf 8412679170193105797178) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909421) (lf 1022424878559035428) (lf 909421) (lf 909421))) (node (node (lf 118209782161559) (lf 3424613) (lf 8560262115688654241824) (lf 118209782161559)) (node (lf 16174686353) (lf 8043708244528061857822) (lf 16174686353) (lf 16174686353)) (node (lf 52232104501263) (lf 9371900865823608832078) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584161841) (lf 124807723843652) (lf 7584161841) (lf 7584161841))) (node (node (lf 12684894357) (lf 1080950780913909790) (lf 882809986878046270) (lf 12684894357)) (node (lf 135802102669463) (lf 963864886311043116) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641470487) (lf 9371972930014716657754) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114783927) (lf 7231799294908138962958) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 598057) (lf 3195157) (lf 81370169442324) (lf 598057)) (node (lf 125906229502117) (lf 113258624122958) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 8855364996966898057270) (lf 17114325151) (lf 17114325151)) (node (lf 134705812644005) (lf 1022401787874983958) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10805715087) (lf 3227973) (lf 828747000140202010) (lf 10805715087)) (node (lf 90673421238057828838834188) (lf 131950456012912) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466157489704943750) (lf 8855473085556978401338) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 1044959919260631078) (lf 1941675) (lf 1941675))) (node (node (lf 3825410069) (lf 3441003) (lf 8560118003799113007142) (lf 3825410069)) (node (lf 12550824083) (lf 981871588239163422) (lf 12550824083) (lf 12550824083)) (node (lf 1974477) (lf 1135020364117508174) (lf 1974477) (lf 1974477)) (node (lf 679987) (lf 6051171644292049518604) (lf 679987) (lf 679987))) (node (node (lf 52229017165847) (lf 94567060668460) (lf 52229017165847) (lf 52229017165847)) (node (lf 3825639465) (lf 1135001672419835948) (lf 3825639465) (lf 3825639465)) (node (lf 1108003719927611542) (lf 1144039658134372452) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1007707) (lf 7231844330904412749838) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 548899) (lf 115457101795695841518534718) (lf 972855591146553358) (lf 548899)) (node (lf 88521357582479) (lf 981884783251111990) (lf 88521357582479) (lf 88521357582479)) (node (lf 105016045559963) (lf 9371864822732938641460) (lf 105016045559963) (lf 105016045559963)) (node (lf 137453652033738) (lf 1022413881831981068) (lf 137453652033738) (lf 137453652033738))) (node (node (lf 1812062219) (lf 3277089) (lf 720658410059857942) (lf 1812062219)) (node (lf 15503646887) (lf 981902375437156438) (lf 15503646887) (lf 15503646887)) (node (lf 466977) (lf 9371972910223507357750) (lf 466977) (lf 466977)) (node (lf 9076870068535266394310) (lf 1022413882771505178) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14161207443) (lf 3473749) (lf 6789194540624220913696) (lf 14161207443)) (node (lf 12819243175) (lf 9297933719155262193694) (lf 12819243175) (lf 12819243175)) (node (lf 5302231115) (lf 9371900864724097204300) (lf 5302231115) (lf 5302231115)) (node (lf 16980517101) (lf 124806918537272) (lf 16980517101) (lf 16980517101))) (node (node (lf 50031738740763) (lf 3391869) (lf 855785090444673080) (lf 50031738740763)) (node (lf 101716973625493) (lf 810742498980167724) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 9298194957620464107604) (lf 1744981) (lf 1744981)) (node (lf 8121131093) (lf 8560027917512914272268) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 106501) (lf 3162371) (lf 720657310548230164) (lf 106501)) (node (lf 10805829777) (lf 1080966174210916410) (lf 10805829777) (lf 10805829777)) (node (lf 12685107381) (lf 9371927873127721943092) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451359) (lf 1022408384407977998) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 9887797121270128132100) (lf 3375405) (lf 7305757412386998288406) (lf 9887797121270128132100)) (node (lf 15637749927) (lf 1035947769988956250) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 9371864826031473524794) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487591464) (lf 1022424878290599968) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 7822230218758660702340) (lf 3440987) (lf 846764697050382368) (lf 7822230218758660702340)) (node (lf 1071961176328683662) (lf 8855274911780210950174) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12249124504285601153092) (lf 8855473095452583051340) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8523735119) (lf 103360737558588) (lf 8523735119) (lf 8523735119))) (node (node (lf 120407194820755) (lf 819742002525945886) (lf 855787289467928636) (lf 120407194820755)) (node (lf 34638307581975) (lf 918828890037256236) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771093) (lf 9371972927815693402198) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523817079) (lf 6051198666989325418510) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1630343) (lf 3195149) (lf 7969822183543728963604) (lf 1630343)) (node (lf 88255274414891845003001860) (lf 1144026463994478597) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341855) (lf 7896044233139708969014) (lf 8523341855) (lf 8523341855)) (node (lf 1859779) (lf 1130500273425743892) (lf 1859779) (lf 1859779))) (node (node (lf 10671480971) (lf 3359035) (lf 1044917583902130198) (lf 10671480971)) (node (lf 1400995) (lf 1144039658604183652) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 9298122885732774887482) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 124805576376356) (lf 892971) (lf 892971))) (node (node (lf 118209782210711) (lf 3408231) (lf 792723700545093668) (lf 118209782210711)) (node (lf 3691421747) (lf 7896161313535881281566) (lf 3691421747) (lf 3691421747)) (node (lf 13893197967) (lf 963883578008715342) (lf 13893197967) (lf 13893197967)) (node (lf 16175177905) (lf 124807858061382) (lf 16175177905) (lf 16175177905))) (node (node (lf 87971266199692) (lf 1134993976442454046) (lf 8560262135479863541828) (lf 87971266199692)) (node (lf 135802505322647) (lf 981879284820557868) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215052822) (lf 9298239996915272777818) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144050110474928310) (lf 5903651735997144842254) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1384583) (lf 3326229) (lf 6789095455934860443670) (lf 1384583)) (node (lf 8412526040113556504708) (lf 1144027563976278094) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228358177) (lf 8855392018564662329398) (lf 4228358177) (lf 4228358177)) (node (lf 9003074085041039229092) (lf 1022413882503069718) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11879456909) (lf 3162439) (lf 7231979445490303877146) (lf 11879456909)) (node (lf 103915728511141) (lf 1144046255673950320) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028807) (lf 1080966173204283450) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 1022421580829409328) (lf 1859787) (lf 1859787))) (node (node (lf 5973155865) (lf 3441009) (lf 7231952435987167510576) (lf 5973155865)) (node (lf 33538930286613) (lf 8855464062964560855070) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080977173958426768) (lf 8412679184486756958292) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 2007267) (lf 5903624713299868942348) (lf 2007267) (lf 2007267))) (node (node (lf 17044242358287) (lf 837768495797583924) (lf 17044242358287) (lf 17044242358287)) (node (lf 101717107974313) (lf 7822239241346715402292) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691760790363645214744) (lf 9372026979807314968678) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2056411) (lf 8560009904213916385294) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1597573) (lf 140204511707326) (lf 5903633724897170210836) (lf 1597573)) (node (lf 105014032031895) (lf 1135007170581987382) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224227823600260169882) (lf 8043735278220454035508) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020317460381850) (lf 1022421578413490188) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 11476770955) (lf 3457315) (lf 6789194535126662774806) (lf 11476770955)) (node (lf 3288670247) (lf 1035945571099918422) (lf 3288670247) (lf 3288670247)) (node (lf 97322144410151951708749891) (lf 1080963974181027894) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1908841) (lf 1022425977399590938) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3424599) (lf 7969786161343779700768) (lf 1220629)) (node (lf 16040583345) (lf 8855247890182446678046) (lf 16040583345) (lf 16040583345)) (node (lf 13893214411) (lf 963882478497087564) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 1044959920468590648) (lf 15906676941) (lf 15906676941))) (node (node (lf 10404369013426501148690) (lf 3506557) (lf 882806688208945208) (lf 10404369013426501148690)) (node (lf 134702859460773) (lf 8855256905078282829868) (lf 134702859460773) (lf 134702859460773)) (node (lf 51133264076821) (lf 9372026969911710318676) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389566517) (lf 792710506539778060) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1155205) (lf 3293443) (lf 8560027921910960783380) (lf 1155205)) (node (lf 2617548835) (lf 1144016568860000314) (lf 2617548835) (lf 2617548835)) (node (lf 16980091067) (lf 9298185932829023305780) (lf 16980091067) (lf 16980091067)) (node (lf 69825364353055) (lf 1022421578547707918) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 11611021453) (lf 3391797) (lf 855766398747000854) (lf 11611021453)) (node (lf 12416589993) (lf 119855828107354) (lf 12416589993) (lf 12416589993)) (node (lf 125908377182403) (lf 9298086856935755857978) (lf 125908377182403) (lf 125908377182403)) (node (lf 132506789388489) (lf 124805307940896) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 84022336846697872777953286) (lf 3244381) (lf 855771896305139744) (lf 84022336846697872777953286)) (node (lf 7583703085) (lf 7822338308443889827870) (lf 7583703085) (lf 7583703085)) (node (lf 13758980293) (lf 9298239989218691383372) (lf 13758980293) (lf 13758980293)) (node (lf 1974511) (lf 1022424880303865918) (lf 1974511) (lf 1974511))) (node (node (lf 8043618172539877081226) (lf 927828393717252126) (lf 7969885255928744820796) (lf 8043618172539877081226)) (node (lf 93696104703966975552176150) (lf 9371873825534146887724) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098997070630109332) (lf 9298239994716249522262) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8523800679) (lf 8559955861018387841038) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 204805) (lf 3326221) (lf 7969840197942238478356) (lf 204805)) (node (lf 99517145063587) (lf 954876379626373198) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216672799) (lf 9371783759039157452854) (lf 69823216672799) (lf 69823216672799)) (node (lf 59930430971941) (lf 1022421578950361108) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 1187857) (lf 3506491) (lf 7305631313796454940698) (lf 1187857)) (node (lf 12550758539) (lf 126451891093509) (lf 12550758539) (lf 12550758539)) (node (lf 127008023060679) (lf 981886981401952314) (lf 127008023060679) (lf 127008023060679)) (node (lf 811083) (lf 846767996055027750) (lf 811083) (lf 811083))) (node (node (lf 7896026205551489900678) (lf 3178857) (lf 8560118002699601379364) (lf 7896026205551489900678)) (node (lf 12282405043) (lf 9371900839435329765406) (lf 12282405043) (lf 12282405043)) (node (lf 1071970524325265550) (lf 9298140911126400680014) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958547) (lf 124809066037336) (lf 958547) (lf 958547))) (node (node (lf 103364831641740) (lf 810742499852582956) (lf 972886377472131142) (lf 103364831641740)) (node (lf 9076653869361651925142) (lf 1026915281094344748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415255) (lf 9372081016405773746266) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131113) (lf 7231817309306648477710) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1384581) (lf 3277079) (lf 693636812161368086) (lf 1384581)) (node (lf 10847144904496058220550) (lf 981901275925528660) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 516153) (lf 8043744286519220420662) (lf 516153) (lf 516153)) (node (lf 1892455) (lf 1022420479572934678) (lf 1892455) (lf 1892455))) (node (node (lf 1450129) (lf 3293511) (lf 882790195668746266) (lf 1450129)) (node (lf 130304007577741) (lf 138547525812344) (lf 130304007577741) (lf 130304007577741)) (node (lf 12101532535098123534404) (lf 1144016568390189114) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9224444023323630321834) (lf 124806381666352) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563877015) (lf 3424627) (lf 8560118009296671146032) (lf 14563877015)) (node (lf 93091568025198314593337380) (lf 1035914783767707678) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 8412697198885266473044) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 8559955859918876213260) (lf 2023635) (lf 2023635))) (node (node (lf 52228882915343) (lf 963869285229969460) (lf 52228882915343) (lf 52228882915343)) (node (lf 101717040857240) (lf 9297978767246163886132) (lf 101717040857240) (lf 101717040857240)) (node (lf 14564384969) (lf 1135039055815180400) (lf 14564384969) (lf 14564384969)) (node (lf 8389369917) (lf 792711606051405838) (lf 8389369917) (lf 8389369917)))))))
set_option maxRecDepth 524288 in
private def p37170 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22964c388a4a5f32b5c56c808ea5ef03cc04752f58aea023a979c18b011d4bc63198d58a5df0b242168410a5db0d2c975c73f0665202e3f9880aa5cf104493486148b8b0f941ee811302fa056a2dec5bd0ef2171296ac4a9094216ea965c1a712db10ec4b6529986de0db494352978fea1d2494c526991c2239c49e51ed8fea1f2c3a0881a87831f241e049718fee49a24b7c7f324d1247e965881a9223263448f461f8c3e49bc60446eb9292244230fc61f18a21c945cb82c90e3a30f4325872318261c5c62587f10e021bb437586e723da314c40f88192536112c3da87cb0f9e30b46228bfd0e5a1a841ad9297186a1464372896f12e226344bc895911ba4b7c344920b1832134459080db0abd4a5e8f68c5324e31bac37388190efe1bb430b51fb81fe023a8f6c61f18a21c5c4168c4a92d7239c470461f8c3e2e5c38d91ec92b725e44ad461f8fe210b430f89a5132a25ac8f6c833189525ae38086ed0dd61c6438a8c13187a1e6c40086270c4a309461a88118b0e185a30fc42d11ae204461a861f18a6114446b87f1059210b4208818f102230d437686eb0c3524ce3f8845b24e1187e16489331642187c9738bfc92670b2437586e710262ff43e7929690271fc41ad84590819204646b82c9085a1fc437586e710222c840cb91f725d647ec2258c5323da2ff2408c8d7059210b43f886eb0dce2044629881f25ce112c9388bfc90230b243f8881112d61c04412881318961c6438a8c13187a146496a481192d624cc46b82c9085a1fc4380840d0ede1db44128c4b0e32304c28c86250dca204430652eb88ba47da974d2211329187e1ad87f10dda1bac37391fb081a063c225861f0efe2082973c6eb0dce11b48f652e58fe21134938522f8fe2113c0cb92e5081e1b8c91752e5889e47da93bc64d24ed4b8e07880dca5c31bdc3c4861c878304f41e052df89a61a2296ec4bb00694b6e21f87f910114b6615f8404a5af143404752d58c961b92945c7f923e610748fa836d06de4a2a442c99111094b4e44b92d1909e01c28f9c7f90dfa0b7416f91f2a58b0af436545d58afe175295dc5fd257549be9628c5124de4b146289289259f1fe4233881ea59b052c0474847908e22da965c78108314b1621f92c4a59325c437252c78e762062962c7f91012201c37387170ee6312c40c882d18a54b0e38d8529253d4b0639f832ea57f201c3bc8616a513209c62949978ff21e341b6836f2512187a421c843132d4af616c86fea57716142f452b98ef61e342df52b58e4e4ad295bc2d308764ad6060830ca567269449952b189ca47c2957c7a9100d4ab621f87f924194aae39d881ea553044c0b052a78f5216fa952c5890b1600d2951c7d502ae0f92950c7d507c917b614383368bcf17b43bf85e6a53f1cf437f45278a56149c01a468d8c9a1a3294ec6550e8613943e8869ca5371f3440c529988ce206a94bc46b10354a5615b82b10ced4a4e423896b0dc924ee3728995134a25aa422c84512754a46302808ea51f0304187528d933224d2945c52f251314b401a52878a4a148401a521fa43e24d2942c6570cb200d2484c97912114a0e3108536a50315f4310860ca4ff1fe40d3841ea4fb194c3909248a4f71f540ab83dea4f326344ac43ff87fe1b9293bc4d30d1949d64ad8979124149ce372893912f225c2938c35b081949be39f8c4b104a1d24629526d8af6174a935c58d0faa055c2f752698f52200a933c933134a2412932c58d0bdd498e49989a5132949863a28298a4bf042c09b525d8e8a48d2427c975109d496e25084e88757010c158824304e90e861d0877b075549664378993112506862c68618833f0684006819e821f0444087878ea4af0d8420c525582b21f540ad525386be0f7a8f8c7d323e1494628185590aed493e9279117055e4492927c2ab055a44ca926c0410306023a925c24304e5451e32986570991450e8a1914b09e6451a8a1c4f709f6450a924c7f905a61bfa923c18b0a26491291ec2cf247944268849115053a4442884c2a305524422922c055056a023a921c74908e149061678727247f148c37f523d8e8a0cc291dc0570a0e023a91cc1c1038a0ea291bc1cd03a20ea2451c993114548d6158805504860a628afc2b1056e457a47bc99111ed48ce2b6808ea46308e432347618fd6183c308840f12661d8442389951001183e3f588d711be211c42289951276183c308875f0daa2002917c76f0c2548b63f9871d0f4e2012915c7ed0f86117c40b52298a22023a913c6d11002265442388d712f6103437087708da31b4436b8771081a48964bf898d11b5488e2c392058fee48120ddc74b0abd06de0db81bb006948864d288d6a43f210c4d3521d82ae08ba8ffc64b0f461c348ff521b82ae17a290cc9330afa12cc42389130b4d19d63298674a42f21f44c38864a42b1f543c75213849a484619c82eaa41f04d40ec520d8e462022905c1970829482609e820aa40f1fdc2c692058a52185a901c653098a19f246cc99911b1480632591ff84a219a28fec50d0d9525b6169841a87ff26644b643fd87fe02241fe51fb86b6104a8fcc7ef0afa188c30651f78fde065c20849a3934a268a405c7a9101547d630e878d083947ce30e85930b2a00d28f8c6550e8a0a5c34e51ef894e13ba8f6c7cf10411b16041808906a91b0e361808d0d89) (ReplayFast.packedGroup 6 0x1042331c64b0cc5049601c81248d13193434442598076096212ac03b04a9095e01d825684a700ec12944b5807a12d225bc03d096d02d601b80b4816f00dc05b40b1806e02c2059c037016502e601b80b88287012c0a14141809605020a3c04b028d05160258144827f012c09f40c78092031a064c0490191033e02480ce819b0124066427f809a09fa140c04d050109f6026827c850b0134142412b807204aa25cc03d0971096e01d825a850701341414129807204a2093c039024d135e02784d689b3013c26c44d5809e135226ec04f09b9136e02784da8d171934345494d9332253244dc9a5113521464d2885091932694464483d92ea20f2478c97511e122c64ba88b0914f25d4453485b92ea216a4a4c97512c9219e4ba886691fb25d447e483b930e20ea47dc98712c523be4c388ee915f261c457487d930e21f2438c98710e1239e4c388fa91a3239c46848c791ce231a447c8e7111d127e4a4849e92472524491491992922462485c949121522364a4888c928f25e4964424192f20902429c98d10a523064c688c0922b263448a4945931a253a471c8e3128d2506471894091eb238c47a493191c625a2481c8e312612406471890091db25144b348b3928a22ca454c945115120e64c9883891d3264c4764837932220da455c99111551dc64c28770913f260c3b8489d93021dc244dc97b0ee11b964b986e489ff240c27f449f91d2127a120c89f0481214e44e824090a3226c120407190a601c2425c85100e1212642580709083212403840199082006241ec83d003120fe41f8018907720ec00c4839907200629c1c4b30e161e8429e80af061e093433448e191c2239c9c0c9af102d24d631b845d032e103c3b787ed08221b8c3b486dd102e269c4cc89350c2910363f8840c882b1fc420a440f8fe2103a209c7f1082520063f58800902f1fb440b46118fde184230ac7ef0c2918363f7860c8c271fbc30946658c961992333c64b0ccd19a63258668894f015c253536d80a24db298fc053263d206e3fa881aa5c7014497153338caa4cca95bc727256d25b63fc896ca5971fe496552ed859e4bb2955c7f525554b1e3fa92c6a59f1d24967529b8fea4a6a92ac05324a9498602a9260a55f1fcc95752958ca64a5292fc04124bd496e02b925aa553014c954520d8fe648320d0c7f70341495e3fc9256a4970ac4925515f856a457a14cc055053113ae02b84ea89df015c27744e980ae13a2273c05709cd13b602b84eca3df015c8f7481d8fea207240fc7f5103d20863fa882084e7010c139461b8fee186a30cc7f70c31107e3fc841e8c2f1fdc30b461d8fee1872408c7f71021201e3f9880684971964125469d8caa1a720adc05302b50576029815c82c3014c0b0415f80a6057a06ec05101b9030e01f80c2826f010409b415980a6056233bc6530ced19ee329867a8d37195434d46998caa1a6234bc6550d2d09c6021827084f3010c13c4275808609d213bc04304ed132602284c8898f011426344cd808a1332265c0450995133e02284ce88331fe420c441b8ff2106a20ec7f9083919e632986788cfb194c33e48098fe62022402c7f31009200e3f98802a6df01449b753678fd64d9a9aec04326b94d0e38d9342a5c31fdc9705147808a451a9bfc1970c1e47da40cc7f5103120de41b8018814f029c37f537d89d6195c254878ea6f71e3c08e937685bf1be416f82dd0f1e4de62c7859100694dde37c86f7015a4a128b9d173224e125488c5173892e12648b95375806200a4298537383be076404e80c2a6e31ccc345536f81e6155c9b644a78aaa129c274536d814e03729b5c2d908c20cca9b4c70d04a20baa9b3c7ef0fda377a9b2c64b0c9a378a890c49722414d8e24a8499226147ae8f591690cc2476298ec02d0a564c729b0c2d30876070c186535f83160fea9aec077004a09d29adc05300aa0f92870d0e1212a07dc7f953599346252a46bc69f0eb5211e42388d6a6af1e6c384864b0fd6252c45e89950cd20e142d2880093c710cc21389e2a6ab189476a5353918622ee4bc88baa6a312541bf534f8a3647e29a6c0410086397476583791e11243e4bc890ea69309449a4534b86b20dfa9a4c70d0c961e8c217835707d219949a3c37f12a325444bc88c2a68b0b2421292e4a68700fc021834b059e0c2a9a0c94f131a22e299fc35707d20eea912d2250ee14cf618e8f3ea6770a747775339862a0c7420f53378e7e0b642308336a66b10ec187481b8e76206a999c7390d3125664ac898d12194cc64bc895081970124065484d930e213403852ff80e24bfc129532f929e26344cd532d82fa023a995c92710f3264443c5307830e4c1a4bec99912fa1dc2988c235262221f2994c92910df264c437532789f217ea992c05100aa0cc2991c5d10a9e298a990c10302814c7e0bf8158a63b13ac2af531b889a32a298cc35906b62ffa466c98d11994c5e3d1897f931a25fc3b848bf933222fa495c98712554c56448886193222182989c92b2623261c44a4f039e063b02987cd730c5a371a978d30f25e236aa987c62f0c72357a781c4991e054c36228845518b949d63e285d324ea1a22985c6211a8d215e4c98856a6130624983c0fb011d4c1607e808ea607012c43d8140a60318bc3198d52a5ff228c42552fd81e60cca427c071109e24b297dc051066d)) (q (ReplayFast.packedGroup 6 0x522e33884ce9733302c2128b98976310bc2118bb0a913026c061548781b611c2a39c7a10f461e546125471a8e251caa32c42728c95216084813ea907060c1c98404a903025c064547f83060ea2a3ecf551dd21a1c7b0547b8b3e049aa3cc8a9109551de1e4815e8d73212c47686b8a8eb51c45f79473884e2ebaa38c433084a33f2a37c8e3110551b608e8034934b14044d2546b847e094aa34c2f904e5519e735837b1db151962128bd0971f10cc2138431171d51261699465289148563fc8367242951963bd841ca89f0d9ca27546382f6057aa30c12528bf21bc43d545d8dde1072a25c4532895516e16c9416a8b30aa4968540f8f3a503aa2bc46705b24a5c3c0841ea74f1e749d354558e165072a29c85b10e551461ac8423081d513e23082d9083d513628c853ca89704f43e49442923f119c48f54498e4a10f44025447852e0f92a22c11302b5510e1f48357077951063d8878ea87f1d0c3e884e50d2d50f628986cca87709443d18664a8730d5c4bf54378dc610523b4c769102d50d63d58804a8671ee44bf54318dae2002a17c2cf061950b61678332a8570b3c37f54299332509e3e7846b1039509607380b8a847065c209542184a20dfaa0fc8311c0150762598668a83709bc1d45419886e0d849db5417886e495a9efc13527bd501e1ad8459280d505629386fe8ee323443b842df85be1072a01c79f0e22500aa09c09b00691f1e3e387bd1be5504639b922aa81f1c3c400540d8e1e498aa05c13d09a61762a04c17902b1501e49e884512d626b44bd86dd245550161378676a80710d440054018c9a1f1c4bf53ff8f6204d42e053fd8e021bfa9fdc84d10c90f061ad83c08bab04f42ea53f98dfa0c329fbc13d0f9217529fac35b081d4fce307840ea7e305fc0af53ef918e1dc248fc74905b2247a9f6c7b1026a16fa9f5c7ad0a0213229f4c5bf0b7a4f9e3d684c8a7cb1b8c30a53e38bfa4f862c285bea7bf1ec41d253dd830e100a8f0c5cd23c14f6e1b083a4a78f10ec9e353d982f605629ebc26f0e4219f29eac72527a7111c40253d1884a0b2420853cf8e961bfa9e6c41708e14f2e291861ca7770d843c753b785b210729d9c3f307014e6e1318308a72f148c30b499993324b749d9497190221bb44b85395894a131a96ec7cb0e822062964c7a512fd4a2e9988662a3f306cc20e51e58b0e16ea64cc1b32515321e25084e6990304d41b192dd0b8531de25985a718df14dc484891698cb1e542bf85f523bd31663a087cb0d3a1a5c5cfc2b70d992cb62c285ba933326649cd8c9e9333321c5cf8565193219345968c6f0e6a18d464f87b918b23204269857f13321bac650898523f21f8463b8c650ba5266626987350f8a19343758998a3bf12cc9644b9f965a31646408b9f0c7618c431e93bb18dd2e7e64f9395173e31649db8ca123be482c3b98807088a0ff28efcc81278a327c64c8c6f09da134c8f287e10d46477c648818b272d316662c8c9ea7930b0c36353c785a610729e2c2c30d95257621b841c92470afc1fd46eb8a3615fc4ab895d251a1bac49186150aa607dc2ec51f989a61cd428d91f9278724e49e0c90f0aa14efe42588b304f94ef63b9877f0b7d4e362e98911126d319648e938d251a183463253a985b210629c3d2630c21238622e88e112692e7e9d48b2d173e4e1c64086310c7a4eee6438ca3277314a490593b58efe185a9c3d339194618dc9038c86973f4ea45cf8089276a320464f86cb236247a43028c770af64edc650938724164e529d1c6a324eb1c2c93a53878ee61dfc9d19386a76f20c464f51b18fca1f848d851e9a3d246aa9d1c5f10c0a158463b8c650f2e4e8c964c6212592253a9dad33927674e5464f53b1934e4ebe946894ea7532cb49d48c6f0c6a18ec31f8c871902328c9d6c58d25364eae3798616a7532e7c04486cb193e31bc64c8c59190213b426991a70fc647924ccc98525de2662931d26310014e9e3888800a74b13142dd53a3895612cc648871d0ce94e8641c8862a73f028c971539d814603725cfcc9f173e4e6e9ca874910321dcc3bf883119424e6630b914d8dda200a62cd39327292e7e5968c87173e18dc3188ca3272632025cfcc9f272a321c64f8b2d0e924b3c9c98819103e316464087730896065c2bf8831194245344b793210e4a201c6328b9f084214641648990a29b2cb46438c59032e320464f8c770c0e17d48d591030916125c8e281c522994e5e9c48606a72b20ac65153938e924a6a9c8c749103d4e3e33185a71232254a9c6c69f0d4632449c5c71f0f5a131433a53898e3a25ba9c3d205190d4e164878938a6e31c8c40253398e8e4a6a8f4c7e323d14c8639188028c1b15fc31285190c194c763798818a60f0ae413c52ef8e3a1e9c40152e78afa4b7e28d860ca593169c48a8936a57f044c0ac528f8bce17942c88158a503163430b52758966198a913c7091001486e16086caa4171d1c40c51f5921a24442e949a5894213aa4ccc6a31921264e41b8840929f14644a749918fe24b9a4c6c7eb244d261e010931c8da7193493a45c5a6b61712368c6d30da126163e292de93071fdc95f491f8fea247a4c0c7f923e925ee3f8920a92f319349b849758faa486a4b9c7f9267125a6025932092cf0afc98349658fe24bba4b1c727251d17b616b85ec929f1fbc94044118fe2) (q (ReplayFast.packedGroup 6 0x52e60b694b8ac3f027c05086feac3b19c426454c98a1a5322ab5c2b12ad5586e0fb80c6ac33021404680c3005a131ab0bc1f7290152ce01c94b2ac2b127434384d6ac2705fca225611807e03d4047560f8aae157437f54db91d223e2221c44329b54c2e9858dde86430c5419086feac1b17340a0560b820a0de409240b585ca02d243ac50d10e94c4e11a93130bed582633783aaac0f08fc02693beac0b00cc01784cb011604daa2cc03b02d6012c27e9458ac0704140b8859f2653049c99485f6ac03044c98f55ff853a08fc12b55fd85860aec33b54b782ca040c0fd94b6800f23f4968800709a957ee11a9259024d48a607f9228abf3025c06353d38e4a1ddc9e955f78b9a3a3aafac48108ee3bd2af9d5f31dea124c78455f38912123477855f181464a12a33d4671e7957a637c95e8abdf014c02a9494abdb035c05655ebabaa3b1c784837b1cb157a618795d9061936263538d88abcf0594adfc103027d34de32a8d372b7e12cc69e86a11a7134de35586a31a6e12cc6c955e58ca6195461c8c3d0d4e30eaae9c11d25094ceeae9933b1db1578e1bd946aabc321cc09355df808600fc18755dd81ce576e04a80b0abb3194c32c9492ab7b56f462255d786f63082aead5d51cba0dd472855d586ee0de4765547f87fa51fc20155d385520a8c76255d1807a00ec76752ff847e4bfaa5fc86f297d573e01c803d1cc157361cb9596ab97572c782829f1ddd572e15682a31db5572643f8140a7931d649e455c79cc6173472655c5928e237420955c3921214eaae0c60b1d1556fe32986551b3636566c686a11b2934366898d0f0d463432995c141265617daadec6a1189556ee07092d0ab73194c32a82c30d92022c20255978ca61964acb55b7a44222f2adac55b09d156ce3308eb6ab63059c0a055af91e221faad6c18b080956ae3be87890bd156a62d28c20ab4f1b8c30955a58ca6196415e8274a71f1c2c259938ea28f194c32b84cb2ad2451aad1c8ed1095568628484c8ab3f0d44161875aab3b0ed473855878082561aaccc18b011e0afcacc559b87560cbaaccc2bb0615565e15d8274ab2b1e8c330837eab273abc75483791c9d5646ac78eaf092a3ab2ac7c49709323bc2ac6cf591ebe1734746558b86961d6aac4c4b309a63d2aac3c10d013a4a12ac2c7771005560e22387a7100956060d881ad006950163d79404909f213c2fb557f91fa24b2abec7210ce955ee0bf85dd02b955e60bf85dd2aef141430355758942132aab9c5f7096e23c449655718bc2178c3c7556f912621bc092556d856a0a6292fc17924bd55ae1218270aad31ea4990441986da0b7420c55678cfa0af433a55658e4e0c3aa91c7952a453ea67d4916505ca460aab0c7570ea61bfa117c05300a208ba4cbc1bd132e5582ab1c5230c3555860de91f3083d265e3c68996aabf15fc30a555d896654faaadc02f04e9556621c9434a8831614a20540d8c1a1894a06555784a2550a4c2c64d130955560bd815aaaa70d5c3e4889aaaa305f40af49978c3a14bc4cb549d89ca1f442f242d585a20b54a4e52038f5a480aaa7c33f05d54d2e1f9934aaa9b1f4434b554b86ce1062aa4c73b2535551e3f085a6aa8b251c44e5543a91a0d5c9f75541a66224e2a9fc6632a7b14dca9dc90b12a554e615e8278aa6f1434267553586ae226aa99c139077954c63fa87cf2a5f0d7c3c7552d85921032a95c69f271554a622f9208aa4f131438f867d073a170aa92c26f0e420c22a91c6ab0cc554861b2812d0749547e2c393ecaa3b04d42de54058e425012a8dc15b08da0572a8cc65709e2194c7ac84cb09e63d42a65d4cb098d545e0fb949884a70de4129551582ba544e08b81150f1d544628f874b29d1543e26a890110d5543616b82930e8a0cbaa85c02f042e05ec1488158aa1305fc2ee815aaa0f0db416e841caa0b1a1c13f55038e4219da26dc68704fe136c48088b4aa0322ac13e54ff8cd6151426454b3a9662122a7ec397026d53ee28986c90cfa1b2c38a86c8a9f31ebc33e54f79202220aa68d4d1114153d604694f38116100a009c13f002609f2a78c749063a207aa77d4e5024d53b62918810a9d71d24237881ea9d31c9ca1554e790ae02daa72c8f510ed538e27b884ca9c31f3c40e54df8fa61d1414b8698a9bb1bb437e8308a9b71c94a1a43e38a82152437f43db87c61e041ed543d858650f2a6cc171020617340a154d78b5a16cc3c754cf82ca040c1028127299e0322a6aca5f0c6629faa69c027011d5346455827ea91303b4a4454cf90e22192a66c4a1098e17f464354cb8ac2139aa64c6710995531e08c878ea98b040c09354c3848e09d2a60c66f04e921d633886cc90bb01b4034806f04a622a443a885d297f049400680b0a97701b4034800f002652eaa5ec3cf078a1e3aa5dc0b128a6049aa5cc105024d52de4b494b590f652ce4378126a963182c44354af801a02caa56c06d00de095ca52812aa957095ca54c281294f22ac45054a5915221d2a51c3b5047e0a02a4cc0932931528642b8862a93f0494a2f8140a93b0d9401a549b8126032aa4cc0c92932218a443c109033a050443e8886a933215c0595497813603b406e54958f161df41f05493857209d2a48c7b1026a0e941d4948f857609caa46c35707d20dfa96bc04525ad0056968807110fe24040a1801509a9) (ReplayFast.packedGroup 6 0x107ab94c2c30a0e1b329cdc2d127355c9e41888271b455c960be815aae470b6492b57218216056ab8fc35b032e15fc91293f4ae3b0b5c148824aae171c243cd8664a8ff5c6c168836304c6092c2358317050e5374b8586170ef251fab8dd7132b025c6630c861b0b2a5c5e2978034ae2b0a5412557138b2614b430b571184c6092a543c655150e4a12b87c7890dfd5c361b093c6a46715c4919570bae161e3430b570b8c36185c3bc85930746098cac057098e360b4c18457078e2e206c3b98804ab8b1fc4ae2570585861b32b81c42304a254b4adb934aae03108c38196fd108e54b2b7fc3e9089a462ab7ec2510592553ab7dc2cf0e361bfab7cd1f129be5bde28384e6adeb16349cb54938e4e5594a49830ca70f14643129386930720243768982a5eb15cc97a552d86b210a4a9656bd8f46237446d9331118219943f1837e9b131aac6c456318c9a58c216fc7f905bd001e27a8006a9a70114a6956bb82da5af2066c1f10199588628796208737060c1cd55fb82da57eaa65c50329951bae31a86eaa6fb015c9be565b81c25aeab0dc1092cb556be27a95aeaa53025cb0d551781c2545aa93c63d2a5153ee3d79526a99b0b0ca7d54718a1253328f4c7fb28e1238631b88e0a3bf1e848ef51b1a36247a2b79c7172dbd5b1e0b596c6acef13f4b3b56bf82de5afa982c0532609582e0b7960a816b03a405a561589f65852348c2b70d2158962809624ac1b05acb0655e3853a578aacfc71b2b3d5bc60b68126a9330384a4c550585465412129c2a704a5501e31b940690a7194442942418ca20902428c65110a1127e327849eaddf1c7cac156d181ee5b42b67c17f2d9d5b0e28396c2ad830af4b6054ff8a2253fa347c5070d1d5ab628896acad471424b515435888a50d2a60c2bd298158ae15d962a90eb0af443a56ed85864d7ab0ec50d2c39599e15b9666a8d70a74a3555238e06548aaf4c6e92bd153f60c194fc930b1cd44c25449887a5122a4dc0e1293551a615c9468a8ef05f4a3b54118c7e50424bcc7bf12f125a60b28968aaeb1404aba53d78f5e4f5ab75c7231015321e2808c86894f140c253525b8a02496a925c04324955ba63a580db066d5b9e0f581ef200d5aa61b296a8adcb4a1c94c81ab08395b8e46f88450c254d2e3cc934aadc3063c9e3532982e24ca2a17c34b285d5b7e2238808adbb597c34b56dba4d2104ab6cd21f102d5b5e3e9869ca5e70afc97956d58e8a1a6ab69c4c9005a030ab68c2b905f20d52b52c5110eb25a92b67c5df02b95b364be88cb07755b2e2878606ad9316c42dc878ead8f17340848142aaff55fc2fb40158056030a003c04f0b9a0054003800310fe050ab62c23f04a95b0e34a84e8a9171434a4556c18ce209d2a69c56f0aea534c263547b820a05c4a3d567782ee59daa5dc6f50dfa157a42ed4bb10b95afe1bc812aad7b1694afd56bb8a6a526262ccc590d855ae60f295f8ad6f1b9c37a8308913322a444c562d80da01a4b16568581f25a12914c2c124515ad605580a90dfd5ace3d69686ad630b5c01a56af8472077a9f5c58527d51a3e347855909d15ab63ac921aad570c9437f54d1847e5344aff56a986c600d2b53c2e510b95a9616086ccad47151433984c8ad432184065569f8e7a147c38c86fea7d74ef42df85bd27d617aab4ec70f0a32189429b530582f64c129ddc7f927755a6e3a4846f104149269e392491b5b06bc0d592849ac3145c29b4d5b8cae19543c4877d0bca2da628184e896ab356c5b48b550c5a2dca6adcd611ab618d46d64d618c7618c46b047638fea1d2440c877d0dfd0336071886501990cd638b896e865b0cd437a832c8dcb1d943b186e4ad331dec4025697935e48aab4ac26504955a4e9988668a7530d9c9d456918cae194c265568f81de4e72b46c4d30d461b4aadfc1032b7d53160b294c4ad1705f41e48158ad1324b42fc56878e2a19da6bbc6611aed5a162a380c289b703742a684daa98f139cb1184ea8237046ca63568381265a0a901c6c30e3e480ab41c0e101650bce17986fead0308fc13e567f804600740c2850f011d59f6282808eacf70f3420156798fc217eab3bc7e70bf559d6281855b09cd59ce4808070ace31f842fc566fa5a2225c11a566d81e60372188c89104690c1e18386ef0621063611d818cacd753dc26c56698fa61b22ad7c5a1093a5364ad784b6ac230624b0846918d221cfc36554db89b2536c25b56678d2a0a62ab7d56f0469599644888610199598e0c585130c0d5986011801d0a124c12b2fc4a10a02131ab2ec0950165591e0b681ef2c8d596e0b381e326220502b2cc2c3011d595e2c3861cab7f0594a5a95beacab1bb42af565384225112b28c0932c9f0384064564d8316100ab25c18b24890f461e883d70f1d592628284e6ac8f040cafd43cb843a584a1e1c3cb07861e3ab22c465292d590e15e923aac83161c30c49dd93ba276c047563f8e8e207ab1ec2c3080958ee4188dd4ac73013ca715637803a008c047439980360084047438987320e243c754bf90ae52fab1ac535016558ce25184c8ac6325f44ab868cac5f0b3c362562d80de0b94a5d8255114a229c42c887301620034093562b871209d2b14c2c30d910e6e09b838b07361e3ab13c1ef2b61589625089a509ce588e3a18698ac430af402280f90a8e5874a4580272521)))) (q (q (ReplayFast.packedGroup 6 0x1de43bd9864b0cf163430e586583661074c31c6fd0c39618602180410751617e3d5952eb0bb4884a96572182f25c829c1d38323395b7639c96dca9f31c84a7c521d88d24872b6ec6bb2dba19d23ecc64b11ba236c998897f0fb2198abe0c44f2f81616e3859753283961664a7893930af242429b52e78c664b9ac1fc7f111b260fac2ac7d32665494e2349252a4831fdc39f9240a43f487c96f585391b65142a74d4e908914af639f92bcb0a3068c08e56fb8e7e5bea2c7c5e90bce163c274584f8c9a146cbd5584d8f9a2072c25c7f50e924902c24c64b2f79611e3919434b08b1ddc4025843859260cac20c1b323e543ce0cb90f2b07f601c4be583d889e1032c1dc1a7289d60e62278410ad63148c9e592e10b261654b5886fea27f403c85f81eb227d60de1a59835859e4ad2c19c51b032e113c31a8990b06311041b082d32492258c13196e4b05f1424267582d832e4672a30c10302ca5182c15c44d2e0560a621f93a8aa6b1ef4a9a582786be04c41fc83a4b04b1d0434b542b8e4a4f4ca1553039072059498158238f9a5a6abc6c4c70cf95b8e1648425089e5b8abbdc57d2f195d2602280430cf90b7e32982dea7775d24bbd42dfa7760d842c782df2ef606bc1339378b0431a7ca1f51df8afa477ab18c73509a658c2c0fc59527955eee30c877f0f1a08e4c008469045e5eec1ee571d84ca5c72c0ec2cf285a5ceca4b82430615606e0d99418b03309ec99958178d76537aa19c64d2865484e9098676af331a8c69d54f984de53e4bcc941ab02b189c3118d2caeff5dfc2a558138dee1e3abf8c35b0f3a5fc2c08c11f03ad603e3a18696b01b5aa43c7580b8f3a1fac2bd9564b0135c4cb7c58078dc21db420657f18af65fc2c02c62d269d600e33084b4b00300fc02081d6ae83188cba0495d86c22572bffc7790c3935862598d60affb06f4b9657fb88ca106abfcc4652e615fde31692e6afeb145c4a357f383ee4062bf8c7c913195fbe1f48380afdb1a7ca6f57eba4424acc2138623245d5fa602a80570d3922c613e88b110fd226644c8256afcf1a7cbf157e58c465f7abf1c4ab0cf15f860c797a8afbf18d497357858afa5e12beec5190a755f6e21d8c98afb31cb435387b90d155f5e16b824aafab10dc64c57d383660682be8d31504695f3e38f8674a8c3518409f556f820a05b4ab757cda4b208d2be5c039007a16aabe4c1972ed155963269564af8f22cc41f57c586d25c72be1c5290c355f060cb919d24d25142462c91911895ac616d96b0af7f537c6fd57bd8fe20d6c9a287c924495eee148971aaf7311a48d5498f931e37f44ad8984af6f1ee434457b5889a4fd2966c22b0452034c966544daa765132bd9c27b0d15227e2d38919113d5ec638984230f2e0944259934b12a219a2bd7c1a90c315eb62c6878eaf571cd4949544d8c425132bd4c15704515e9e1b58034af4b0b2421182eb26a64d2ab9bc7972e6d5e8e3718412af431d2c29486feaa4712cca91579f88464d2abcec29707b95e6e3e9829707c15ca6a6f972923e15e66255811f0b555e5e0d49562adb75b6c8ce5795a912075abc9c8db0c261b7c4bf57918d8a5d2abc7cf1524495e36bc3919caf17108cb7f55658f8a25fa81bc0c1206e5592b9bc64d0f725cdab88c3632e215e263a087cb0d315e1e3f88937127a25fc4b586e108295d5628584c6a33b1884baa5059832e2642375c4d30dd6261281bc441047604c481b5055a33a415482c57858a36184aab2c7270dea5594aef826924655df68a98ff7040a4262b88c2d12e215d3e329872127ae5d3cbbe578385ae0a4c1255781837e04340ef56e38afa065c31085192dc647dabbdd4f92ef619dabbfc56d09955df69eb94052ef714342635779806206fabbbcb3b084a2c5aa0dc7af28355dd63de87b91952537c6fe523f8e3248faba8c6212ea150e63de9438aee71f4499957718bea371a847d12321b207ec843508b8e26251a7f7cfef040a423a7f5cfeb2116081489c576f82265a2abb6c4a30a61467682c859f0b4a46728a8cff3212a08148a8500da01a42f40f98fcaa01b07bc0f5900ca0af5b9cbb65055a0aa167482b576da26242241028fe8adcf5b9c85981f31f9140de06081de9f6b407c81b82051f695dae7c88f6d040a3e02bb4c57d0c6a146c30a57678c6a253abb2c1ef2ec707cc7e35761810a020c2015735ae6a31441f48ca4ae6b0fb4b9a575fa2fa3ffcb4581eb2149427e8be81ef213d5d766ff8de90d4637d2badc6ab1bf15d663bf861caeaf232c1de57518f4212ccba897558afa5d529c1c939266224249c157558a32184a89bc621226d5d4e44d894aaea35504334574f89461bfaba6c4a309995d2e15f8402a26f1e8438186ab0afa12cc28c86632a82184a85dc1df01ee4dca805d00b226e07ac85d574984ce00d29d4c46127515d1e25184c6ae471194b915743ae86314c1f48ca6ae8b061409b570f80ae138c01a544782fe056a8d5c7d3288d46a6b8786169e333c6478a889aa15f46ac85785d12349467e3519348a0b346a482c85a1233d5d0e1f983ed18015d062be8612ae7f03fc1aa573d9bba35c43168dc4ae770cbc9718336ae73559c36586748d1b1cd426986eb0d195cde3f7857d12f95cd61f98bfeae67100c1d3573181b608aab97c67d2ace09c2b96c36708c6107ab95c2d908ca) (ReplayFast.packedGroup 6 0x1d6cc3e869f1bfa1fa439a85f131661a22a92c4412a495e3e2be98490f2e1ef41ad87f1075a61fc97796df07fa5e1c310978f113b192c44f84b30e162272bc7c82b0f7a0d6c3f88be307da5e3c9a257879056305c69a982b177151fec24879710561ef41ad8407075a51fc0f08459032e62a4bbd96bd309a20d468e56bd906a3502a3fd47f2d7a4e4ca75978716cd5af697796df2d7a53acc9356bdb0fe53acc89547f8afa20acc8f987f31fe4bbcb6f87f106b61ef4415984928fe10a43cb96bcadbf1c94b6f58ff906a313ac24c831309163c62be86232a4561262b79907323a640420383ad309263fcc885849a41a4bbc223991d320261241b88407075a63fc5b6cb6d08b220d4c784b6d906a2db2c83c56f323a640420383ad309a6454bc39906b22b6474c808407075a6452c93c83516ee60ac58958258f966092c8ed4eb320320c44159901241a4bbc2238835309264742b79922b24b20ac5be982b1631648e4158b871bd62fb422c9702b23b6474c24882b2f2e377c977920d089a373c22398a117b564863a78ef2b23b20acc80856f3239647e41a8e02b23b15f4c24879710561ef41ad920d25de108422396bd889a1b4441a8deb2d7a2fb2c8dc5230e466262c8cc937127a25fc4b586e10825645e2858606b21f4b1cc86c77f272d641641a9904b1ff148cc7f8616b20b15ec3cb8b85089a04f496e990caf0f1e5c3de88350c125e1c3188b849d033a04bde5903830a191ac24c8310ade6414c249903080e0eb4c879915a6421dccc7e5913906a2c7ac87c83518996416a759849b20664142bd879710566124c84c83118a9612690692ef088e3104c248b9ab20720c4c8199050ade611c2bd990908b204f496e990eb22320d46eb590f8f2e20d4c86c7bd06b61fc46fa83ed0c9a642e3b883bcb213611ca7588351709640e418984732056416c829909321620c4617590b905630c49908773106a4b1c6155909a72620ac41a856f189d5e1e5c297871bad6416c239905320f20c441a856f1b7d6416c2393931062640e4159901906a15bc70158ff8efe63f640c9243103963ee04598f2b1f31c74ba458f781b606eac7ac6ed100963ce0418576ab4f192c385897f120e569a41fc8ed107d569e2598536aa471164ad3547f97da2f8ca918bb8a8cb109c211842128ca2ab4555947f185d62ee38d96fb059e4d0c1a593250eb662eca6e549f8206527ac78cdcb17aa6284619552586965492c77c42306fd63b625084c8a86f23649469436b1831eb4abe586984726302ac5c71b282b1cfcac5473d8e7a5052995c16b26554a463d685c30b7e130c948426386120c34131803530d2027430e58eb8b7e170c30184c8a86f50dc30a57f58e1e5fd2c74c4c90b85639e379854ab1431e541ad83eb04a254b421498a111b563963f882c90e0e251ac58c7f33161638e28585c2a7634ec440b521fb19218cc90f58c1835261acb2098c0b1c312ac2e158df8f2a1c2c33258dd8c7a36aac6dc5850bfa4fb2c6cc96b135e237c422857f0c5e205c36d8614b1af17a43e8925ab1ab1cfc19858d38b0a17f42f385e90ee61f4492d85c0b1a317f4323528b8b0a4a2ac67c5850bfa62d2945c5fd2939227644e87e12515633684588dc91af0d2c46b58cb8c9a09fac64c7370c66205ac63c6190c361de48a658c58e6e18e440b58c3859e0cc2c60c1a905f6191c0c281d8b17f0bec0c58646b17b1bb4379875a85f75b2c32342f185e20bec37f58bb857a4bd2c5cc7390d35227e32584b3113d62de0d280d7045562d63e885e8b16713442f3579382f205729d7d7930c624ebc48e55238f2e192ca9153bb8e2a1ebc9dd58b18e9650aac57c7452a996266c4c8802aa8f1e5caa358ad84f61f4435d9332af271ef42fa86310ba9569e1ad87ef032e5564bc995a6aeb314a4bac920ab1571c6c3ad52e9881a4ba4400587d8e7261f2c54c6312f0d629e01593bab14b04dc0448274b1471bcc198581f82c24aa4c0f58a191820dfac4fd70f0d3962762889738b1370afc92658198fa26062a91d7532a4562663bc8616b12f1dcc40d5895856e0cb2c49d51302c1624646c884328621032c3ec71530f94f2e0c793caaa4b0b3ca9255a7ab4e105220dc2d90835623e45e8380883710fc0d3841aa1171fc4164851721154e8e3cb93a2af0f11641ad87f10afa065caac86150dbf1b8c36f922512f5556622c835b032e5e1a92bc43924ae1bbcaac588da6824da2c07c7d3301d622e4a88384a6b34d6433455b786b20b2412884132b6e0e12c32c43f30c95af61ac84292a5a0944b5e55478966551c93a58878fda621ac44c7172869621e32687332a8962163d58806b1071c5c4045881a442252a236c46d29c161fe3d58445100d61f635d875aad631cfc3fb87192d6125962168965274d26860cb862323ee237c4b588451342200436a9740b0f71bd418658798e2a19d2c3bc71b06155c5eb8997170c2d61d60d8852f0c3961ce148973ab0e31c6c18657ab8c9a5eaac37c6a32875508e9109422b0db03bc06e51a589a64692bd3c3692f4d5f8e34f97e30b4d61ae0d481a0b0cf613494d81a930cd61a637e852d0a5e577c01a58678de6619aa37d46f0c816136c2692432535601e38b880292cb4ba44b249258c32186c3bf931c91a30ef44688924a7775d249dd43ff91b2601c1ff5865900e)) (q (ReplayFast.packedGroup 6 0x37c4908987ca0a715e42bf97af1bbd3c3622292ae9e1761fc6d242d584c620ac829871b075a506c1fe83ed10620b3c9a1873f06964c943ad8511285636ec62a85670ade351c89582d51be261f4360912d04764bd216acdbb084636d4418871b0e7e0d2c2b78d470ace1d6c288869f059e4c949a1865b1e16093418581d303a244b435e92f50c0a16f416a8f0ca25b371c6b98dfd09da134c8bc8499225950ae415826310263692829c8351062380c6dd9052a83720c441582630886647c6d2871b08862c3c585939b88820b3c1a5830d06124e6c05d826925ea4a9430293ec85ab1624264426f888204d49eb826f283612fc16a541d820652caa0ac9092d394f1614e94d0a7771c34c3753b58fde613a95ec7f925791fce3f9985ea74b1e84a0e539989f6600a9b2c7f72f4148fe3fb923ea6970394a9453478f82631298ec7a128a949d63f9942aa36b1e8493a51b386d25c528cbc70d2875465628993c4a317091cb154981887e06cc20e877b31ea2602640c77b1901136e15184daa2ef00ecb03512b84c620ac6d28585080e0eb4c8f83ed31b617f462a83fd084644ac22496ff08e244f611c98d0a257108c39f8b0f16161c6c1a5875b0aea36d47868df10d824a4409992f49e1b1c6c39f834b0eb61a7c28882cf0a66196c785824d0616074c0e885bf0b7a56443ba96332df53c2e211934b12a2637a6dac34b0e7e45cc7858f09047662ea409c2631056204c38b896f286a30a422696df25de36d45e5481384c620ac8298dbb255e4bbc2228813106a3c32829c8351b3d09be3908441026a4f5c137830f283612fc05d96a89e1b20ac627982b17d939e6386943b04a24d1a6e8c7190eb536ee2238db78e4a202a6dad7031b2136ae2c285fd27492f46938880331321dcc98e4b6da76a206244fc8d7323e5af42be8621245a2274409c8351bd51f6631397f084c720c4131459986966072131c3ed1b56165c13185992a92227c40987d929d60eb439d88190efe186495481ad30ea4aac22592dd2e2661243cb87bd17a204f45b6864d26ca39e457293bb07f92f4644f881304c61664aa487d90e7620643bf86170a521bf430c818f2556112c3c092dd30921ef41ad8aab1a422ab46ac8dbb2e36519439a864d2f6a237446d9331211623349d18bd1077636d413d96949b57098c44f88130b3255243ec873b10321dfc30c818f2556112c96e94eb0f2e1ef41ad87f113ae27645b38b812e360fb42bd864d28665ef4b6688db162e09eca28971116451f666d583ed29d62dc422c87970f7a2db432692dd1ba11666409889f32220eb4203826330ce14b4a7599048a5b20d46df42639056204c44f8ddf161e2c2cc2487970b2e1ef420383ad323e0fb422682630e2a1664296844907fa1f642388b8d1e1a2db46e392810342071432391292c024dbcb7347d984725ebcb8d86470ef2164c132850f2f1914b64158813323e098c38a889f1bbe11341f68b0f161661242cb87bd06b654945f9934511b623341de87d9171a04f46e39281034214bc29681ad27751f663d797af2e3616542c998a68b3320ac409889f1bbe101c1d6986908e236dc4158813113e377cc348b8d075a101c238991f04c61c5422683ed0f2e1ef41ad87f10f5e54945f99345084a236c791918b236e25fc5b695fd0b32371c20186012369098e4158813089a0fb4c8f98491a8e165c20383ad1be212cc3ec934517e6098c22083fd069660bc8bb9195093211c411c912a84c720ac409889f1bbe101c1d6986904c611c46dbcc5507fa5e2a3ecc82b3092351c38584b3089a0fb4c8f87970f7a0d6c3f888dd11b61f6499888cd0af649d49d183bb1b8e1a7cc0c8dfc84c7204c41598491a8e37c4259864b113e377c22683ed161e2c2c3cb85970f7a101c1d6986908e22e345b68dc725021bb4ba68263236610945f94b6d86b61fc42bd813d3215098e94081a10b1a1bf4296974d035a098c8ca91b3057e12449ee913c9027227cb6f987f10264bbc20383ad29d636dcad38b6c9b6f63f4618c7730efe4e62409c82b282a1c5ca1a83ed075a0ff4c248797080e4bbcb6f880310125e1c3bc842128fe5ebc238977b08b23c3482988130af636dc5e997b11861204e22c882b0f7a0d6c3f8983f12fe232c46d83bd102604f41648bd2a0a7465c2cb928103425d340e491950b4a414abbdc82b324a2c92a3fcc371b9e5ec45ed5415905661fcc7f92ef2dbe235c4c588353245262e0d498c691af20d46ec489d8f2e227244fd47f282a569c2be87970f7a0d6c3f895492ef61884a91978f16ce17d444f8b7b0e2a17d41f6873b0afa1e5c3de835b25ba2e0432697372f7a262c58b88d70fd15e3ea759414aef761243cb87bd1a4262a4a758b46ab4f601ca43c773258d5056c24879710561ef41ad941508b2065cbbd978f1a8d5056415978f171a20acc24978f1a8e1464310823928fe15f43cb87bd06b61fc4ad38df1290e371ca0a8bf3268a237c42297f70ace35caa0ac82b290e371c2fa947f0e2a1e5c3de835b089a0fb42be952518aa108cc1f898b0fd21a7ca0a5487905611341f6947f0afa1e5c3de835b0fe2521c5f9934511b62334a1983bb315a37f2a43d47f0e2a20acc248d470f2e1ef41ad844d2ef6063c1f6857d080e0eb4a928c55084660fc465895713160ef409c82270452521c39f834b1ae6) (q (ReplayFast.packedGroup 6 0x4eaca268b8928b635bc91f8cfd0fda37a432587910ee654cc99891b50d3e537ca1f83c1194a370c66288caaa671eac3ba87771bd233443d88da123f2350c9d5944d1712516c6b785292df62fbc91f8cfd0ef2237421298392a53063c30e43c1a9be50fc9998ca51b8609ec1e0545b8e161fb432587370a2e18fc9498947129626ac8da9411102e1a7c65287bf29be37e2a26c7ab289a516c6b786330c72376cc358dc2a8b7159c6f4544d8f56350c66887b11b421de495a97af1bb51da63f687370a2e251c46e89ab0ed210329d5c7ab247e114467e523f8f561ec4668923f2756606c6ed53ab9b42350c95a863717124e9621b9722a56b1464310870b0966616291fc2d91bd21cfc3d587b11b421ddc3ba969f247e35bc6ed87370a3615f49d251f98f561ec46d082c70dba1b8c8fc8ddb0afa4ad45f782c919fa4e9621b945b242625749d4844b1712063c65286370c2a1f0cb6c52b5888237a43d5834b0e361ec46d091f91bb61b5c1638cd106120c3412680af24824ad46a152418966513498e51f98f56490467e84370f56490467e877b058e47e2920c6e30dae0b1c3d587b11b4237a466887770eea0b245f7871b24825bec1a58d4309664eaca6e830d049a02bc9d28953121614e29d5c7ab059211045f752258ef24812499c7ed06b6489449953618d422dfa97fc7330e5e34f46f99821236937a66f488271bd21eac4168dfe8dd71f143754de99bd24a663b992978e92206293cd881274940de07f85768c1b18c43064de98f5637a278cc627236a4cbc4004de99c0220cc7024d93ae52362a678c7792f5d33463d78cf119a2364c6cac8271bdd364e66887af19e21dcc41992c71bcd33d63938cf49b171dec3b9979c9b1346acabc91f099eb40dcc184cd984c63362679c7790ee64eac40c4cf190623342677c7192579336e4148de899a31ebc3d58cd11be2336ca138c9499b71eac3d787b11b1e37b46688df10ee6098c94b8cea99a31ebc3d5882b1bd933162bd87c106b625f265dcd8b1b361a8c6c94cb19b1236524bbc97724f25f62632c6a70d4237b259accf325de339459a92ff198a4a646778cf1105633d45e8954919b63344632856f19611adead186b6966b3c6459a936119ea18f431f863719a232ec9038cdaa6c33c6459a8bd126c2336aa68c50509d551fe1f683bca8cb03ec1aa5455a8a65312a1dc1330b794bfe97f8cf2a8031444b2c53618c6218d4668933919754bfe19a92fea2f314a4c7b4f1999e64d8478c8cef22f233d4963877310053c66a758f1919e94d86679871725ff33bc94cc83519e133ce679883119e146962c397aea2f320ac6784f19905233c24bac5fd0b0a25d278ac29d25fd004e43e88af00253c4e04980c69b6f142c022805101e24bca6dacb8d10622e2a696c43b242510f621e8db6931f12ac2de496db2121fa4614833531fd227e21f92ae913b03dc1aa47e9913a1fa444f82d5087e303244ec7e9113e0b5441a84210f2e10fc2238cfb17664bbc6768251291a230c2b79331263a32da3f4c831113e10843cb8597075a0ff41f682d50f7a34045858b0f18aa10ec5f9896d323e22746ef917903665f0c6a381a11ae6371c30c85930fd237c4266864b0966094478995428fd317d43cb85970fd21c543bc877f0b2619d4b6e84c72cbe37f428591a48fd31a7c35d898f0fd12276680843b17e610844b683ed113a1f849a48df10e2a15bc6a386210e263c54696489d913a26262b78d46913b1fbc1ab879707da1ef4310889d1e323c546f889131312550c38a85a70fd20934bf34d2d8a321fbc1ab879707da1ef4a9a9543117a24144898989049a0e044c097e30fd126062d0853692db15f42bd8ddf2fa6371a44fc89f106231541ab8b0f16160b54680991f075a0ff41f687bd1932377c9b3857d0ade351c310889d1be21c544c0856712da4f1c6da834b26c2123c248911692db35cc38a8b0b161e32646ef8d470c4215f49b38c5506ae1e5c2cb87bd0ef61e043c6836f2dba37f4b9b9401119624dc8ce97672fee063c5c68dc712da4a64225953293032c2c16a8d01161e32646ef8d470c4214642be93670f2e0fb43de8bf3085e1c4c7839543287209344838937233a063c9db877b0cfa12ac29b489f913e202438b98fe913f34b41ab82d50f7a227c40486ef0e2e2604a0dc83519f5227e44f88090e2e235a44fc5330fde1fec4048717113d34b63cb82d50f7a506c906922d196e296452e8d3519325b7c3258d2d17721fbc2be942b885e555aa0dc2d5181a4ab460b53cf887262129cdd84113014a6611c81a7044e17a4b2285fd0c0204dc0ea521385b2069cbfd52118e325cac3c59299257945e60d996b0a25b06ccbe1512b831e2572829c437026a1ec49ed4f0b85b24f3a6d5c57f0c5a4b7a001d32b0006213a409c62d28191f7e38a987d0d76484a368c71b27350b56415835b0fe2101c3de83ad106211341f682d50da20ff4a158813161631545f9844908461e64c50952d2dfe3c1c6f888db08e225fc3d688c10472414c1c091731b8e047c6d590ba8da30b541f6844d106220ac1ad82630f7a0dc478587b11e1a647c5f998db084a4d146e388dd11b622ec4ad88cd077a0eec09e8b8d20a6159c6b9827b1b8e1b443ca87df1be21c544c28dfd0d7619d464396d48da30b243f8897f0da250cc3258dfd278a) (ReplayFast.packedGroup 6 0x5a5a2ead351170604f440f8dd50afe15343e387c308be18dcb038615127224dc49e88451212244444789ad0baa1764a93881702ea038c36787330ac234f427a892b09ae23dc473892710ca17eca4d86210a7524ae27a8011093a032c29b88650c4224ac2fd5607903e375428c8e018ac234f23e3ce010f8e4b3c67b53f586ae1e941f496cc8f8f38043e39427193d1f1e9a88b83089e3804b2c8dff084e4d445c1881f1baa065c9fa88df108a236c1ad83ad080e1fbc96e984d1be61f1c6de864d30165c7c3068d9b0f3634f46f3871f2c0d59661ad83ad26a22e0c227881f1baa065c20392dd31fa61343e387731b7a4c842bf8631027a34f4a1b85191116232c30a820b077a24f4244896b27e94d46b4f92792d2a33dc9a88423084a59629a8d69519ee11449a8987f2dbe312ca968beaa6a3236c46088dd11765a5467b987f25de5b7c6258de717d60d643d182c904a24d449b45695ad2a5a7ea758e00ad2b49e420dc4650835207e40f8b8303525e5c11c986b2c825f0c32382fb0a1e63ca93cc8271bfd207e93c8dff103e209c7005279903e38044b892ef318e646c6cd8de7031e34f438596df036661fc5f58cf71896094422e927928a159665f58443189547be1ee821f07c1207eb2c85291ad21bcc40c93ad103e4b743bf87cf1b7a37cc8f78619193e134c2378b8325525a3e31d968d827a4332b2cc6170efe4a5a9c2d2a32e75154e28d8dab270a154ab15c0af30211056317857f31b250dc20a89a70dba205ab03c7ad098a62749c555fd8a0613aaabcc3590f3e4ba2abac7c10c7a205a4c2c69f130933463e28cd0aa8706443fb86f70a5e6032a99c7f730261872a2dc7bf102d4eae24b83bca7071dfc40c52e5852a5b5a964c57d25914a6631a8610a4ef02f42a5476d8dca63223aec76b0eba1d943b6898ca47b195432986c8a44b1c3c31297dca37326749989196a2e31c2c3cd862510011006161840086db0af413942dd86da0b7420f45218a4233ba82fc19107520e9415d93dc9e2b12fc2e14cd18e6a49da586c09d00692c263fb97ac9313117431f8816930306440218041074d242e0c8807f0086010403e97328f6310e491647afa0be16948dc47ab906a33e2283c7352d190f061e08c84893f32841318cf88783098c66b439f809a3c521cac57f032e18521aec35d0c29064694c819086bb24f4447820e83231ec497287ab03220a36b938da483230f0441881908327141c2744191a5ca1eac0c88d73032648946ef4193a5ca1eac4858b8d051a33441ae8d47236a252c959919d305a26040c9435d8f564b940c88d730782158cc8f4193831e065c4ae8d0083231eac97293831c0633441e081911bbe242c5c6863528b626220c8c7ab25ca4e0c701856f0f564b949c18e0312160a341e08cd10f5e1ddc3ba8d470e1646d425985171296254c9d58d0104c61cfc6548191058e0b245f996fb0696562c2b9936f06620a2c14b86c883231eac9728ca90fe248842a68b0b161e1ebc3d8877b0ee65eac6fe91f12aea06441ca839f2f365f14abc9808832332a46fe91f109a20a5c5c68b09161a06445f9834b285e525c91e4191889e10949e8840d22e2064c0c8876f06ba127cbe38284a85f1c6ca175383906a0f024c0c2d91a01242e1e088310ef25ebc14692e519a21eac3c88ddf0afa4e0c6a3870b236a14643108953271e242c48c898123f14e0e2b792e507821eacaa1991e851b0f04418828ca66734041318ca8851b334497287ab07821aac701856f1a8e1ec43b9869f0d4637f49998da50ef24e0c66887b125ca1eac6d2856f1a8e1c2c2b38d731ac2241c4668915128a1dcc999827b16162c3c1e09775051a537c97a8ca907da551c3d892e50f5636943bc87730ede15ec1df8dc7027254ca9c1c6211bbe4e0c6808263052e32a2ad1c2132d1d55e6a6f86bd23e2141c14b8739029e0554047989f069e034416d8330aa8720c41e051d1902a47426c4c4691b1154ce30085e8aa5354a45ac862f16ad54a631b863d1ae9521e17780e905d5516e4a791df12721f8499891b4a7571de49c1c1b330c62572972c82b078137a64148d9c99eb18d49a743c18782209c97293ab16062c1c67f8cf52faa377267ad2e5275633fc5838b030f62368c66883c10e1237a43c8862328b62004210843317e21c6c169970d19ea063c6a285192705516e9d592e519fe4e944ca92b3275637a41e087b11b462e2cbf285671ae14b969d58cd107821c246f487b10f22109c972945b1b4637743118801133a266c48489150afa15bc6a28519096647e44c085a6a8b7209c1e052e58782209c6f493ab25ca51362b78d44a5cb1ec49d58da30782109c66887090f22189c2598801133a242497286e30a6d4b963c88cd10f624eac6d183c10e12109c78c8627100226744ca92210d3e1fac325877925ca329ca6f8dfb240a35c439a97f4a757521c6f4534fa69e188c93152b58ade34a291fc7c931510f066f487ab0782521c70251f98afa12cc31085aa998b1de43b985ee87830f042b78de887831eac8fc87b11b4233446a193ab289a2e24a2d8d6f078218dc31e8ddb240e370a1e0c7ab19a21ec46d091f91a864eaca268b8928b635bc91f8cfd1bd21de43bb8775256a376c29496fb17de0f046fc87bf0e66205c4d388d92a524f421e0c7ab19a21ec46d091f91a86))))) (q (q (q (ReplayFast.packedGroup 6 0x28ac128924917e12bbe330824d24f22bac9b586a30caa49dc97f95ef1bce1bdc3c586530dd2195c3bb8cff084e2bbc1a58449074e074c09a8dd5254e5dfcc0a84cd1e9d2bbe126865525fe1be43c586530dd21ddc1d18f0914560944aea8bf102162bbc187536b8d3e379c9a8c6f10dd21d6a97fcae90d462c0a970d7991a892bae34f8de70de21ba43ad82bf24f2379c3be87890ca6195432b92ff15d628cc3e38dfb0ace4bd42b9856f09d235c41fc818b02fa13246a292e10bd65c9cac48dc4a5ff194c97bc655146637ba575caeb0d462c1a970c7890eee4b640c581830b7d4a9e6cc86a31b4549e632986551be237f43518e04a4ef1df43c583df062e5252928d5b31d5148ae0e681c126ed480637c86e923870d2c18551bb8dd261128bbcdf104a22fca8a6cb552a3239a478e8ed71e023bb4714816f01d245da895c6f70dd249da6eac6590cae3752830c6e92b0938061ac842b06fd37fe72a85a11df137ce374877703a220126f4c087010a1b1a0c9c6550cae064a6f3c6e90eee200c4d44dd5ab024b826dec50b2d21366e3be878b063a0c641ee4d69abe63acc75784871d5934f6329865905ee33de15c8272993f10dc1d14c4b84a22fb2624c3590f460b24128936926a60dfa5f5c00d2de12e0e318940c95df02ec9424aed822657c251bce3903e63ab246cc65311b128d6288923c946728cc4188dfc94671a8c4188df0945f16142fe92a69457314c62086a31891289e4198d9e944b1bbc37a875a935326a4c8f8e04935320cca0f497b8f8e2c2a4aecd9f1b461aac6c8493d9bd23682495c73f26d523662c287ad2429223e28792f6903f140c047480f834e5cb23e3c83116051b4e415882715f917562c292a687270e4c1fd450780a2015c3698a3b0a0e289c2b38a37105229043a3920b0abe1dcc8a645078da6141c40b87c70baa28ca3e3c6d30a0e205c99085fd145628ec40787c6902f1dcc3bc8610901f18cc5209549106a28da3e3ca250da617c48ef92ef1469141e3698075004a009c03b8079145e181c3e383352ad225c44b792ef14661c9451a84c90d9a141c13991ea8f8f18e43168a4117a228ca3d8d8070aed1d0637396548da728f44188a3a8d3701d403c86068a0f28ec03a805700aa01dc03c85f1145e15fc30386d3147a4bbc19a896f146a1b3437385070d362cd2369c57f0c4a28944118a410dca2cd426987350a0e1b4ca958a348dcb1d043e597e88db757f4c7b41b7ae2606dcb8c46d98086590a367c5052af6177401884e68c23014c02b85ee8bf74e8406445d5a29a4a022aac831041d117e28192510aee155437f443d876a0a0220ac10b28110ef602b967c86bb46ec83085a12385083e10783bd19ed083e2ea8dff30fe312c3e393511706115c40f8dd506ba366c2be8637032e0d64a2888df12d6211430a86e30daa083a1aec7c726a22e0c40f8dd506ba312c20a8cf7032e1174c6d8dbd0f82636449a93d1084e2fac6dd8dfe882b0d7462585d5279e37fa1aec35d0f8e4d445c183bd19ee11741ac84151bfe36ec5f582c92a5a25ac107870112dd10561ac87c726a22e0c22e881f1baa18dc21593f3126a237c4b587fd108a083c36e86e311c21d9c30a420f935e1f1c9a88b8308ba083c64f881f1baa18dc21e8817082a63243998dbd1ad24ac46f9443d841e327c3e3881f1baa203c3df87c10dca37cc6de851b256235a21dec20f193e4ea41de87c686bb207c6ea935117061f1c0cb8cf7077a4d445c1881f1baa065c67b818f041e327c1b387c7083a1bbc4059278841f207c6ea935117061f1c31b845f0f86083c6b494110a3626a44d388cd251a0d7467b85fb087a36f42bf813d0c2a063ca0c9443189517ee1ae8cf70f8e4d445c1820f1ad250444d3928d0e6e1f0c22f881f1baa18dcbf29769276237fc0c78d3d0e4610fcb4c93b6887b0d7467b87c726a22e0c1078d69282226ac9988d9b0b0a17f42ea8dff0f5216ec21e84ab17d617ec625843f101648b43808de70f4648022fdc5d51bfe0d749e78cf68bab209c3e3435d8f8e4d445c1820f1ad250444d388d9251a1cdc3e1845f103e37540cb835b2f92238420a897b1b3636f41648610841f1f1c3e193511706117c40f8dd50c6e083c6de835d0baa33dca03835b0bf637cc399922b11c2269c46c943712f615f41648d9b0c232facc6d8dbb189610ac6ff45fba6a22e0c40f8dd50ac24a2c69e982d1b3517561078dbd0f8e1f0c9a88b8308be207c6ea86370fde1d2c2ea8939108a4cc44d688170db21ccc6f98561251613943e8869d1b3609ec2be92ff27ea379c4138c4b0f6237fa2eac20f1b7a207c6ea935117061f1c31b85d51be615849458d3d129e366a2eac7c70e6638049a88b830f8e117c1078dbd06ba207c6ea86370f860eb428c93b10c22366c31298db1bfe312c1fe843f087a0fa48c8842f17d50d7640f8dd526a22e0c0cb8cf7075a1f1c16c912b18960fa41ae83bd887e49e21aed3511706207c6ea819719ee0b648958c4b031e0ff43a587c70c6e2bbc57693b72a0e46441b7842f0862149c5f592751bfd083e3e387c326a22e0c22f881f1baa18dc3f7857f027a083c0c7819719ee0b644ae8c4b06ae0fa41de88cb119a26a440b88270db237fc4be843f0f22201a107d351170604f440f8dd50afe1f1c22f86370baa083c1ae888f0db6) (ReplayFast.packedGroup 6 0xd2c4d44d6987261e2c3bb83a50df236b420e8d69084e50449ff942f1d0720cc67d4d698f161be46d6841d032619543bb8393074648d43788e831a024f4c1878d6906620cbc10d84709d0736b43bb86e9084a20141c9878b13021ddca909285032619541d19235074a1bdc37c86e917e602ec9bb830d2bda0c7420a8f0f1dc60ed474154f3ab3a3aaa6d6c3930f1626043bb83a5021a4a140c98655074648d405181930de21be46d694f2abe31054a7a55ef87d256e61288ec6aa57086cac854f59cfe0ed47705333a6663692a33c82f1b450e4ea3381930ca6195c1c994f5135215bcadc808b099153d61c99147032653d2a0fceb91d561a1c7614de789f613f47a64aeb9d9e57fc772439395d6064c6f3952b03060e4a6f3cde728ce1bc4374941eabab195432c956caa57064c37483fd286a19540c9865928ce1ba46f386f10eb60afc14c8aeb1a7a53d4a9586530cae57bcaea8a331bde37ec2b395f1193e1a1cb03c4e91e9557ce7a586611da157bea3386e91bce1bc43ad81932a5657bc0c5974aabdf1e243bb85c12bdd57c63308ed30b42394272ece211c4a16847054aebabaa54ac6f3946703261bc43c486530dd219543bb875b100a15bc15f8aeb2e964f740c185c12bde28cc6f784b31d6e124472e55ef8ca619549538d90abab379ca338193031656e637886e92e961d6aad9c1b92e555626665958598fa0b546d1552ba8ce1ba46f386f10eb60afc0c9964d28ce1ba46f386f10eb60afc0c994f51ea61e2432a86570eee3d842018567030605f42748e6b0b823a3cad58f5b0b4217346be5527857e5cfa928d2511d85546624784911d5906e60da81b9250953ce0d28471066d3c7637c878b0dd210740e38f1c9cbb3cc479485a11cb9520e5138da49bff37fc77e4c4b9bd6312c627514d8df21e2c8a6546d889a28fa9e4c6530caa14449e454678caa194c161819329e61b22a0cd197280f6204a96535b8a2633da97bc6f10dd21d6c8bb959099ef0b0491e4aeb8ca619549708d34861f194c32c8cf68327418497b935b161e0c3c0c98aeb1bce1bc432986e90cb21d6c15f946923860fe40c18c552812519a9adc30f03262bac6f3935b0ca61954a0c82c32b721b24a03948300f2144c9ff8f311e5220c409a8da30b3a3cd2a0cc6f10dd25064a0fc2bf0eb550660c186f90f16520c2028f3d084e4ffc52081c708394ffe01f86f90f16561c20e9411017604b4942535ba6b614249ad8de70f121ddcb4893ff0b7d501e32986550586501aa04c2fd0396513c224535ba5ee2bac7a98e6b0f121ddc2e18f650b4a5c9a924c6f10dee1e2c3748c0d141a49245cd52f7832645de1618a34861f1964329819325ee45dc1fb830f04e60e44a178de6861f064c97b917707ee2bac187935b290628d4a04541790623512a08c42708662ecaa04ce2b1db23cf41748bf3084e2eca9adc19325ee45dc1fc83f71bce4d6c3be87890ca6195c3bb91c30ade1914c75861105f54ffe32986570a1615bc264535ba5ee45dc9ff935aa80f143436453ff8f124fb49d0c5092d214d6e3c492f722ee4ffc0c983f907ee2bac6f38a351cd63d847a985a1152a470e4bd92f4861f4bdc8bb86f90dd21104187517783262bac6f386f90dd2565cadc91c3089245dc5c78f3ca5ef379c3be878b08c2513c9ad92f71b5a4d569a189f0a5ef1df43c5846126b6513c0c98de70df2194ca0b81b31b5a15bcacb8a0b16162b5c5628a5904a24d52900ce111d5a0b947544f1d861e27cc4f88dac93c720c45f841938326278cac84d9b8f121be43c586e90cb2195c18581d30176072ca3649e38326278c6cd8eaf09163aca6cdc4912741278e6f3834b25ee57bc3c5877713c611244c083a7039204b40e98d9b26ed3c6678e84971d7d278e21095ef15d6379c3c486f90ca61ddc230944f282e07246d6856f008a2c2c5058ad714b2170c3cf87091e322a420c9d2f71bce064c1a589e324020714a2752018f161ddc22481cf074d278e6f3819313c60d2c18b92f70df21e2c3bb83a32a9645dc5c78f0908fe3c928bbc65317e63154680842522ee3b2a4f1c77725ee1e2c6f381930efa0f74af7927702f60d3490083a306964ea44f192f4a7eb2e3c9f9cbf3084a3402900c78b0eee07440e783a708c2480422441939bce1df437b87890f16064c9fa93f307c2086432285670c2e356c5aa8f391e02121c78e49e39616282c4f1934ca29b36b420e4193a5ee57bc6f383ad0efa1bc43c4878b0dd21ddc3ad851127ea4fcc1f08219247a19142b381d1039e01fc14d8dd50b7e356c0c9914ca7eb1df43c583dd27e71bc432986e90caa1d6c28882b70d914f3e7788ec705ca386297bcde70ca6196497b82b9069609ca94cc51b25314e8624b8f08a5ef379c9a882bd146949e607c808e9dab151c2644ec58caa195c2ee84ea8d6f1a1c35b4c9f9d8a19847724aeb8ca64bdc329865515d628cc6fd4aef8b6a36f2575caeb26d649dc32a92ff2bde379c3c5877715de576469e82b9074a05e497a4aef95de195493c8aeb0f16194c3bb8c9f07463b2c2188a2a993f2bbc93c8aeb26d6195497f95ef1bce1bdc3c586530dd2195c3bb8c9f069611241d3813503a64a9cbbf8ed51baa605264fcaeb0caa4bfcaf78dad289d2bbe57586a32bde1e2c3bb824d15de327c32a92ff0de21bdc3c586530dd2)) (q (ReplayFast.packedGroup 6 0x3d2a40fd27f040a3d42352c2bf0caa196414c8317079a0c641d68f3f1d0a390410195e688e70134151884887eb01340258ee5079a3a121bac11f1e52124475b818725b21e2c32986550eee0ea4361834b061d0016150804d0ca6196423980410d4a228478e922b092e3adc07d818106ea207c1fa8e8511a6235443c88ab04fa001411f92d11d9e0ae4a348e2101c23904028952b111e023c74e8f4d0a065b1c7a5481f88e605e402988a124563c7402082a101f60dd41fa922911a63d4c455827d050608fc3438ecf1e960ae440f522b82e605a475b8e850216014c3be86f11ea2206409888151e7e0c7466d4ec7809a3b3cae8823f277d2286352847300820a8402686f70df2194c32c83ad076a0ebc7428f3f00a6042c20a928511420784111821f015a3adc7208e9d28d205cc76395f92ba24fea352c3e704f6194c32a8f1d24563a14a4a83b5264a3d4c64986a519354c962788cf6a45713c45758cf71ea53b1e071927e88e711cc24b8eb695d713c46f384f71d8a3d2a239c3e71de23b1c1da8e851cc23b3c1bc823f02de573c150827b009a228400e8023020205ec092886d10e622ac453827f15d611cc96892290d4a3d4a778c78b0eee34f41d295d89d8f39840b795cf054209ec0268ecf047e0de413e88ad1156228c4698aeb07ea11cc76388410d5e3d4a1bac3712bb23b3c1bc83749d8f33dc28987e51e9917e60e0810b1de111ce150806900ca48ac767823f092a3be424b84731d6e22ac763827d1d0a0eb41d783ed114205ec79f810b022608647308e9d02be171cb058877120617e48e1c6451e9911ce24b8eb708e639040708e210916495a450c3ad076a0ebc7428f3f02f608640ac437586ea39840e78f2888e7125c75b88a12386234c9158ecf00ca0a8418e8f3f075e11cc1fa8f2906f2073c73051c3a456470a93fc31d1c8148ae9158ef901d603a42438eb71c42495e0e88f28a45734f42458f28a3870fcc767946b067a3be478ec6532d4a1f8c7a94dad889636b2784c0930caa195cb27854d0a9e2da47a54ef180a64dda763c2a1076a09f273dc1a5250938e67a88dad9042366e40a81309ad3038c0758e3899b701049154a33904e336c6f6496d8d461a8410743938e9e083a0dcd3cf03c6079471741939cee042c72a41318372064c763813108961bc437c8a33066e366c6b4896d07261e2c2298b3d13b62c9420f83e915da39ec1db8edc9b371bc437c8d9a946704c422586f10df228cc6cdc05100aa0cda519c13112da36b4a36844b1ad206e41c981930de21be432a844d181a340421883e91e1228cc9ff832f06663bc491a84811b36085c7574dad8262112c37c878b24fd35a60dc81310896064c37886f90caa35a491a832f1b5a0c3a6b4c1b9032635a4763cf1d269a4c926b4c3930f161ddc1d3898112da04c422586f10df20cbc19b80512a5625cc096928501ae2cf6229844d167906e6098896d037211346b441b9a7a625b4098844b07261e2c329865924ae09dc22981b92b3a3c945924d69826211fc4b6813108960e4c0c986f10df2114c2428483167a3abc778934d066e3b7410b83b71cf528ce5d9865319da0e4c32c82772b7230320dcc6f90f1604c4225841f12da0e4c2298a332bde27cc58c89f1037128ce3298ad71e4a2df24b6c193146625b46544a33832628cc3298c9707261ba43bb93d3174a0c3c4028d691d8e09442228c009ad311fc0984a338262112c0c986f10df21ba43bb832f1e3a200c99249e39e12125477a41318262064c4f190611951278e0c9813112db20c4653413192da41844f189a91ad234f41c9878b0eee0d2c1a68449074e04c43ac8a33160e470a4b6d06113c626a46b48d3d0726194c9b594f314660d2c5f895ef12d928ce1c986530caa28cc1f68f1ea9e737c44188deea6d7278c830875913514d3632a865905660a62792d5b300aa3c9297dd4f31d5d3c9637886f908ca4becad949e3a0c20e4c0c986f10df24daca7a89e308e24d3479249e39ad2278c4b6c43712da314aad9c78b2b6556764c08a0aa79f39c40fb8e32a69b064c78e932493c741846b483930ca619641b8934d13c637c4680843b04ee57bc5f949e3a0c2278c992c6f10dd21d6c4d449e386e235a41c981930d3e5694992843b2e86278cac881d1279d4c961b890611ad211241f49324aa57010432c86570146043401a54f58de21be41978f1d1e914d36203837126994c9637c86f1264a0e4c0c986e91e1e3c7c23895a51e3a0c2c198803f0446366a9a6c39303265d0cac88f0f047211c2924c2c925d13c96a9583309e3b195432c82b7053135a66b48f2507263c2478e924929ea4d348a654f583260e4ca7a8f091e3a282c8a654f58f161be420e8f091e3a19543bb898107460e940dc92352be149269248e7f07263c240c984710432125c7595249a4920e4c78481930f16194c32a86590eee0ed47708299246a0adc1d18a2b1e7949261c983e91e113c76029805529e935a61c986530dd235a4924802300ea4d7450695eb026e202c587843508563c7452052499ad249249e9959d14162e6c212914d18195676217842313e245345d95249a4922c2c62a8423229a3402924c4310866109c5059248a82339d474786871d0d35a60c986550eee0e4c3c583a3246a1bc437c86530cb235a403b805104e60cc49ffd3d31b5b) (q (ReplayFast.packedGroup 6 0x19063c486f7031e18744508e411bce3d3c3be86f10dd2195432b87771ea2182c5ca8eb70a1e206440181310c8215342a796068c83038c0ff86f10dee520443588e30c82171c41383750abe4bc2450c7890dee01440028e612a56187474e8de71e9e1df437886e90eee191475b881910063d44098860b03d2205479f88a11d0a088c5b8882316dd22866f386451d6e01440028e612a563a747a880f30a1e0104450961b01d63be497988d49bcf2e543234dad8c4a2d62695c6210c4e2dc25cac0051cc21bdc3c481cd0382073c30e8e9d23762e525eccd2b196a065c5a34b959c423ca41868f4f0efa1bc47a888190c161ffc0988bd9105a50bc6eb4b9381ce586a5c8c77d0f12014c02b85ea961b0144a094aeb966a33542698cbc93c3042c94249df82ce08d21fac0512a550dd632a86572bf90c3617082e905ce3b3c1878ef884eb196432b803f161900161ba811f0f161ddc00283a71de22bac77c4005800a36b475b400586ea3c4413a80051dca0c5c1fa8f3e84eb2784767830d1d3a04141ba8f1102de09d4092887310b63be44ef8e2110c70b9443149df9df20dd478881d113bd2bae24a8f1093c30c3474e810506ea3c440b78275024a21cc42d811f0ca6196477882771df20b844318e210602277e2438f2890c7025407480b084eb0c3474e83751e22218c0b7811f00721df43c4878b0f06194c32a86590cae1ddc1bc83771d9e3ca40218ef104ea56949ae827707560c0477c808d1ea60b847728e2101d20134aed8859109a58e45758f4b2b6a4dea186c3751e2236b475b830d06ee0714794430d86ea047c37b87890f161ba432c86570eee38e4710830d1d9e0e9c6f38f292bd20ba44f089df2b023d3c2e1854b172a2e4c3108b90861b36b475b8e3906ea047c37c86530dd219647788ec704ee07141864ec786ea1e2c08f8777074a379e6d68de69c7336b40e18eb69b5b0dd446ac4971e21218e329865505360abc1558f531df21d6428886c6903f1c2ca9f46b98a9a1352352c2ad2c710dd61ba86a51d6e126477c46a586ea3be478e88d487eb1df43788dad1ea10dd646a837510de194c32c83f51c4200fc04e946903963b3c794837b03863adc0b681250202040c94280531d090fd646a837510ae38e44318e41012602c4170830f1d9e0ba47948de71c720dd442b88631c82024c05882e1061e3b3c9e48f5305521ae41fa886f00721bc437c816d024a040c7428aeb109a4b44432887f1e261a9440f833690c738e435c93c91ea623541ba886f00a2218c0518ecf05523d3475b816d024a040408192851d0a01f410e8aeb02b20c641d68ec71dc93d363c58777030e48e496c4e398d7203fc46a837510de1df43c4806501ce03840928eb71c82040408181870426028c74280dd02b619142ad85e48d7323541b895971d9e0dec79486b901ce379e0e28eb68d730dd442b877d0de21ae405880931c823d4440c8131102a4cf235cc3712b2e3b3c9e48f5305520fd401c82e104a2549c3a68e3902c6062c7a68de70fc21ae271cc37125b1235646a922b1d6e0dd474e810510de470c09248d586ea215c74e8e391c42235492b8ef8a38705c48e148d581d22354aed5257a4563adc1b8818725b148ae74e8e391c4204141ba886f10ae05b4aee9325024a0b84794837107fa513c83084489c733a749158e3887eb01341fa95d51dc948ae9158ef924fe495c992c10506ea21bc092837106f6565c767527f830e03e401f8375114605c40b28f4d1d0a143c92293051dca0aec76781d11e520b8caf1522b807e04141ba886f057e48ac092817102ca3d34742850f260948ae32c865328d23b3c1bd92569c733a74082837510de3adc0b6812506e2565c767837b1e5238e477c83fd20c2502271cc4991d6d2356329865905c20b94a478ece903f078440f81e51d0a5dbc74e48d386f60492431c051057e0dd442b86530cb2010cacb827328d20dc41708e21297e576c0b28e9d15da3a121bac87b06ea57541e683c7075a3a1471c8f3e86eb218c710887b11aa48ac7428ee5115a23e41ba850f0a0614447a68f4b1ea6173400bd5050d0e005c26c4375807e3b9446a8e8502ca0dd401c804d10f648ac4248103023e1df43c4878b0f0619543bb88d31e9a56ac9be8f4b29b258341db8f3f103e3be407580e51d6e3904028809b0386574a469cee511aa3a140b283750072013443d922b1092234c081816512d2050c1db8f3f103e3be407586451d6d48ae74286550cae13c48bb8f5309ee3d2c27484eb0ab6171c7a88e41040a25a2431c8d51d0a059408188631df221ec91588d3028148ae7a881fb03de3a7475b8f1d838a123c794486391aa3a144318f1d1c8203847898203103e3cfa78ed33d1dca2354742887b076e38e6af382071ea1235646a8e391df1235637886f906720cc407988d502fa48ac79f86f90de20ce4198822302be056401493251dca0a7c02680390ca6195493f8eb702da21242788f1ca4ff05f446a922b1e7e1be437883390662088c0ac802901ba057c3be927ea64b1df406f80eb01ba3adc93fc55b0c8a4a3a915ce390de21be4225832e9c730afc0be840311ab1df437888d5079238e479f4375853a0a7c1518ecf1df23d4c69e83749e3b2bacb148f5291ab0eb443d8e8502ca040c0a188d39ea222862e386550cae172c2e88f4d29a2) (ReplayFast.packedGroup 6 0x38e47aa8cf706da1e2c3bb800901ce038c7158e091b6e3bc41d38e191c260de42b78628801300147428dbd0b2e00247a78aef1c7214cc42f89410c561df437888191c410c3e0028e8515de3adc71c4009800a3a145778e391eaa1954753914700123a2471140099d4e451c187836d02da0014742850b15de38e467b85331b7a165c0228f5f2d0602cc0488009001a52cc8dd96471886014c762928502263a7a621c65518863a7471751bb800a392432a8e9d1eb13a9e0028e850a162bbc71c8f5519ee14cc6de859706da01147158f5f2d063a9c725805115da3d9cb238e8ea28f013c1b6816d007200147428aef1c723d5407f85331b7a165c285804509ee0c3c7728849296621bc006812b01660dc470695d900a6384c97996bf1c310c3e0028e851eaa03fc2858045055e0aa4151830f1c32592c70a430f800a3a142858aef1c7233dc299836d2d065094170830f26760c6471a4f4f800a3a142858aef1c723d5467b85331b7a165c1b68e671c4e3d948a3816d01ce3d5c02784f71e9e5a0c05994251c8e0034170831929660c3c99d4f4f800a3a142858aef1eaa33dc7b291471eae13dc1b68e2701ce399c0b680391b7a165c42c885710e258e44498473298a0abc11a8e8b1e9e3c5a8a3c0051d0a3d547138aef1c7214cc285865524b63a74762854d1c8e3d8c745820529313d7e07394b928a659727aac8e300093d4e27b92d09ea3194c32c95cb28d24cea7a7ce61267634f477084771dc6078418b976f1d2a079418e8e369e9b0b0c96b4f4b8de21be432a8659056a0a6492283c701fe4bf2794c59f2652580c08082751d4d3c7632986550d561a9c56649e180a62782788d58f06d93b1e2498e188bf3078c2fc4ec381d6039c70b4eb58b9a213a720ce411ead3abe0f297d12d713aae7b095f71eb5310e74784f71d0d234e04d80a303b918a632a95e51d8e25b43558c428bf3042499543939d6a3aa418c8eab047e040472787890f1639c408e83b703965404759886d11a50db62fc80050f12194c32b87771e2238cc028850911c603ccb4884c91c22165c299836d1d863ca478e82e107263aec2df83f52b9a3a4475780950c5259da1c9cf1d1d86011437886f90dd22bbcacc8eaf1de21f8c756875b07253c7676186f10ca61ba432c8273061e0aec756875b1d5e1d3c78e4f2986da3b0c32986570a12132407988e300a201143c587771d523ca45778f4b240236dc7579593074e1f8c76381d70ac639ec9ce4f4b95de393c3298657099214ccb4885971c2201147a5887310b6229c05c80b701d2003c75682531b6e3aba7a5ce4f00a253147388aed03ad3ca61b68ec30ca6195c28484c90a665a442cb88e31c2203cc02880450f1219543bb8ebb0b7e1f841fa8e910ac215bc04a925b041e4fb4099874f1d8e023c75682b3057e507c7578de12cee0944314d4e712510db64718e110ca6195c28484c90a665a442cb8ebd0f121ddc67b8ead01d20db479485bf07ea3a44aed885f128218a43058ebe9e7f0b0c9264f2991c6142467b836d1c223ab407486530cae132429996910b2e2bbc8bb8e4f1d5e05bc05c885910e204ac1b895a52b250db6329865905c20db49004f1d8fc6083a788c6451d093a762ad925a9d0b001432986571d3a3a1277cc82d041d3b1e32a95bd2bc93a16002877d0de21e2432986570a1213248a385610ade4e5c6ad88190262194c32a8a33104e4bc47af8f670fc225b46fc45f9800a3a1476393a10f121ddc2fc8ef89e13116c0984cdb9c46153c71445f9800a238c06280450bf2001457786550a9a496c3c4877d0bd6194c32b850909920314450856f19b62a8c41a8aa89d8f19542a6925b1d72153c75f4e85800a194c32a86571d0a3b1c75c925b0a0215842644ec7800a194c32b850911c65a4426485331d8e388c2cb80c50f121ddc7848e8700a6336c77c4f09ad0621644389517298a3a7c0e08e629d8f194c32b850909923ade32a8e898ac2496a73dc1a31cf53a160028e891d8e3adc32986570a123a142644ecf90c2526a75bc5092d22238c7158ecf1c2e3adc78481c11c153c263c48777023e3be632285be9dcb0594a0e4eb781ca1424b48859711c601147078ee51c1a07dcb0b886510e221f475b4ee59c1e025c15680e509ee03f402480c500a64c140bd93770202042c70594b302de386492282bb1c2a384c11f80cb2a0a3b5645988689d9f238c28496910b2e03140228ecf1c1e025c76a8ee500ca0324432887110fa3adc706805326ee259c0858e1902de382a443c60b0ba2221a772c5092d22165c47180c5008a383c76a8097019e2194438887d1d6e383402993770202042c0938e0a9dab07fc7144ecf8a125a443c487770c8a07042df4eb7a98a0424705960d1d6d3b1e32986571d3b143474e84c89d6f2bbc7124e9d8ca619542b786c29d13194c32b850911c613247088e858a66024c07080b32d422152730c3cd2ba939067ae85cd1d1538e63c486530cae1ddc26684c90a1616fa66dc12f19b5388641381309bcf485c4b44b95904e4bc2471c6530cae142476a48d59ec63d5c2e88e8a9143563445085c90b963a1a450cf550ba23a22320c17b2ca50c36029811304e900160028e610c823a7418681c11d6d0c367a886411d3a228472080051cc2038c0f981c9038e3ca4710830d01263c24435d4a10161)))) (q (q (ReplayFast.packedGroup 6 0x19c45988a911da0a04aff83eb0d69067e04c81490de21bdc2af415380aa4d349799276808f019403480468293037c0718009013200141878e4b0cb2194ca348e350cc20dd428183b11c92015c00284ab0f12194c3bb8e47240e05241868ec51c6239142dd860b0b3a35fa0a4ce49007e08c43be87890ca638bc2f481ef25e649dc71d934d1c6e0ed45958227034609d204cc099027f156c1d840998dd2002409f81cb0eee201400284ab00a2561c3c485c30dee185c186803f01364a140808319061e1964329946900ca1df432a85ef029215340a98099033e39347348e511ca6398c33086870ba236ba04cce8b1ec607bc04c419f80ca01a400286530b4a049c436887311ee23c40cf8d7f1b1e189425c419f800a12acaf99615193d054e7478ed91ece39ac79e8f5b03de17441bd949e82930024028803f01364a140d192e2827f014401f809b250a002418c830f0cb2194ca3480590efa1e2c09f814925c60c744b9819f07620db40a9969b1dae366c766436d8202001437b87890caa39bc7398e751d0e504411f849d2a0a2cd430e836d11590ec632a865716d1054e002819f0cc2026c0a4800925c6014401f928506321df43c4878b0ca619543bb89e102a654ccb4d837502620ec47348e5308e6398a1d8c09b25c61df4b4d81310f161ddc3c49533000a19840f08051007e4a1408083190ca619541d8837b08b63ce47708f2d08e74c043438dc888b700143308051007e026c94281010632019403480df05fa030c299845b11e623d44598877024e16947758f57047e541222dc005097212d42d2849d1ead0ec603280670ca604944368873110a229caff82571d2a3bb400793010339067e004809b02920c74971830f0efa3d24b4d8d9b1ecd052609f8051007e026c942810100120c3c32c865328d21df4378854d0ab6067c0a4831d1042366c7a441498cb200243299469061e026c028803f250a040409f854d0ab6067c1d881e902910ec618c80051d2a3a4c74f9615047e23fc459950482931964004865328d20c3c04d8051007e4a14080813f0a9a156c0cf878b0eee1df43c495330632019c00284ab0de21be432a83b1063a208420f80db0262052464f86612be65854766868711fe2cd4459845b050505262ad8051007e026c942877d0f12194c5b5862f16c617940a48561111e0d1ca4443b1800a194c32a8e7328221984ae08dc886db001401e86530caa08fc3308839033637220cfc78b0eee1df43c4953300120c6402c8005007a1be432986551dda3b5c7528e8d1eb23d9c11f819f093a1984343961516ea372447c82231072107c0cd8ce4861f144467b419f83ce0c747a3413f827e078c0f78ea4808f011c0a0413f8012026c028803f250a1e243c58139023a0c740cf810100120c64028806501be56c409f85c706ea0c3c1db83b51e823c3cb0682bf0306223c7a1430f82023b8c77383b12c1a3b7477482bf2cfd067e004831d03a6014418c86590ca651a403388811166067c1878ee308ee3b82187c6590ca651a401f806701be0edc1da8ecd1e1e08fc15f93c9030609fc0478f490a061a1c7a0419f9166067c23b8ecd2d023b8a0cfcee12d023b2a0c9c8b1027d026609c806500d200142a6855b11aa3d5c0a0849d008f21fc47e84d4801303ac77f80eb1ad23b0c004819300a200fc04d92850202019400280470b4a3954ac38e97013215342ad8f011df6182c2e8946f028102660758005008e167477e850f0b4a39547618d6900a2561c2d1859b0012064c01f80650caa195ca4b84e91e4a3c0477d87890dee187474b813904621df432486550c16221c2e882292d3617bc66680991b4e11a40988c7f0f7e546449940479d8635a4028803f01364a1400284ab0f121ddc023812f0b85064e0f78f00808f03ac6b48ec3001204e43be87890466011ca4b92050ac2156c5ac9489167e3c0477d85ef0c4a4f4c2e88d7a808f04e4028803f01364a1437b87890f161ba43bb80471dee088474b811d0c3a3c0430581d3025a201477a8c1f08623612023d5f5008e074c72a404782721e243c5811f30a10026028803f01364a1400284ab0efa1e243c58777032639dc08f830d1d2e54cc78081e9001252e443688850b863bfc3058b59033e05441118c75089a3bda004c051007e026c9428193000a169477f400586da011c0b68039001200147428aef1c7214cc6de859711c63b0c4a0830f08e6224c44a885f1c2e1a94711447386da00147428aef11c60024761804702da38e42998dbd0b2e08d40f0847310de217c09394c51c2e2fac0808e0d09025a2c70f447386da011c0b680051d0a238c0048ec3046a142c022862903163d2c24c894106da002400288e31d86011c0b680390462195476d847309ee3bec74e8a371e012fae004836d1d8e385a4a0c36d001208c4ac8836d001245dc24c8f0490bf215c4378beb016518a60048f10808f00147428aef06da002424c8e54801300147428aef0a16011407f8cf7001239ac1878e63008e0abc1518e592c96394a023c36d001200147428aef008e39640b98f551c16039c01b850b1c7233dc73585332c72216423e96831cbe0c74716404786da3d540028e8515de002470580e7006e142c71c8cf71cd603fc29980451b6e4bcc7168053008e015cb418e4d1cc621640b394e280130014742850b15de) (q (ReplayFast.packedGroup 6 0x6e60eb81d9060a030a0cec60303ae600493c4153a4be16bc2db878e827f1f3c905412d8d4254fa023c70b2ab90066004800509561e243c586530cb21ddc00c80471ce207340e181d11d1639342e1811d1cfe16940cf8e2f01ca04b473b8e8f28d239cc91b86612bad04b602380e5061e39da04cc82710563142023c0090032011c0e686590ca60264a3481c71d22074c75986e90eee201475e800509560c3c928812d1c6606e404b813f0ffe3a440dc86530caa2dec6f18225062e507a09fc00900ca0dd42e394b11d7d04b632c865328d2001425581cd061e49443c581c70df2074c20e8eb30dd21ddc40286550632067c09f941f025a2cd461c842b1bc5026600c8047001207340e995191d65011e00c803f00120194034800509561e243bb80470386072c7278ebd0b86040c2d2812710da23dc04c8ead01ca38cc028813f1cf63ae475f9497093a174435c409980123acc7278019000a12ac3c586530cb21ddca348ea90752084a023c0470032002400284ab0f121e2c3298659023a067c04c8e331d2203940dc8ead0a1e51a4187925101be006401f81530012393c00284ab0f12194c3bb8ebd0b86169454195bf25e64bea04cc645008f1e2c00c8047033a08cc18681d10f121ddc32c865328d248dc00284ab0b820c3c04c8f611cca3b4c7988f5d0cc20decad440998cb2006432994690f12001425587770b8256ac1ba830f0132399c72895c71cd616746bb4099800a12ac32985a101323d6c7968ed12be6575a04cc10301310c360048065000a3aec7278e910b42040c0dc812710da56ac1ba88792c1a3ae2119c6590ca651a43c4800509561ddc2e080090f16070c0e58ebb1c9e3aa475983a90b42084e1bd8c21061e49420cec6590032194ca34800900ca019c3c4878b033e04740e1831d0725011e00480471d5a3aec72780e5020638cc09f8eb9013317340ce404780321e243c581c3023a067c04c82131c8a173402342138b8e039477e83750b9a3bea023c0471c850266034809901ca38b4081819d1c89067e01f86590cae2c320cec069000a16849944099800a12ac77e8e551bfe040c9944019803203a40708009000a12ac37b86e90caa02640ce864506ea39c47198ead1d723af475f830f0632174429a941f0a96346a0cec77d0f121914719813f0bdd02663be87890bd2006407480e1000a12ac3c4877706ea067c1098099114206747454213800a19547228efd061e0c644508f5d28fa14d468d419f800a12ac0a4c6f70dd2152a04cc0e901c200240328069000a194c32a80991c663ab475c830f063212742e6941f09b2346c6d788f70966249c2fb4099800a12ac3be86f10dee1e243bb88a11032185c2dd813102923d8c40a8f451c8e086c0029529013216841fa8e668133001404c95290b3a3a8a0cec5bb029314d42ce8d088033002470880191c46191402340998b960014329810903f64cac5b184b31681011ead58374803338343be878909a2006471485ef0ba2382c0818005093a13440048e11095602640f0804719b6382432282131cba52dc70740999c160014255877d0de21bdc3c487771032185c2e18e2702621694a9440199c1a067400c8e0901ca385c714830f1c563824268877d0de21bdc3c486530caa153c2f7855f1aa635543518d568033002470884d10efa1e243c5877707ea383c71485ef2a66001425587890eee389c322860b1c4a16ec2ce8d74801301a400280e701c6002404c8e09061e0c647158e15027e388c24e8687003238340a48e0f0212078c0cf84d929ee56c20cfc13f1c4606762e88e288293001409f8e23093a0fd47058e2903de1744b3589688033039c04c8009061e38ac0718e090632385409f8e230d0e05240288aed0031052600286530caa010c0a48aca80330264073800901c6382418c8e15061e38ac09f8e230d0e1be43c586551c1e006470e841d166a102418e8e1e829319847094019803201044f0809901ce00240718e09063238541878e2b027e388c34380050ca6195469e8e130cc20524111823316e9052670786530caa387c0f380d716e9006607380991c1e00240718e09063238541878e2b027e388c3438051000a1df437886f90f16194c32a81491a7a384c330801915960c749428e1f083e079c59a8b7502a220847848c8e80330264073800901c6382418c8e151c2608fc002830f1c56382c082813f1c461a1c24e805900d200f4048831d1c3e079c00c883d12022224b0a84d9033a18b471441498462075204cc6590012194ca3480e3000a0c3c04c8e4b1c6a19840a48e43033e0db4722847300aa4d3418b83ad1c7e11dc1868e611c6238ec22d81e70fce35945bc84d302ae36ca23bce3f1c8a390c11880050efa1e243298e2f0bd61734ad781ed1c5a2d8cac3822488e7038c04c836d1c8a0524721800500120c3c72586590ca651a471a86610caa38dc3438de1061e1f84725445b9c8a392c32986551c761f9c6f0436d81c602640a48e43000a00241878e4b0cb2194ca348e350cc200fc06f86550a1e0db471781531c6e1a1c56692f324ee38ec1da8c8e86db143c0cf800501c602640a48e43093a00241878e4b0cb2194ca348e350cc200fc03480df0efa1954029817f25e6023c71d82b31c6e1a1c6b1827511e64e642998577258e23fc72481310c72136213ac23f00d2) (ReplayFast.packedGroup 6 0x1c8c3f945638812023ca1386a5110e102404786a5025a033c00f85630c5e18e431496f90ac2209c52a46298c52010c02286cb07ea19e438f8a428c531c54ba4877907ea29949cb8a428ac7007c0218045284e296438f97490cf21de431486cb0ac621f49cb8ac48c531584b7c412d819e1024047801f284e04b4352862911c614a436d94df0d7624cc442c885161524ce4138af110522bf2471c5330aee1c546789748916329cc4118a6e8c53509c314887d158a228654b863914c921f643e862f0c5a29da43ec87d155d18a635294270c52221e55786b9904e2aaa314c6a5284e18a458583f529be1aec44246298d4a18bc4138ac087eb007c02180450db6159c37686cb0cf104b606784690812023c00f8045284e0fd4275812d0d7218a4c7b8515110e18bc5598ab70ace12cc3638ab90d424742443ca9715322a7431084b30e161e84a9f86a10ace2a82314c6b9284e102404780cf07ea04b43148a9710fb18cc53046b9a84e102404780cf07ea04b43f6801f09d645e43148a6115322a7428b870b0d724d0c4f3887d2f56252c9d18aa690fb0b1c16497fd14591ae629985768c53509c204808f019e0fd409684690c7229a42598a6b003e13ac2cb80450c5217243038a6f0d921a8c8eb46298966011440a91cc825b010401f8aaf15d22b5c0968ac5047206a40eb412d8f421c2c25986210a3218b453b8567025a2bda1fac469003e537c14b96f901b65a9419640cf8812023ca138629019e1024047942707ea1ae444396f510fa290c31f8a58910f221c31f863b155d221e53b863d14c121f643e863f105629ba43ed4270262217c50587a52fa628fc0d08359031e21f458586270e1e10ac40089952442113c207487d8d4a2b5c22796df16065c0c4f8485f8faa06441af8b088d73033c29492810d72033cb1b8409011e0fd40ad885f284e2abc29487f70086011430d86170ef21e343bf856715ee21f49be8ae90d9619ec56b84b30d4247542e890c890fb165ca1394df2f36598c32381c5130620cc58546b98812023c2b0942714b218f435c8a4490bf18f4294874b0c3644b40c78a2d08ba217c4f3887d15561a9454c84b30c9227fca0391fe90fb189c4b2485fa68649d455087f3904a2aaa35cd207019d166e25991fe87eb1024047942707ea166c5488a770c76217c557459b8c7a18fc530885f14bd0fd6a138409011e033c2949223152218f49408a7a819f10240479427073258dc067859b07ea1ae43f9863710fa217c548487d8c6e509c31a8a771616188c43e944f147e065c4434889afd626844ca9430910f113c87c488595ee20bc581487d8c46509c0c781bf05b2552c210843b13e24e9c4ca85612566467452c47f38d72509c204808f0fe6277242fc041008a17f42de47f3904e275a35cd4270812023c2cd86b907eb0fd431b8631155d1ae6204808f2c6e0e64c1481bf019e166c0208045284e28bc35c8637147e2a440cb844f21ee40a42d290f88d73509c314c62913b91a963d398f88c9311142d1445b888e1a92067c409011e509c067845a8b4706441af9860819f033c204808f0c92168a352c2cf0e4a577a2d1c041284e276c3188635155e29dc3ea85a3152228bc4bd45a3a84e118451f86a514165f042d146a582621fcc4bd40cf88c2102404794270ef2033c2cd86a513b628fc3188635155e29dc2c28a9112f662c499089f12dc62962352c409011e166c324c6370c5320ac4e9459ba84e116e562830b90562af2067c78d0af21de42308409011e509c1cc96370dda145437e86f32e92033cb4583d502b626042f0858523e20c2c198845b158a166c1a5882d1571116e3c689810af218a431b845b069620b44e7462993b628fcace8a910c6a5f0453b85a38ac22962185c6fd0a2a1bb401f8043063a0374185851f0b36116c4ed8a3f13e22964b718a9088b718dc4e589b9136627344da845b1381166e5188ac5156627a455b8a0114fe116e38682c90f7e0d643d29886819f4dbc3bc8409011e1bb4ba4877f2c6e0e6423081bf284e166c22d8637019e26e222dc7790dda5d240228ab3138e18f431f8a9714ca161428f8a7f149212cc22d81ff03f63f3a067d637073211840df8409011e0114a1383ad0c6e18cc31789cb07ea26f42b092bb1376270431084b30b46066c0cc9013008a033c432887d028e43122d1c041007e01147ef8f8b20f640ac0708de71e25166e3bc86ed2e92011456b89db158a28fc31881970c6a2abc53b85850ac22a4452c84b308b73f7c102907a8813509c029805100ae47c422d840914f206ec294851f0dda11cc5638a5d08c211a452089dd0c62065c55885e70faa17bc40b85670bfa4e54b9c8afb160e2a5489b8ad88813509c22d805100a610244ee8469097308e4116447780aa014c3c6877f07c911ce02a80510dfa1bcc19b445b88b611cc23b8469045e12e4531862f0352299a25cc63910562aa223bc477138a18e44df44778c7a18fc531447380ae015402987d50bde1e342c683e508d211cc31b863f14cd11ce4df86331391116e02b805500a21d2c0dd852929760cdc234845b0ace274441489d488b718dc2b38abb10522afa204c05700a618d431d8ac715621f5493243f593ba271c31789c2872729c44158a7886db1404c7641b5836a0dbcb95430d806e0124add4233a94a582a109c1fd2bf1))) (q (ReplayFast.packedGroup 6 0x4cb2274c79d0c46498cba0445b86f2442a194c8330aa90206899849922fd01fe3d1942080fb1c34274407b8b4a455a022c6230f3a1c3c931894e808312cc3138040808715f490f4041a8064cbc8ff403f80963b9200dc01b0b4618a403d401b80361b4c01f80430c52011412885c500362944217804100fa10fc51c407d88a25c042b7820e808b18a45289847140d010e352807d003501065448041008601148b0903d0b4a458a01fc5a30d4a006c01f807d90562b4201fc01b0c5200fc4f693431df100fe314803f010212cc03f807d0806010c022845b0652281c128915c88b701040218445074102062e2801b10562a2201fc5c5007e2a243528a810036116cc14864913ca28a44fd84512e0501ee22d89ec807f192422d807f00fa01ec040801f00361a9403e8043008a01fc20286b9007e20ac2d28ad113da281c12891668d730104021804522d241bc8ec91ad09660de4501403f808200fc02290690a6a3df22e2c5c50c5320ac00d45c58036168c19a8ef88b471b4c00d432385b2513c1b392b1052e1f4cb7485c48037006c1918b030b4620d457b45a380360c8c2d183351615168e00d83230f8d163e32593168ac70b9c8ac43238e920c8c40c44eba84e63f225cc70f270d10260ff81f7212d0fd67fa81fb1f850ca61948a0707d2286a194c3ed07e627d2191c041008a033e3b9877f0b85006e00d80cf03222c0c4bd8835300e2bda067c3230842033c00d8a3f1606282c1f9897b106a1a9457b8ad726aa5c0c2418c48864701fc03e807b0102033c00d8323003e28fc2d18a0b08462a4419491c9008a16948de43298082418a00ec3f320a9006e06784090e92007400d942709720ca451c8a1b29d6274c0df845925364e0c5538bd1272e13ac57e432989720ca41fa826329d626e21fad42729d626da194c4b9284e1d2494d83f5010201f43a4801d003607840df929b0c0e4e0c25c94270e9201f4020804500fe020440c920519e64b743c092710806242cba490550d920ca431d91b08973509c3a4807d003a006c03f8a89142653ac0ac89c1037e4a6c9c18a7b027a481425c4409819e1024514942714260d6c54487bd00fa0074040939329d605743038a7b1382116409e856314fe15fc0cb863120fa50dc3f297568ac74e4c53d9427142653ac4e0813d00fa00740ae8a8900fe5d6425cca5f080618ec1f690b28813509c2048a3914364e4ca758aa713a61f2422c84b915fa1e74c788abd2ac613ae52884270fb112e63528bd115a22af43d0923e8813509c03e8041008a02049c9860729d610241318a15136e17d44188a1f17a2285c0cb90fd205a1694880440980fa00740ae8041008a283c51689b90bea04f481190c30b4a433a1faca1504c628b2067d2cf019d0ca65088a6f07d627e2067c0cf305225ea067ca9114422c0c06787e8864728845488b0304c628fa185c711249104b604980e110d63c4a067cb031442242c16a8361147d007ea138409011e011402080cf08d204b419180db06162a4400f8157243a161411681c50b46170c202877b24f5007e00f85630672509c06d84690ac2159c1fa8a5915ee2b5c443870512ca13ac57494bb0e5a5ba43a88b0304f625da185c409011e033c19183290972163c317830a8b1f20ac55343f588d2010c02287ad07ea19f414b86ef2dd1158e06d874b08d20ccc19686fd052e1b6a274c64b252622dc9b444b981b611a400f917909d6537c14b96e9065a0b3c3ac83548653033c25c8323825a033c204808f00820c8c194815709d2634ca6a44e98812023c00f80cf08d20ca40ab882524d613a432a94df10be58f2194c323025a1024047942710fa228402080450652297c2c385c30f5222c2194c041008a18e453d85870b861ea435c4323825a033c204808f284e2a44191887d234a2b12191c409011e509c0968a9112ea033a096c0cf0812023c1cc812d0b1e18a400f846902ae209419192a306be1012191c563003e11a40ab88250be21f540218045284e0a5c27485ef198a49ac2bc94cd0cf610141918a5915ae4bfc56286210f424e3a191c15708d20c8c11c82288647168c2108043008a055c00f829709d233142b18469104a533433d926b0a621f542f787890f0a15e42f8818f047208b4324832306524ff438f88850c4e188c52448858f3a20044cd8995122a4acc2d38885149212cc5594885a33a18cc52148258faa0f7c1ed878d052e13a42f7471f94e618cc5604629819e04b425cc15708d2036c25c458f8ac204b4067815708d21024047801f008601142c7871f2e9219e43bd8cc52d864a8a2c7c409011e033c096856f02ae007ca1396f50d9a537c2748cc52642163c4428633126629b22c7cac51572209456045638faa055c2f4858f0f1a5ee2096c0cf0812023ca13812d0ac618a4471856f14b218e42b38a4291c7102404780cf025a158c314801f284e238c52c862f0c7229245219179110e13aa471c409011e033c09685630c52007ca1385612df2139c43e86c711c625044b2863914d61a84536496595ee1a845744941808201144a08a7715d2134c83591d50b4a478a4a0c03f008a18e45328a6d0a46152c3918933904a29ca471d2f90c7229a2314d427148a15bc31488878d9a537a3f9d19708526232314c01f0c52147c36d46298ade2a84557803f008a21f454b85230a96) (q (ReplayFast.packedGroup 6 0x1dbe3b7840e936333a46049197175d1cce399945a923725bc3738818918b587c061428f851e1af4c2a480b8d2648d23d3c9f51daa09f23afc0f90aed1c76284857687f70aec1fd4703ae262a62333c709155628b2262c833041d0e0e269968e821f043cba2437d86fa2b9c4158ade86fb0e0c502866706f90e0e5578ae3098a62121becaaf15c60e0c55a84c5245a2b244d88a91166a00ec01e803906b2108c1be88c3266247fc55c89eb0e065bcc56d466787d2509c50c4383955e2b8c3338a8515be0e0c21f8b3504c620ac50c942715cd0e0e5578ae30706199c5428621241a2932333caaf15c64abc262caaf15c613142228a04898b2abc57184c50f46199a262c421155e2b8c01d8039098a0e141ac843f166913165578ae311864cc42628667a5de2b22262caaf15c600f48ff844713d50e0e5578ae3007600f401c87a7166a2acc50283590e3a29342628ac90f460e0c5428dbb2dd627ac210988b23fd0e0e5598a05098a2b243d1864b0f4e2cd41ac87ef007600f401c857d2f96245c489891b2662226c463866707061f7456f44c5955e2b8c38e8a4d0f4e2cd45598a0506b200ec01c922d08421d7c2628a850afa1e94be588c507091d7e01b803d00723eac0e990668e3b1e9c59a8ab3140a0d645578ae3006e00f428c8ab70a7a241c4a2891511821d7c55c8ac90e3a202c3d2896f1509202e5578ae3007600e4be58385150a10844054ab9807600f43d186688ebf00dc01e8519156e14f448388c1128a1e9c59a8ab3140a0d645578ae3007600e43af8669070a2b24210922c956f2abc57187010e161c4c564958313d52ace5578ae3088a2aca3d3cab7155e2b8c3d38dbb05a610fc01b803d00722ae452680c12dde3dec7d5960529252ae65578ae30f4e36ec542843f006e00ec4ff922d15911e9e5578ae3087e00dc01e89eb156e281455c8a850afa1e94be58917266224248ff8ac90f4e4dc452685190e2614f255ccaaf15c600dc01e880b2dd648b43808a4d1592146429e953b23fd2ade5578ae3087e2ace5578ae3308e293401b803b245a3c3456489ff15092ac61c2935305dd2aae9978aaa955f20c456f4aab807600f43cd866893c31f1426987350c5a146c2bf91f50aa1006e00d89e0911f006c4474aa780363c92550c01b22992a7600d8dd49533006caa143bd80360ef20dbc01b036d2a5e00d92109523006c9cd426f803609ba368c01b0da12a2600d92908e7b006c39e49978036265a543c01b2f4d2a0600d971694ff006cb5842df80360b7a53dc01b2fb529e600d970e94ef006c85d4a7380364b32537c01b150d29b600d971a94d7006c97a4a6980364c12533c01b2dc9299600d96a894c7006c9794a618036326252fc01b2451297600d959894b3006c9bc4a5580363202528c01b26e5259e00d89669493006c8f945278036149a522c01b250d290e00d92a49483006c9224a3f8036491a51cc01b247500d600d8034811f006c0474a3782d63ad2375cac3155a29d43758ae4946302ac2984a2f8f1263840024a2d8f36489a514c7890efe1e143bc98929443006c28791fa84d702342a3961904d6133a2ccc71b0b31287e3f792c8816b0a9405a49df81ce277a49ec8271279154e3168552943710acabc439f80760e7a50bc70b1ac128563ce8cf494271ef4a3f4a118f3a4d3a4e8c70d13a1283e3fc8f0a941710a46244a078f3e3802501c4551679262639b898894031e848fc46eb8e6a1baa4ffc70b248127ee31893f6939310a44e449f98e165d42443c191247104960b281248a5703cc44340d98a560362191c461064527d607196b88a43195c29049f181c23c4a4f6c191304d27a60c893da93cf0644a9049e5832254c21d1c19107450ea60c883a8874b06441d247b383221eca4eec1912981276e3ba87770ef21dcc2db839a93af0784baf49d38fe25c7a2ccc73f0b31136e27b84da93a3108cb7e49cf832248da4e6c35931dd272e3d18e7893931e8cadb49c78e2a5b724e2c1a92f75270e383954e93831e64a9a49bf8f3250e24dec7f72351001e0b58006937715cca6949b99a6e00124dbc4a1299526d600d851305824c22092c103024926ce0c89608802308140b281030ba20044ae449a1aeee109c2198b1093030f941ee81172e4925de4bb81d692f707947e8497780e6008422380c292e71dcc3bc85ea92cb134c866495d8e3a50d24acc1f103da3f4a1d3c191074d242e1af890a9283006ca0049338ba2586a05ac2e5016a003c12a490b8faa510247ec1e3028113560718eae8023219c47e80c900221352337c49d09e612da1c4c2bb0f1e0e24a60866f0d9a58a439c92e491c70aec1cb955b29f922c60f98234914300dc0708840910f156c06e48858b6a0614c8b487d894e558242fc087010a1b2a412c7bb0e62134c35386898d1225642a847f38c7218fc5b047c7807200dc7bb47518a2e1cc42a8471f9b220d64382871f1b22368c4ae92a70e72369434f82510f461d4421482c904a21c3446188c1266222ec4cd91ff05d60bbca0183390a6a374468b47518fc6380238fc69f085236446d1895d254e1c5c39c875b06721f8c62447058f4610a416487f31cf211eca0c46d385921094c1e46b986ae0fac03f46a582d6050206cc2db01b202b2324c4610e7e0b641974629a566488491745c5803648ca2d1c01b00a6) (ReplayFast.packedGroup 6 0x33966c78499068a1d3c8848ce522223e4c88a823f2d4d363e24c8cf689cf321c2738d778952170a2e0c00f31b615c42b68135003e075c0948533032221c41c883710b2e17046b483450e9e363c88890992296453c1528d769b1f05b4095833f068621cc42d94251b1b3ebc7d68f891aef13d401f4d698e9e35a251bc04b146d35a681c902720da3dfc835903f01d633c4025803709ea1734152884e825305f4339401f8ada15c4c6d800f10e20e1c1c881350322072c05e85470b7a170c0c5877f0b12162c52084e71ac224cc6b1874f0252007a6b1c0512fae290a00fc00f0316290421b8371044e358c6b4929708e20fdc00f4d69a20e454c204956e9ac70ce4196493399ee03ac3a79071205e409c499906a9ac3168c1fb815c99ef1d3c81c405980d2016467b4d5589fa00fa6a9c1f303d6435a69eca65006a090c1d44d3783e607ac8124d1b83d63e1a67bccf5025621cc9688a9101ca3db267ac17102ca424a678c16702ea408a64ccfbf01263dfa5f1d7110176290a438c135001e21c455b81dd01fa061cc6d96af0c8a1904a8f93bd27da16f43c6858b0a120ea452082bb08060e641f28461037d2ade07e81870c8a04d49f685bd0f1a162428485470752132415d940513cf0e64b4248718e9e123c24c913a8ce7168c1fb847489bf013c7a94475822605721ebd8471b7648b4b6943b786ca04d40c885c3145e1514b5a8a54801f1d3c19c800f092a0202173d8db04fb28a49f893ec8437087c95441c389aa3efa094c0eb01ca3fda007c13506e2165c0078055092a416c0e181d1038a3e9c87891af01d2041404a812910e6216caed963505ca468c8af80fd0a1208ec04741c3826a416c02a859727be0e848c987810f1a0d7c92e82b1246a070c10a8697216a3e9c17380e917c60244049809514ca402487884e12b45085609a8191156e58449f641c382f601544f383a102b205741589235046e62bc26f808e801f0f5c007813906be0f843bf864527d9003e1eb849522de165c09a905b298a21b4430837106723264007919b038621cc42d8f211e3e414c3a6924308e23c3410a83a727be11040e881c51f4e43c48d780e9012a59749a596350a6640248d183250ce61ca210ac7811031070e10a821b21e24d2c804400f876e003ca30919303f20714878400fa98a21b445583b728c209f40fc800f21e2070c7d382e701d22f8a1ebd053026a11d48138871026a11d48138e6d1cd60d7c1eb83dd0c8a4ef2438c17b026a39b4735833919ea21c4832821902be0564678847090e3112c1964475a0a60dc42cb849508ea21c267ac17b042e636c0af4cf18f9a0d94a20487183223c7c790919b216a05ec10c83d708e2057c0ac87cd2a250f5e10c819112160f5c59e4475867e11d41a2919303a207147d390f12bb6041442c88710251339681c803f2131336e4b4945f2989327e0c8838f0f1d326664c8c9f055a0a7c8b74c9f993245ac151917e99330a8415782ab22d90f8e1f180c2991f53943374c819f96074c7d84c758fa217aa624c6ab2831310e28c905888130fd420481e303d23f4a1facc4308120fd2621cfd720e608148714c39892e12648224beb82ce059481940ad8de602b25f1d4550161270e0e788068023153c0084847859210949a28847138512ee25d803497c312fc33d4bdf8afe4e346d54bdd832e4acc91093e523ed2f160c886550fa654ba5e0c18701fa25025b6c2cf0ca61c8437f46f58dfa1bd45b6488f80a2223a008c0e100210966092887310b6229c12d825900ce003c0584245848a09c25d5c0a301520cca00bc8ab11ee005a5cec17526252dae338918b0f1e16145594b6381e601440c58940948b03fc3ac85110aed0c6e121831b00aa1434338924b05e22914b194b618206589a2e0c4e7190e16242e04b3daa265552595c57f032e50dc44588cb2756082a204c1e508112c467ed90d903d641d2586c64b06b21fc43e29753158d2c2e128936926824c72581c64b04a2616a57ec57b0f92502a4bec4d312fa24749364af7827243840f181eb1fc12bc6338953895df015415b808e95db1e8490c919c95d315fc2be8bc095cf15a42b2808e8ac71bb4373805100ae157a174c7a10f4a3102171cfa90ac60b8c1748f9e8ac7158c7ca495180fe25448ff4ae38cc22b3238fcc2917961c7c6654a49a10207ac7f14325864a4dbc37f441f8366292420f4acd959a2f8c4158bde95bf0d8c1394adb8e6a134c2ec8ad7a7822482566cbdf259e2eac56b8b9d04c62f1441a883115992b5e5ef87cf258e20d45ee4ad186b2108c2064acd97ba0cd45f04acb8f1e16ec25580049593114c1ab87ef0afe04f44be88cb28851c161ac8704958f1a848cb4ac5831e201c404877b28b92b063a282d908c20a5ca2783232e76028c19b4abd857a0b0c1d34abbafd22b8255cc3590b1d054614b8150956f638c2df4ab5a8e630f43d28d8c9567143425284ca8223595c30e8111026d2abe15f82bb060d2aae26384c90f5a16fa54cc547098d2a4601b80e925a12a1620e95070f160dbc39e44118592639446e8410949b01541218a6c945b0d7c1d14193807205b4075884080270a7c0098865018e00340078192943304242e588fc935326a4502c82b1df127d607097d113e105463a196d709c2036c234833705b60b5c543803502a25ee24f5c2b90745)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0cb82818b12ba100c4f289a8814f1d3409a81910b8621d406a851320a60e841a183a7088a00843c0835f014e06244da81d1038a02b42ae40a78e9a04d40c885c310ea0e9c1d08445068603542898237056e0b0405383418e920aa63a689a8814f1e043c38445026a06442e18a2f014e0e7c154423790ea04d41d38787068603542898191145e1b34365866b0e8a170411b40d9826a06449ef83a10f1a0e4206ac191026a28bc9f685bd0f0a1e342c485850a1a21d455e86cd0d960e9c1a0866b2f061d1452186c72c3e5ad406c96f927b902f607c89e6801f035436d874d001e02f40c585130b0a46542c4877f0586100c280808f0ad25be236dc0d50efe003c05e82c3026a1d342de91fd0c8e061c280823d25ad1b1e3c697830d2103569f681350322170c3a6800f017a50f425f91950e8a062c16183390682100c7a68bc5052e1bec19880d531b65be21a0c05700ea47c420140bd817a1e340078135157a1dfc1a085130e9a1b2c3638189047a140404746c7826a02f43c683a7001e1d3455e83410a261b34133866d0d961a463c4877f0f0a1d142808a432c3e08deb5a81d6815b0b6c11b80d715de02b419840bd817a1d3409a800f0322170c43a83a706be1e048298f0d04721576c7e89a8873f0d9409a87c70d8e075c01083b6817b1b6c2ae800f0682144c19c874d073e0d7c3c090531e1a04d40c885c3068602f42389243103102f609a81910b861e2c22080bd05521a440eb85c101366252348c0a317561a4419640bd826a53ec05e86c303ae1d145d5439f801e04d43a6839f074d1b1ea7d86c714a90d0e43a8343074d213e0398a648f8f53ec12c86c780ee140436346db9e1a0d163a694eb13510d0e1a186c3068a47f21a1c745068517063c087870d9a1b2c25f87450a02587c532456584b252222aec00f026a1d341cf83a08ab3123c8b945018e8a5fa21cfc13503220e4643a85c286831d341a0800e868b01dc25f8a6486871e0428697e914ca128425f8b9f0d390d0609a93ed0b7a1e3443a83a685cf08f41cc42a98cd61ca2053c2db014e0cc212dc13527da16f43c68875075109661b2878d017a29520e1c5472c39056ec238dbb245a030c01582728253015c280808e8197190410881131216056205cd8db03220b9ca3b83cd079e2604a5e409f85760ea200fc0551a79003e00f864510e2007c9f68585026a4ef42de80fd001e061c2848a412c4a162c6b081c503a20e1c1c8843706e208e404f874f0171032635586a117c902e62848a410b1616146b083710b2e1d340948873114e02e407483411f2e51ac7cc40b98b2e0dc42c585090b0a3584094887310b600e40c88a412c4a162419c80b900a2023c14d83f731fa11c406480cb0ac2157426486770dde0cba065c5771ac614cc04880b281933e247d78fad019628da05cc12910e6229c4368861017214cc06484c9054a196c12d95ff05ca3e62094c12b024a05c486940b990da21cc430885b019202e41528d8c81730b9405c40cb9f5e13d47d640c99ff642749a590e6813f1d3c813906d1efe40fc821906b02d603a417284f5073d0166a1393f0803f007c00788710722110409a83710b2e636c2b485610aca01640c58a41019233942b28569031629042b0854d0882072c06194890122027c0658499068a1d3c84c8ff7299e454a065c3391266156419840c9825235840eb80290185016600f85650ac2488c2b498db001e21c41c88437026a06441b88597277a4fb42de85890b16132432d86770dce1bb40ad80c903ae070c065803904b20aa40338058855333d40958873114e217415682a9007e13f47c7962d22190aa67c0908505ca096a12cc0eb0b81032e06587c72062407c81a8f7720720aa4172825b009613f40b580e928f1070e2c585890146156c0df86970db5032e67880eb0a9a032c15681c3009609647dd8f691f7a13f401b85cb109d096667880eb03d6599411a41c399e240948118f751f6222c427e803700924b4a065c0eb204e3dfc81f8fbf19320b940f5886b2ca1032600798db003e15a42b293ed0b16056c4388391026a16f42b085890992196c2a6844108420dc42cb81cb0186522404881c3019633d4095886d10e621844538259055a0324072834104b63f92064c54d07ea03247f88fc328b23f9212cd0e521323fdc0fb80e52901032e075816d0ada04ac19f834310da21cc43088a70196096c7ec81e31f89070e67b854d01d633c40e1825910ce225c11a81e31a6e3eca433c86701963eeca2c8fb684b3320426a901c8387070c817415b82fa358200fc00f10e20e4409a83710b2e1d3400f815b04b2143c2bb80df01f2363c24c874f10bb444484c8f93054a0b9442e803e84b3056c00f98db001e21c41c88437026a0dc42cb874d2a3e4fb42de85890b161424643871d0992037c07980f90cb6075c6b485c119ea04ac4398d55222242647c982e504b1355667a8039055a137c8a48d55212117060b6856d02560cfc1a181e110e606fc42d88a70122096c0588f8303d63dba0adc01f31b6003c438838707220ce43a6815b0a1e15dcbb080f3079a0f24196456d82da5f34095415b82fa014c09a819127da16f42c4858b0a121c74264815d02b603e433b83cd03ae1bbc0d2824b1485007ec6d800f10e20e4409a83710b2e15c42b6801f03ae04a42e0818b1482) (ReplayFast.packedGroup 6 0x32e83a81e9214902e60f181ed03de43ea056c18b2c79029e0f789de80235b442da81df0022075a04fc1af006900fe76788a0804b0154159808e80230ae417b8271089255ac16b8749082e0cda007c0a3044206fa003c0a7001e50142208191026a28bc00880fd004a00fc0ee8aaf030e19149f685bd0f0a1e342c4850927ba032c1d495a1011e11dc29f8051000e0c7c1784011814e003ca028441026a077c00880bb0182110409a93ed0b7a16242c5801f099201e45f14011801e110409a81df017e36ec30286030022023c00bc83510662bfa008c135001e11046dd8269013e03b4b5b8781002d003e008800f00a204d405693ed0b7a4ef43c685091e1a08e4068809f086e13ac15440ad8c8a0042012c1d10171005692196aa801f005400881350e9a0094a32800714d2142428785bc800f03f4053800f026a0dc42cb864527da16f49de878d0a12046c11d823901a204a47868055015a4f741d680f5209640848288fb9209241041cf80e10546001a07ac0f510e621dc42d89030e9a0aa490585770a665a0c7fe900102e211aa056cf0d20a602b208dc0a7001e04d41b885971ef23e847ce80f502e221dc481846a81eb531409581712145009600880f5004a027a07ac011032204d45178445086e636c11c864527da4ef43c2878d167a03d41d382b1015b0f8405640f587ee02b2076c2b9057e0e8205ccab7007f4f7c012c6450f1a4fb200ac01101ea074409a803f002a611c0ad80c3075200843c68214802b00fc00880f503a2029c09a823b004a4fb42de878d002900960088239047603d40e880a70c0600943c0836106be02b200ac0250986130400a9490804b023c1cc802501864e2ca48403f802203d40e880a7026a06440468077013e1e043c682590b865b4c1eb826d0cee1b9c00bc81905510046053800f026a06441b885970e9a191c008808d05360b9c0ef81d7088a00fc051819d0172636c00b80ed0236408482790511ef241245f581ef006e039cb1c889513bd046e01c816d025621b443988790236039c11f9647214e137c850423fa312137c8c3411b9f0a3e7c7cd85d116c103b62ad84e6802f636c22280a7001e04d40c8837120664494843912305522fac081812525ba03b4436877f10f2170c4d2911d09ee17440a0820722360c9c00b911281db1fd4b4d811a817301dc0c88135145e0ae42ae87870f1a0d9452a8a650b862f842518729064100fe09a82e703be11140eb8011011202140468647014e003c1b88597007e02e4c6d867301d902e60898089026a15741af830c807f04d417381df088a075c008829b0c8e029c00783710b2e0d0412d98db01da0ad415d803f2042413c820903b20a23ee4819804b17d622c401d8893112a228c42686ad2bfd00fe05c9125210e444c885803f047e1ab4a56434180220b9c09a81d703be11140428077011a029c0c8874d056615743c387810f1a0d941b185c331b658940dd857706820d0a0ddc5270375096e12d8fe701c23e321a1c78d076d02e60b6856d025608dc437889301710b9e0088089010a01dc046813503220d0c04d856505ce5a142e1858b0b0a290c6b0825f074d0b9e09a801106861594a44809b05ce072c03b81910976097c1d382b52fad12ee52185c3023a12ea1a1c01105ce1114044813503221d342b498db05524b741a185c30efe162ca8d881c8ad3004417381cb086e111409a81910e9a636c154822725ba0d0c2e1878d0efe63f41fb83e105620e9a1a1c085011a5a142a3871d0e8e261a186d8db02b90b9e0428077026a027c12c8a50833b028c028843702260f2c10e85df033908de0f581ef1ffd02e67e388b12149004609a80b903be10dc22281d70c8e029c00798db0c0a223c008411b8146014421b8191026a28bc08d819d837e161c3818616802318143018191145e0dc42cb874d2e7e03b41f383870806067415487f525ba279423687cf29c24df42c585870b5a584c0df839901be0d0c7f38f8d224644748a18011210d06760c88a2f209a3de48198fb91cae413c15481f325ba27943e7937d0b5a0e7cb2d904681db03b415492dd033a3f9c7c69125249e445c3f1816f025620cc4398df90d520c320cec2e703c2584c24b905681db30e481940b98e9a22743238191026a28bc301860501da15a4201835f1e1a08dc0e582a90fea11b405c8135001e18140ce85c1106a275211bc0a70c8e15a4302840306be180c11b80f9011d0d0e1a1856c8ad3191c0538569039618143018135032202f407c819d0b860e6406180250f1a4e2c13983a681db0144076808e8b8310245884569826a076404e85688acb01442b24569826a06441d093df0f1a0d8c2e18273271612fc4278a508abb0ae415f83a6813f04d404f93de88d713f4b3c439fa09e3ee42a7904885cf05b4095925905cd02f628480bc87233f9c843820522450d0ebb289d685cf08d412dc0e701c63dc211bc135004a01cca48938b14a1036637589d881ab1f244e940d1847608f404740a78e9a029c6dd844104b60364a1e919504de1b9415440adb1fa0aa2053c13503221d3406a8513014e1e343bf85ad157a1b34365895d0e8a1404056867d074e5e0c377818b1486100c04780d1052e0cdc23589a8815b1dfc28081350f1a2af4289866d04ce1a44521818905cd029e3a680d50a26064409a8a2f014e)) (q (ReplayFast.packedGroup 6 0x16d43b992dd0e9a076c14c85130d8612ec96784488533191400881db026a53ac2da80812c7e096496e8299063a1b6cc6085688533191400894eb04b20d0c363423f8dd60672040c0810022033e0c296ca810300443a692dd047e033c12c8645010253acab4938b29e24b742b44259ae4211b42b6423f80220614b6592dd00221d342db825929d65c84a4b829903a6201c11f87c707310a6612c81cd0021096600894eb2e4216d496e874d047e1f1cab486450ae204d412c81490e5255a43fa81db07324dbc96794e884b34e741cc423f802253acb9085b725ba1d3409a864504b20a6497788030dce1ba411f811d0552155a14cc74d25ba0044322825929d65c8408e839884b3144c42f8576823b143c4334059997e108c60d4011802253ac02c40cf8a26486a008c11d05fa004406780f70c8a53ac96e87f50532482cb1f87470ee61df428796ad03720bfcb6f82f9064a540c27541b9a912261c061411d819e00442a0854927220c4c3b140cf8ab215842ac920b0f9e1df43c087472c7e004432294eb0fea033c9b7832529120bcc18283a907fa1322067c74d0ab2482c3a3850f0022191407c82fd25ba261c061811d03960aa42b282590c0a5374067855e823b004432280f90ab21d1c96e850f130e030c3fa920b0efa1dfc3c082fd0e9a076408e81b905ea117c40e82a88ab3143c008864501f20bf4a7592dd0e9a525c2bb87c705510bf617e8561002253ac17e920b0ee615640e588070d8d1566905877d0e8e58fc008864501f253ac3fa8559013606e419245598a1e1d1c00880f929d64b744c380c32dbe1b1a17ec01129d617c42e080c105fa072c90686c685fb4b74ab1855926424bbcc3f92ad106a1e4417e8b788b83004407c874d0a1e15da2acd5630df620cc5b38b8113c22dc2067c9a5019e55da132c2650cf913262ac870280231fd400884c902fe17049f894470f9e045440c866b0c0e142c394466b8de2535c39445c1899211b4260864503ad1326264864529d61d3496e80110f8e17042ae808706aa4b3ca13939106261c9cc7e831d0ec61dcc29f93212f9e15a22e0c4c929e200443a692dd0f8e4e2cab4864529d615a636384eb8dd60052264c64529d61d3496e80110f8e15842b881d7273a0aa43639321255a1dcc275439985521b1a1a1c0cb0e9e0672154c2370e9e00562b4977c802353ac02c80150c8a53ac96e874d0552482cb1f87470ee61dfc3e7850f01fe5ab4902831d130e077c0eb8417037e132401194d114c6157c376880300221574363973f20ae1104419973480231dfc3b9874d019e001cc7580110ced0aa600a82998e9a09ce28790368103180c81b40158c8a53ac00a961303ad00563a6864529d64b743fa8399241658fc3a387730efe1df43e7920505320c9400a855d0aca62fc0ef81d7082e132408d975506864bbc223987f04e6155c04092ef01920cfc41a861f0552125c84f40c981922b322abc12901010d0e1a186eb01010d0eabe867b049a1b1c1a180818102125424b912486870d0c41a88331a86376c67e96e317dd0d0e3368c79198e211c5e340158fea58fc3a3920b0efa0c9496e874d019e005433586c2802b482c06785570f9e1df43bf87732c7e1fd400381df03ae105c43584c9002a1124c7596a3068506760ce85c085330e64905877f240a58fc32294eb25ba1b2c2ae81df03ae105c264811b29a20a64427d4bb06811b2e28783990e8e4b74905874d019e26942af94bb2c66213c36582b70681213e3a3855f0dda52ec90587cf0ee64b7433b923506810e663a6850f0c8a53ac96e8577010a01cc043885f01e6001c0ef81d710d60e64967811b08920a6416783408733161c67981ad073206ccc3a884f089121ae97787a9123610fc3bf84c931d5219e07985768723415c24b83f4846f08dc1c8485d8a3213a211bc2372ec64292381c70322e5032e065908e90b70e3c15e94c2909f0d0c13283648533509c14c48219b8604f4652481d8a261b2c62c856504b201dc15b824b06c90e1e1c384488f8f144c2b286cb057a480a394c6e731cd1c0e248848b222d1bee5a9882f16a11bae419825a8db7515c224423f8fea0ff43e7823f10411b36a4b81d68d8f20d44198b888d631ac45ae8dad167d1ac66958b431a56188c5a344df89be2bdc4bd90e08d5b121424b91748d5342541018ff28ad3354c2b48fd4802705a400946a7843e584a348c09d018518769b6861c8ce70e9456f83a08cdb1a9c4188d968b8342648a981fb21c915b6085979280270ed4009456983de406a2aec08d0ab9021e04380830c0d159628986cb0abb022430344df95ee41fa264d713042913060bf84748197032c0f781e321d112ee39097388947161cb8994ed31d111de37693f888d71b9cc3d436594860d9222dc50509d90f5e1f48c70876f0b24ae2439f94062c9c2288b328733161c9cb971331d50d963d68f1500690d0e3d6950286831d241984303832e1042179c30305e50c365f7842b175d0bf65908b3916ca2dbc5bf8b150afe2c32173c1d705fa0762154d03308b6445a12dcc652eb6378a08dc02b0235096628992c4847f16dc2d783c2842b00b4bbc419d833a078c0f490d6833b420c0f79106825304a45bc86a716e9061e35686b10d5237820adc777145d04a63559360823700bc0df40f583e63f02076c83116a1) (q (ReplayFast.packedGroup 6 0x30fa51bc59d146d2e665cc80049a5734ac15782a31db934ae78f82a11ddd346e413849125e23ce25d8c82725e23c625ccc59d0b4a399254dc1c90745291e0028653148e29f42598a9a971f2e3c5d88b98951b209c5464cf7800a12ac32986551d7a3acca0f92510ffe378a54fc2bd07451a1e3438a9e99eb01e403b923c825304a45f84cf1994e113467f4b1b8e2a1c64ad048c5918a2c6c1f68b208d1b1c54b9741e38d1a078c7f481f72111078e0f281e31f913396c4b980699a332643f2919299331f8c3f0918c99035ffc4014c7f8faa0f8236dc20f10561b6a63cc2d925d531962a3965e98c7153ca4045438a865db25fbc5850bd52b8e8e59165237a0b8c5714401830610025fac3f318b52f8e3b987790bd119ce5f18bf71849000e025800287af2fd433983d6973f2e7c61a4c5985ca095261cc2b524c1127e24f8d9c97ef0fb45fb4beb97d611fc24a9184980b161c2df4bfba38a173485e4bf997f20fb46164bf58ce630625f5d199090645f25f1c3e907e631e25f0c3e907e6320a5e4c2510e1a0bba5d5c7a32aad2e7e60f8c0504c62fea5bac2c90fe25eaa59ec45b16792c9e34f8b2696db17242e890b896c320ac6894b439b3e2b2e41a8da291af281446b8ddc89c32b2c5fd83ed186906f623281bc852b1f4cc07962309c20a5259ed2d509dd2cce419963a964f4e2c12d4b1d9a7e20a46a14acb87e62b2a2a9c7350aa52c463c98c530f3e381257bccdd106a337a576cc7f1aea098c6d44adf906a3442565cc3507d2322255cc82d1bb92ade4158cb2955f20d45f84a998f82114454c9346954f20d46294a998f62269a54bc6330ac929ce4168cf88783370c1e08d7a903b0b5c40e4a2fa61a4c6a4cbca2f1a8d096e12d975c930334241318c628a031e743c98cc682a31f4c28081508aa7134c326857f25be154c4cb8939018a0b1c4ad8981066d299e39a8dfa94ab20c46ee481f8f4212cc40f4a499056368240fd58b0d3e207a517c82b1a8528664158d6e93cf1e743878801133a242450b49df904e20c46b8452d8a5a370a34ed1c1237e172c85b42938e8a0a4c34e49d78af61d924e9d8cd268918562e585c9219515a62b4861488e72a9c2328cef08e62a5a4cbc51b24e636aa117c6ab232d06f60de822f132d1ec62bd87b0936b134c13c49a586b21e642b4c7f132310676234834b0ad20672458c77d1161261e13d98c2930309ec668497b8d3e5eca3d8c7a50f61122605795c28237122408d495d892a44820dbc1b710221bf412543b786b60eda499c21d063100fe024803e80270394009491b8de20dd42af4871a9a226946bb41e790e2079c8a044898912464424991829207080486e820720e523f63ab8312918b0fcc1f48b2e91631ddc3c58789159509c615d82708e071c0c2138431163922865b682cf2b35227636086bf011d225e2849394912b1424ba348899482531a438c1e710e121d62de850927d11ebe2868aee891b0d7c1d24489891a12248be41e783ce02e484081f520f108060fd82012119079e0f381e32181097612e824a8e4334dc7de43db9f22346c7b9435da02243040f5914086330c641ed42f185e20d72354d315290119f633e86a9227d0996390826485e31ebc2ce859f20b90206178808090e3438c0fc909690d73fe484d81eb221d219e3bf85ba8e971d2c5b6485f832254ba348c0f90d21211e3ce879b0f3e308240ec29306611fce1318c9c8f8f4ccc702428785ae0a1a3d8c359084660fa3b2c7f115711d8e211842517351d1e5e4842519911c0e59d84231645046e08d91228df71fdc96146eb81f22312101cff50406425a373c71b253d19de33b94508db7083c67d82d519451b2e86a97f322090f8e07c83e2833b0b3cac5873f03391a3683b8fdd03d6436a344c7390d7a1a5a33ec67d03da07ac807467da17e07c47e84287850e0cc233dc00509f613cc7ad467791b62304bcf467387da0fcc5fa466d9c0a340416a8ca88cd71f549294295852a00d21a9c34d069e023a1a8c35106a6023a2e0d36322fa125c89145998f3a188c22788888ad31cfc069942c8acb1cdc38982c92a5a1da44b5876527010c7e173979486270c4c18f86fe837745440dd90d503d640622acd21713e1102624e84f309b10fd647b84d881eb10241fa8a4903de03d22abd24b08820eaa0a0c891112621e442b94af02810e6608483988a93038c45845418f1a2602275c02b0b3112ee8068fea8813063c20444878c422bb222fc17514310e660b388fc872318cc3f943438f8a1a32182c29d29450bfe2848a9885fb0a74b6242df886e0b7a001c16b00050bd699087b085e71cfcc5d429988d229ca13cc7350d11096637e8a66847f21e44b441bb83de07cc7e841b9a72a597c2f7419d95de0cba094cbb305aa2e9208dd131090e44e2065d73d019618cc3178d568197357431c8da8819352240ed4081857219cc13c401180220614b65801104b21914a7580812c7e1d1c90587cf0192046c0e380cb01f216d43b992dd0e9a180c2b081b909761b0c11f40cb80220964040963f24161f3c32294eb0d8e032609a92dd0e9a5b7c97792af07fa1b0c0e48129033a032419f80cb063a0e42094c129106a2de458a8b2f26922c8208dc011010204bca759223053258fc96e92cf001e08540df811b29a200840dd4299802204d4040920b0c8a) (ReplayFast.packedGroup 6 0xc924f2c0f32739278e0cb8760939f18dc47ec63316a51f9688187e521dd001600288fc87a300141e849b9800a327a375c0050dd51bee00286fa8dcf0014373485f800a217a040c00501010c4e002831287c700141f14949800a5452192c00506490c6e002831a927b00145b5410f800a043a485c005121521f6002887c92670014507491b800a33ba1c4c0050711240e00294bc82a700140a948d5800a2c22179c00505e51cf6002873c9163001495e4895800a5ad2411c005309520760029510900b00149b24793800a5bea3c7c0052d911e2e002961e8f130014b074321800a0c821e1c00507850e6e002839a8f070014ab0477d800a55c23bbc0052a251d7e00289e48e430014a6b46ff800a485237cc0050dfd1bde002878e8de320c467846e98956505235bcaed1999127624e84d88d631e4c3ce8da28d372524b44449f893e083a100c2010d351ab66da882b104e2e2234dcdc70c62377a343cb670c5e2dc233dcd510c7a2d3a335c82b1bb5196664c8cd1238d195e2298a128cab20d46ed401f803e5c42329c7211f69185e2299208840318dcc6e40b983ce080448180b920f1184631f8d568a8707d448145419c0a5dc46d2442d97c22fe21fac31d126508060f4820086eb055c335431789321ab2187c77f0a810286050854285eb1d1440e42df8a7e225212dc19105bd067e3e48ac882b71e8c58641318ff22a1206ac50f05e9006e22c80d4803318b45ef40098c762bf2002c0090c8a00640048645003604c454e8009047200143c186e90eee22c40ad825b033e16745cc8e25039e070429a8805154218420cfc1310efa1bc43bb842d300e067a12dc69f0f0622c4004823b02621e2c32986550cb237cc0e681d11a4a2e649a89469139e4b64af58c2318421a8c612415b8f0622c400d800502b63d842ce825b1c5614d418b81311a261ddcc038ade84b7006c002815b1ec2167427c8131001237cc0e68e6b1e52171c1ba8d5482b71e0c458801b02622a740048239000a194c32a87770d86601c358825b061e0fd40e781c11542056c2ce86119d423cc45ec84270c4632ba1fac01b0f0622c43bb86550ca61b0cc03825b061e2e6418b430f800a14d418791771c2e125470c43178262344c4188d1484b700243bb86550ca61b0cc0386f90f161ba40e681d115420c3c8bb8a3513c60e9415e8309171d056e6558d151a16109c0cb8e9a8037056c54e877d0de23d7400d8f6504b6159c7b18819062d096e00d8f651eba1e0c45880090262194c37486550eee354c4dc81cf100a3cd4550825b084e1f84674413180121df437886e90eee1914401856f10322b7409843b19046345218bcd5b1a7d056e32280088037195432986c300121df437b87890ace2f0496386171ec6356c00d80ca82930fd4420401b9eba1f9478b40098efa1bc43c4865500120064830861110321a6c0988149003615bc3af401b8012052400d86f10efa206409880570dee01442af87890c22185c83080050cae14d40ad83171c51056e004801919ea1ba4378807300ae1bdc028855f00f215dc3ad87890efa184434d815b103204c430b906100aa194c32c946903a6346c67b41498de2015c37b80510abe1e243be861119ea014c7478e4b1eb64c8c7b3401b8f121df43088cf500ae015402986551eca3bac7ab88d50d0d006667a805700a600143c186530eee2e4445886b7003215bc1d88a471d56006c31384b3300e2b5200dc0230042194c5378a8b0d462a0a00cc6b70f0622c467a805700aa014c00284ab0efa1bc400d8aa302923d4400c842d1e3a1674a3e8aba803319ec00c8005007a3d847478a371eb51ade5c88cf500ae015402986551eca3bac7ab8e410d0d195e329865514a6293c3518a4a8763015c0298cf50f0622c45c88a471d56015432a8a53149e34342fa947c80371e0c4588ace801341841d880090de2191c3be881902621bdc3c486170dd2006c2b3875b14c6195c2fe8bb08caf0ec4323800900361bc42b7877d033f206465881308037195432b819f0ac22da40cf85610de21df440c81310caa006c2fe86b70ebf209c59346b78de21df440c81310dee1e2430b8b951ecd006e378877d103204c400284ab0f1224f42d286b7030a5b2c2f7912b00351ade3298655197639aa0cfc6f10efa206409886f70f12143c00286530cae1ddc35b85fd31d62c7429a8a330ebe246c097819e9467194c32a8cbb1c551ade002865314650ec632386530caa4d6c97b86c2862f4bc441180ca80131bc4323877d103204c4002803d0dd23af47b18ad3001220543a685671e8a0ec47ab804f09e635847b2875b14c60c5c78b8eeb1a5605cc3f186b69ac34d6c97b4d0d8ca619546864d258ca6195412d842d1372189c3118d249aab3d9c37b87890c2e3d843c188b10efa17947ad85c91a1235d43128d7a9aa7195432986c30f0622c40028f5d1eca399c2d0842c95bb195432986c30f0622c40028ad3127a167465d8f6095a7195432986c319763d92567c05300ae33d45c88a471d56194c5518f1d13722b4a551cb9119ea015c02986530caa2a8c5678add12da3aaa531c0ff0a1e298a69fc7e1019532ee413825a963b209c58e4a33904e28cc49e84b3163932c60028653104e20ac6a18ded09663682216c6530caa32c4329865519750c2e216830a9a7b309c60a8c3f8966)))) (q (q (ReplayFast.packedGroup 6 0x60c18e811a8ed31084a178b8e8c3f282421389f68c1f2e3c37d82d114d911b64d986f688bb2b24626409988ba314c04c8c510c3e25bc612846d164249bc604880910065b7c2108773172e0b243078c350afa60cc9058c188c1f0264628861f100611746798c5288bb11b4590845d0c6e2fe461a445d8c1e30f45fd8c130e16251c2368b2124de302422e864b0132314430f880910065b7c2108779172e24d41648c350ed2481460c4bfb928e11b4590926f1812117404c8c51241a4c84b6f84210ef22e5c49a93d1279630d24a3c60f187a02646288947186a5b7c5cb870d24de3024164861f10061de4404842108da2c845fc896b135e1174325920518324d1c3b48c2d2dea304a4a3c8df108a11b4590926f18120264628861f12de3094c1697c91826158460c460f81324bbc628446da4de302404c8c512dbe2e5c16492ef187a1c34325861f131630d44b78c250fe2183c310846c8c1f08e404c8c510c8e17c49378c092dbe2e5c16492ef187a1c34325861f10061e444c58c3512de30943f8848908db304c2b78561041e3064398851b128e20b446e8c53268a11b45fe44898afa146463b4099813230d430797972f5e61a48d282390352304c2ca86470842309430d870f0c4e5d145b5851503ae12244ce460f8c1e4a225fcc63d0c7e30b49038c188c1f026461a8b21275a4ee4b8992dd185a13bc60c8c450c76134c419820f258e1dfc3e7861917fa4aa4b4640998ff602649378c0929d62c840cb8bf91066109c1078bfb0c1e18942b78c1297f749bc60497b5284e2ff25fcc6350c62306499c8c2c813302646294be38b8e5c84643869c97c31814a1d4bdfa28a40540f590c6965b179c5f1858531ae2cb25eec457089e32da5dac799085e4eca5d8c3f30ede623a5ccc2c90a32065c227842518861dac2084b9588a6113459b47778eee177c9f8468d8f5a00d425f868c90bb1c3c42e4ab382264f6251cc77d25410e3e338838f13721e3c559487582160574b67887490cf1dcc43349db991e049a4b1d50f29010e66a7b8398871b0e3437b48a1876a059ca42447782ea13f4b37446b860e11ac23b88a090eb176c1cd46a981c61aa42a447298a222bba110c58510e9068e051855b24b614ac64382210346543453c467b882a042cb9083cf078a276c2ed86f6897b4dbc3c9948888330b0c51c436f8cf642ba04fc43b013e1064233856f2dbe26a204fc43b01820b4c04f949284b30dbc0d593c6813f10ec12c927d05a6258c95b82b90182171411d872903b612f404f4b91980230a43f48c5296db056c3d4920b0c8e270c9de4b6b8c4e503a3b8c7c90ee12d766ef8c55171a3694be08d008973361c61484310971211e387884710012d5e2cf85f68eef1ddc98f4b55a6722d3e0088646969b06ec3ff84ba9697040c2d281269683267448484b32d392ca62fe8da2964f1ddc0b0476fa442065c227876f17b9285e9338a1680fb108c3f882c9067e01f255bc82d08a9275e21f922c852b603c02b829488ab115458e880d164d115655b987f08aa20ac609445588aa2604415882d16525b7c4eb88db2a5a2eda4ebc7c125de344c4eb8d3096530cd4107445588a2115422b8ab7087e484cc148b28963b10fcc4149819a3e26044158d2293032d2c6908981163a32b24c0d427169634844c0987f1821260668f94eb1682113c5a58d21130236ec9c48335176a34646248d1c969720c468f4afda6de22c208ac161022a2bf258ec43f08ce347c41a8d1d2e0e20c469049cd8c7625924c8ced513e10c5e18b899108fe120c88b4991862e44a424a911a82b71ea440186ed10221ea44018807087e1084786956927124f5419a85fd132253ac0ad820f139a20ac6f549cd9696083c3ca864b0fe228146278c4b1bb237041ac83f3139a15fc3dd93ee82b72c745a788350c3e28146e28ddd17e215fc382970102b61a7cbdf8cf0963b20d44168dee93232c744c88b4d106a28146f74b4d969a2d3e41a8a0519fd2d365a68835089e187cb808a0517e12d3641a882d17152646107899116962d344158b86969b083c2278b4d140a313a5a6c82b2e062fb25a5ca0519f52c76008820f13222c74a1449919b962ddc6738acd1b62065c318844f059215fc4c885191a5d2c76008864b0f2a2c746158c33163e006c6034b1d8f2a192c0088b4b305600444068b1d1626067c5e64b4b99ba2cdc0cf8cd296870f0c1fe4b27940a350258ecbd500222f6a3bac7750f0a16fa2a2c5450a7e1be2523c16b020625a42cf94b48cf717342e591a68a8718d431b8d7083cf113452340b983ce150c05c462f89a600621c8cb550cf62d541c8862f0c6e2d32586c7352a892b4e5698c8a96130114581c83123d12bf620a955107492a8e5518b4b0c5a2d5a576c8311b052b7e32587a3033d1dc63b8944a95bb069cbfc4ad5884e10c4606456588521592569cce104c6376a567c6310c6a35624f4c43713d12b262138431180d2aee4188d12954718c431a8d48813f06ac04f4aa1832e1e741ac842b100213a44ca86e328452a7621a8bf0950b0d5c5814a83940a2d0a537c8351a25294e4158cde949f20ac1074a4b97ae110c61a4a47884e5fc234ec69d16da2fea51bcb3b17122d741318b30946b30fc61349b58f8a26d2519cced05aa325a507c2d90f05184631e86108cf70e4433d432b8656) (q (ReplayFast.packedGroup 6 0x1ee00b8a6480f3005c5304077802e297a03ac01714b901ce00b92d680af005c52c4055802e259a029c0170a4d014600b8a42806b005c9264027802e00d2011c017011d008641a8b2e803b07bc7f64017802e007441585cf1552008438b8078804301ec02b8053100614a44b94017804e01440298017044e03d406a40178472035400e80230c72191403d802700ea014402980770d9600845468017137601542ce90d1202e07dc881405580a2014c87f901503ee431a010c645003a008c31c807b00ea01dcc3f8405004201544fe83f31515015603a987f00ee101401398c70c8a007401186390e6e1f042e38055157e115c502882d276215bc22a405580a2014c2fa87e521a207dc80b4023803a20341c985610ace01ec0138075004606fc06c813700aa25dc0ec40558ace03642b1801d101a01d4039805500a2014c03b823910065b7c96d87730ef610141aa83e108e20cb20dfc567002d01ee03d8335140a0072013c02700f501e603980790ac61c8c2bb40d980e601e4c23863d2869009e013807300f2191c0e288093106483431e40d5803a20ac4ea407b8b9e0072013c07302b614a4401856301a9008602b805306dd007600e802100f6005e194801715e50086a7595490e7615bc2b3807b0dca01d402b8055004e0144029807700f2036401092c70dea49c40d989bd27061e043e784030c1e14541988759069606fc32281c503824ef455583a5171e1a741788a7c837f063c02880530c8e06ec82b80150a0e1f8c57f8ae114e228744f787fd0ffe193439a83b6804303642b785670fea008c01080270a6206fc507805500a2119c19640d9a8ae55242b7856700f60144029860f01ea191449292c70f9e183c03b807508061b943fa8021004e14c43c9852d106203645618acf0d3e46c2296cabf14e228ec29689ef28ea610a307c9d910622752296cabf0afe2aa203dc07b2dbe01cc03b83550a5a015c02a8051109d14b603b807530fe101403d807300aa014c03c85772ad24c8495687730ef60f84294923131f914a603a80790a5901ee5e892ef0dca1fd4010802700ee01e42b3856f0e761c5c67285310df21b240028a24803b01d4011802700ee01e430f8a950c1e61fc97796df141a04dc2658ad926ba27cc128807b0a522c1c20296cb003901ee4f9807300ee2bec1aa833f22aa01ec81d452980ea01540298077300e2c1c202877b18fe14a231ec5630aed187e583860f106a0cd457d44898e16122230cc62513c5174e316857f0ba5183e5838831161d173e413882b15fd14b640b86068a531fa4511436f86de42ca275c7392dad11ae0d9964088bb4ef49f085bd0bca1eb41b642218c8e0704110440f904e505a189cfef03e607bc7e742658c7e18d46ef41b7a87e4a7415b87d10e865fa43008ae682371aecbc4411187da0fa404c40c381f2030a05fc11b017e249496e93b92e264eb427780590a5a06dc94b92dd275a00446fa87c50f021f3c1fe8ca10982113408841b78c8e19040e2869c823702fc9d686f500b21fdc96392ab0ee61e043bf87b50f9e112c30c8b432632086c0c7840f11b623340888c2f155a370c642933f0cee09ec126824b14d904460c780592632103c46d88cd2e6a4b749dc9713275a13bc08d8111183629d4639933f0cee098ca25827b049a35340db8b528237026465294eb28962e22088c18f00b24c6420788db119a1fc408884d3188e2b9464e933f0cee098ca25827b049a365c0db8b808223469c856863b0b9e06a45c095650f322c8a05fd2dd27725c4c9d684ef0fee302c65f8b3519ae134c05f8cf9258e4aac67e87730efe0fcc30c8b43234e18ec0d48b3a817f20d467e4059817e4ee422e846b084613ac61780bf0626183c0088111182a5c4c30f8a6d02361c0c5c780590c7633cc32392dd047a1c7462384ef23ca09942698a3523a513ae9d680be86272e3c22e846b0c3e29b416886fb09d502fe22e846b171e14a416783130c1e1cfc37d8059084602fa189c45d105a14a2088c45d171e108441183130221187e2118a088c1f108c626452993663152235c45d0a52046c3818a3d171e11ac2758823197e32d428b8cf9275a4b7466b8b350c76209467e446b88ba11ac605452988ba302c902877f241611ae235811088bb10c4213852913ee13ac22e4529886214a422ec83308b914a6213843113ee183a275cb8f0842046c30f4111971e1fdc275811b0e06108c227896f0222306c29492230ac2481c3a58c2f305e34f431e4111971e046c210854d02224bb4416845c89d7340408d870308ae2e3c51e8a6d0e0213ac53947018fee14a49118561240e1d2c6648cb519ae60bc67584b30c7b18f48e7446b9366108c218811b0e06115c51e8b8f08421fdc23882cf062632d423580590a521bec402922314da481c3a58cf90e023324be28cd719d61cbc3d284b3049a4d64aba446b88422e3c08d882d0ed233e2189c7f70a461c9c189983482231fdca4b846b06924b8c9cf936d11a6076c0c0811093672b542118d0092df2b5462a4769947a153430fca6d05a250bc39f9497128d046e21082392f5e06a4b2081d90b2a5d1432340bf8c3e108405f81a930d6046c31c8c2f084e300a05fcb8f0ed202fc05d854d0c3e108406e8a6d05a2251e38d834b3186090c184411b847229b4b2081d9005e497c09b8229044e) (ReplayFast.packedGroup 6 0x15f42438a5b14ae2ee465b870d04a20d6421482c90b361c749b4948705de0ab4090851d0166048c42c8385139222bc46188bd03324cc4910889b0cd254b4257883b10a20ee4342471d88520d64128857d0f4622e446087650d930dfc3ee8d4482430b24214835904a21c342be87a3109a210442c88ab0d5e048436482ef117222dc4a288c10eca48841bf84132a5a066c1d986850cd2214c25788368d0b1a1414146c98a3a02ca357c2c908520d64128870d0f462724558819b0165166e3578d448a3b10a404a851d0d91121e32d80410e3e1bb428c870b09661884243953d0b35121e0208bb3008e196c38f8bf10d3e1a8c1318be929be2e92020c041008e121c6a3843f310635143558d40890f2ee4376842f04a2345c023869f0f46188ca01899b1182523463594df25c10106023869f0dda1e8c0208bcb0a3e369412884350c4a500c4cd88c1291a31f4a6f92a68083011c37680410df62fcc21f8ac50c9646744fc8487126e24545008373143e1f6c5f846fb8c4212cc38587a308622004a0a899c80831bb43d1804104a2166c21789f913fe254c4aa818f015e24644638a01291a047c37d944f19511bee21f81dc808f011c37d88351a890e563188394808f011c37d865b0e02519c6d24703836e527237dc6ed0f461bec1d8870b0e06369431286f5086220044ce93312e1609341d88625086220044ce89091b3e2f2c1a582cf30ee02bc91247038df6196c380c51f2dbe1c7a37dc0470dda1beca0b8d468df7350438b96f325b62ee43828cb68deb46e4a0140478dda18843d18519008d1bb660b870b0a3230a431084b30a6e241c4a2857d0dda245caa380988ddb30a4385862109661464c2b46e5a83633fa368c2c906b212cc2cd8b0b12a2252c23d985c8d9315f416483591392104c46e88df266221148ff85a50c250a26144824a8bb32c9c9f884152779147e2808363163a293c6cf4501905a2b2c1b1c43f123d0c9628f893284fb1e5c3cc879518410026a75832500120d8c280827d0f56509c62e83ed167604f42e385d928c602fc96387810efe1b24859863b240a32fa364d3dd0576221c49245d99676317409e85c7258e191c96e877f27e22cd49028cbf08b62732280c325284e63f43b992dd2dbe61fcc03883525de2cd45d68ce7180e467c4cc432580120d8ca138c5b19fa1f241928cbd29d64b74c7e8b350ee61934b6f8baf2772337c3f7857f25de61fc4038ce9013210845d5432586c6509c62d87c9001233f4a758bd11672337c318813d064a2cd48f6844b0a021344c12869f0bb2232ca21987f013117665e88cdf251a25344a78cc725de61fc6dd89b08a0315fc2ec8921123a243c9468751129e083c19a8cc6864b15fc318851715b500261b185c70e921fec13e8831277232f428b94eb10322ce43e5863b166a2bac39a8ad706c620c43fd827d27721d2440c87cb166a32f4a758b39284e316c0048325198d09f613e8cdf06c6509c62d94eb167233f43068937122227ec2f886310fea0c943238501198e08eca06883316121084179820e84fb53ac1b194270d9220c462e8b3b275e09f2364c83119c109f613e8cc886c70d8c9c98cd719aa1b246608335106a334a364d393284e315c3de879717a233342be87ef30fe4bbcb6f8c03199e2a145d44363a72620c466a4325864a09f4299836329d6509c0b0883129d6509c59c8c5b19be18c409e862521a90586b9093f102c2057c51485bf0b7a00c404593e686c7608c2c285fd0f9a11741b185e884fb4e4c13e4363a84e105213ec32519ae53ac59d942718ba04f467086c9197e18b41b1819104fa4b7459a8b3d12c90d8e67e8c5d07da335c1b18b3a8d93335c67e94eb284e2cec62e863107da159c67c800706c7302c1fe87991e36067a192c32517a20d8c05f4325a34a1d2494d80d524e24e442988603002218142aa87490fea0d4c0478325050d0d8e2c3875f2a3e04d40c880d50946204416b836304ce1bb412583a7252a593234ec6030045128e09a81912a3e180c251425d85120972346c57b0c9a1f144be463faf02076a30fcc8d0fd23772307c2cf069611a406d92ea8beb063ca2443b194de183c55d8d150c3e183c684863f088e15fc3f785f5181e0ec4687864d284e318468983570f321dc4a758b3e8c7f2aec68a863f17a2345a31fcabb1a2a183c55b463d8366513a30fcab71a2d183e5b08d172a9234421d8cd1107622d8468b43b1aa920ec468b87cb258d0ec66898ab7076117d66888abb311234522e7c1572f71111e2fa8d83088b18f42e7861f088e2f0c2228c1f0c1e330c227970325de35fa31ec82b1b0d187e5768d851b0620d430f46398a522892307cd830c1e20c46c298831b0220a448f8d868c3f620c6c0460f887e17d65768d848b9f53ac5ac446388c64b2a2e2c437275115de0b393110289158e0bf84048a63249467986470382301200bc0170d19027e00b809e8a5b005c5314529802e2f02293c0171139141e00b989a86a7005c1a94351802e0d421b2c01706c9034600b80d0883f005c20f4131802e04c222ac0171e99101600b8a208807005c4a043b7802e3cfa137c01704dd0e4e00b86d086df005c5444355802e1cf2196c017150d0ca600b8a8085e3005c53f425b802e096a14cc01714f506fe00b829881b3005c2e240d5802e29b2047c01714d5))) (q (ReplayFast.packedGroup 6 0xcee3108a1725cd0cb640192ef0e4a2b32177c745052e47c42e7833709c6035c1964151978a537c8f885cf02a212a4b7b42cda8f2095a110c1a12e260882165cc4125de3152117cdef25de38120dfcced25de340203ac0410ade01d20ccc34b059e61da091c9b312dd01d60918075255a010203ac0750dc9048e03a81231d063402091c041013e06fc384819900fe041c091818f05de2fb45df82cd0a360b2c11742ef831e188c3848435280613a44ce86e30a3622ec9b4833f1ad9048e03f8107037e0bbc128865b05d21c2431184311002266c460899d2662513c2be864b0fde048c10789bf1945048ea27865b05d2523409142efa89e2fb41178bf0859b146c54e84e88597513c9d4818f084213a20dfc19905b201fc08380411c0635cc0df809f17e6203ca27818f171a2b04bb48dfd12724cc456341bf820e32a43f48e0483331fe4020881d00fe196c08382e903320b2c191883517e2381414181be859715f432587ef045e2fc47028ca704a210d4311835726ae1bd4aa9869f050650fc6e2422f8afa192c3f786ab045e27044a5882f232e2fca117cba5195206fe31186f4833315f432587ef17da380c107862328061bd4351899b1bee26fc1918ca282472e941178ca680ff2a9c627407580ea041c020807f02460cfc55741238082041c03a807f154e0104083807500fe2abc020810700ea01fcb80812188fe282a03fc65b05d214cc6278bed18962be457a870d00fe5e94107407f8e0a0b2421183590afa192c3f7833b067a06fc4a8807f096212bc46188bd024222ec910889b02462f249a284130d5e14740cc8859115e0bbc41d41bf867a0cec382870d08f60fc4a96812111ba12c4b4940758082041c32d82e900ea1c240df8623084e20044ca92212566266c48a80c104721584166811f03ae063c165978506b23072166c6230afa16a414ac5f10c8d06fe32d810705d201d43848623084e20044ca862910662e1a03ad6df020e010462a8075171a065c227945111be2114be4829480eb010416680c10e4e08e432385710a1e0b3c2348075062e0d1c0df856307ea08b2166d6df080e1f1a165d7a309d10a562b08d72820f196c24381071996196c38f8c290082289c14a8b5f01820b3c1a5983730ee155c96084692b090a560608ccb032e0b3c1a59877049a113c33b8da2851b069c23941078a3e0a32023c91b0a420b64a27873f08c214940d59873004d010602081070336332c14a804708c62d7a023c19b0762041c665851f1b4a1bb40208295086245c44ca92b306ce011c34f87a30c1a35f416586351a9e50fc95342cb8c12147c6d296e109710a560cd8041020e332c3768047076231f41ab851f1b4a189438585190f4610c41f49171133a266c48488c106fe5654126853d290602bc169871b2669066e37687a3033618842be84b3008e0a542d387e100825b7c70286ed0df6066a14ac62109661c2c28c8c6e850725b46fd419b820e010402386ed196e0b2c0cd86610cba0b2c3d196df1a8e0a54422899f05050a56b6f8d4704b20b2c16987f90d3e1e8c218880113362304a468c6b06ce118c9e38b49031e06bcbef84e91a0e145414a86e71a761a846a042cb8c460ee20cdc107196e15f402080470dda1e8c0cd8913122a4acc4cd82cb2dbe0a0c6a342cb8daa1c2430985f51a8d066e3d196df1a8e1c240cd8669128a266c141c4311001066eb6f8d470e1215f43d185ab0b4e192c1bd83731002266c0cd8a1e820f010402386ed0f461824083865f050626541658d172dbe351cc0a842b10010b2e1418995120a011c08386610dda197c32d8519081a4a0c243428385961bb40238041020e0a0c28c86610cbe196c2438625081a615c4ce42cb8dda011c020810705061e8c31084890dda011c1ac81070cbe198402082830f46192c3f7857d11360b2c31085190cb61f6c29b8909133a103470242cbadbe0102141d6df0f46192c68b857d0cc2197c3048d47302a10ac400899b122a169c1ac87ef0afa226c0cdc7db1a89041e37683590082011c3d1864b0fde18240cd86d70766041c68b857d11365b7c6a39815085620044cd88c10d91041e1d992b303360b2c16686e30dae1bb41ac87a30cb6166c5498a8f090e1894215840d133a266c99888c10cd20e141bf84ad02de090408381050c25090641e95e083371bb432d82410afa0ec40cd89950c1d066e120857d07621c2c28c8a8f1526160c2c086ed06b2011c3d1865b0c961fbc9109293090e18942158a1b1002104c4cd819b1182281c1c282af02de049c43688ab106e214434183af0505090637683590f46192c3f783b30482226a1d9c0410dda196c4a5899507664c74307c487081b189421588468767345c1d983b9adbe351a1d9c35908564d5a120c6ed06b2010402387a30c1248841208d172dbe351c2158709302a103440083b913360ecc4608a0684831ed4023865b0c961fbc28c870b25261a0412084870b3712cc310953d2639121e3808da484831c2c3f7864b0a324a4c39586ed25660d64023869f0f46196c312842b108e184c333899d133606640cd933111824c74334838506fe2a4c6cc84ad02de049c34c886d04f6090441b43b98c12345c63596df1a8e1c24c0a8aa116921a7ca6f8d3b0d424ed46a0860f1a0d0bbe34288508083011c37687a30cb6192c3f780410e3e) (q (ReplayFast.packedGroup 6 0x3b2417e82e1024e13f479d807705863bcc05e82e51c3502d645188570c963194b2f8e1b0a6602d2093c3ad0ca219340b18edf0502192c0068127116a24c44598e5b00720304793817d009a01ac797805b1096037c22a8f3b0fc21ad2093c0c11e4e00341e783c502c63b7c1d68e070ca21934325810b0f1e497ca7e83711d920a74a5540c1801a058c76f806b1e5e0eb4328864f0c9a192c27c81271cb6042c0b8829d1d9253f42cb80c1096d049e0358f2f09f2058c76f83ad0ca2193403680c191e622cc142400d82c63b7c0358f2f075a19443268f0705420a0445688e902ea396c0068f27016f13e4036400d9e0e058c76f82a1075a19443268281115a228c0ba8e5b02ee3b24246806b1e5e22d449881651e7621bc42b805b0a1a2bc433896c105c200cc265961d0b2e14cc06081271c36003405b41778ca2192c1bc825682eb01ac7978f07075a194432681631dbe0a8414088b51262059479d88ad10ae381c0b88f270a1a05cc92f85b10b720f44791847d1d6207040e68e991c3629a416082bd1de6218c76441738a1a28b41c782bd0ce259a20b8c3ad0ca219340b18edf050222b4474806b1e5e193c325816f89f205b625b816b8b3a3cca0b2c64d0c961f9c15784fd0d6901b6327864b0b4212da035c17f00d605940368edf079a3c1c24682af054e0aac79d8ec91de6144c57783492ad501b60b2806d1c0e0a8414e82a302d63c1c7648f3b0faa176c2ee83c50a260e220b5c2a105463c1cb318f3a82cb01b40358e5b007205fc1d6805b0ca219340b18edf009a0a0445586451d6205940b58e3d01c62104278860682d70594322806b079607620b2c645075a194432681631dbe0a0445a890100d6193c2e381570bba3cdc79584dd0a9a153c71e949713ca07520b1c3cd07aa3c1c23f8f22822f1774795804f00b6054c27b9672822711f478340b18b4a3cca056c0eb1de60acc202406d9c0e1914758806d0b6616b448183d101623c1a036c6451d62165c0358e5b075a1944326864b1e4e058c03683cd02ca3b7c0568281115a21bc47496f10cde0404a848f2a80db3c9c03686451d62165c0358e5b075a1944326864b1e0e045c0b587730ef6044c76f83dd050222b443788e9297219bc74c8f2b0bba1a9a0b5cf2700da01ac2e141179c0e0a8415782a71dbe3cec76483d307b211b2036c17f022e176ca2381651e0e01b42ed8117288e05942c4877f0f1a1de43228eb10b2e01ac72d803900b6193c325816b096e23a447a887729725bc474c800b043a21240718e3c82d70eb432884fb09e63cec79588712cea1a5471e8edf23de1e9c74c416582c607843228eb10b2e01ac72d83ad0ca2193c326864b079a3b7c0568281115a22bc43788e910ca52e4b7884b71d320034034821d018e38f2056c2a3015a3cea0b1c59700d6396c1d6805b0ca2193c326864b06e212341e68edf025621b443988ab11e20a0403784b682a7193c32685c70bba3cac27b84d880d701ac096c6451d6101b614d82ab080a3bca035c06b1e0e381c036925f0b6e16bc1e880b082270f54058c47d1e4501b60358a2d1e0e05fc2498ef305721012035c17f1c0e19ec1e283cf02ae054c09a96ca80b7381c328864d00d6016c758816d02ea05cc0b38e5b1e5e3c1c73e806d075a0f141e683cf02a63b7ca54814680db016c75881671cfa05b472d810b02e63c1c0ba8f2f00da058c703864f0c9a192c2b688752af6171c2cb85b51e56536c793405b8226016c0328e7d02ca070472d406584222aca02dc11300ca01b43278e9900b63c1c0bb816f02d23cbc72d8e7d082a15b479b81e1042e171c2ee8e3d1e56017e2a7896280b73a640588e5b02ca39f40b88f2f0226381c02d819104721dda02dce990162396c0b28e7d02e23cbc082805f00b601ac0b186510c9e04b44af88ab106e025c71e833d068e3b7a096c1132dda3cec036806b0c9a192c35981f926bd02c60898163016204b473e816b06e71914797412d839a386c20a81e1042e38f449183fb1de63b24172812c8163073470d8095022601940358163072e051c76488a510b202c4172974b1de507e615f9920828f194432581f88227019403586510c9a0eb40898f2f02e205ac0bb8e5b1cfa3c1c0e0810b078a0f341e78e991dbe0a044568857028d07e61b8839706e5051e70381cd1e66386c04a80b32c6a14cc793878f112e0e6a089c3ad00be016c03586510c9e19340898e7d02ca396c0a38edf050222b40e08384828f044c73e81691e0e059472d83ad00ca017c02d86510c9e0f1c79181c1039a3ccc74c8e1b03f2042404a8837107a215443f9635028e3c9c2e38884870b3a640848839012a0dfe0e68e1a86f7070474c437384ae3b22089c239075a017c02d806b0ca2193c32683731c7a0dec080811302163a6472d809702de20e478388ad079a0a0476f437b875a01b403581631c0e1944327864d2aaa542492a85c70bb63cac42f84d911fe22cc140837a86e701b403581631c0e193c32680ef06e65554a8492550b8e176c795885f09b223fc459834706f73b7c1e683d31e0e054c0b78e5a86e701b403581630ca2193c32680310052055408580dd1cb615340b78f07079a0f3c76f827f116a240426b8f2b0a0a106444443478ca2632a19ec21701de0ad41e6950b147e0ef4a31956d18725532083c1071b21) (ReplayFast.packedGroup 6 0x3c8c79b804f1cb615b403585c700523caa027c00b00ce3a6479b821d1c7a0004793804f1e5e13e4758805b00da23a4449854880cf0004793804f1e5e13e475880671cb6168403694e52971019e0008f27009e3cbc27c800b001a193c326864b0ada171c0338e3d04463c8c0358f2b093a23e4474816c80d700342b68eb100d603ac779850301f501ae006856d0b8e0004793804f1e5e13e40058eb11c0e01ac0c8877d0716044a033c00d0ada171c79b80011e4e013c79784f900160784758803d00b6381c328864f0c960124071806b06e2064402f8f2b0bc617843be89b907163b2478382a70599013e79b817f001a013c23a8e991d6215b472d815d0202002c0f080011e4e016c0338f2b0d9e153435480db1c79019e02d864b0162276a027c17f0016078475880011e4e193c326864b0b8e177c2ee8f371e5613cc24e88f911ce23a44328943096a14cc0148e99009e38f41118f2300ce205432140679e463a64326854d023a223c40d86891e66068430588151ba5013e0718c628053000479384f30c9a1274473800b1d62087410f8e3d1e46153c066400b9d62003420a800b1e5e58040ec400b801a105472d80011e4e016c27c85a100da23a447a892910ee17dca5c85c725523a62000c00b1de60034703850900023cbc0148eb114d2019414d8e99009e078410b8e3d01ca025c063886511ce229445783471dbe0ad415882b71e0e3b2479d817702a615b472d404f80ca4c7c3bb8415006216cc17f81dc80530004797800d1c0e08c40149601263e1ddc20a80310b660bfc0ea402983c2002c77980eb00023cbc0bf800d00b6381c328864b0052396c085856d0b6a5b3c2ed887524be3c1c1b889b9055608d444c8ec8805307840148f2b009e002c77980eb00023cbc0bf800d00b600e411a889111ee22ac03385971e6e02040ae847501e200c474c82ff012a386a040c17f0c9e19342e3815309b2137479d806f0a9e0d1c71e8edf056e223a033c05b03c208d4449886f112223dc0bf800d0c9e1934afd94b902023a640ae821d0b8e3cdc71e854f09b900a60058ef301d60004797817f001a55ec2ee89b70202042c0af85971cb60784afd40018a12002c77980671d6200a40408001017a05f402640c18c9e193427a8148817b003420a8023257e03e40ea4081807200dc72d8e1b02f203e4011400180023cec27e800b1de60ab40f0802900ce3ac4075850901823cac2508081029a008c0798e3d009211da040c05b2cea38f4024966e8003019c758800b1de60034703808100023b7c0398f2b017a030415582a51e0e3b240be824313ba202c49e8948817b381c326803900760df405e8e5b1d921a4c019838f2d81030602780eb00b6193c326884111ee13642e48f36817b00ec01b8ec90386386a039c4a10d1e53fc0394001853e0002040c1e100163bcc0338eb101d6003402d8e0700de13d479584a10d1e53fc0398edf068e22ac1884073acce1a5412484a70df100a60058ef300ce3ac401480731e760b0c0264073853613f40008edf056a01362498f0680030784075805b000238f411184811e45000602686510c9a09fc45588af1082219400080c680530a6c044808500ce3ac4284800b1de60034328864f257e05640af84151d3200a408085c71cb601cc01c8f0708aa290479d8edf09fa013404081931c7a025c41b40678a12002c779800d00b61944327817b14d2019407e829b1d32019ca3193d9082a171c01481011cb600e40398f0708aa290479d8edf09fa01340408e3d01ca025c4c940818ca214ac26d8f2a80e7396c326864b00e63cec15e87291d9202f476f40739cb63a640b2896110de51ec7994067801a019474c829b02f6002c77986510c9a086410b8f231c7a03941098865115e23ec13f8edf056a1ebc78381651e75002e00686510c9a142407f80671e0e002c758817b14d201dc012829b05723cec76f8ec90c8a3cbc0b2895f12c222ac451828102ee0ebc72d8f2304321052005c0671e0e0034005856d1cb601cc797856309820a6c15c8e9901823b22039c2310529002e0338f070a1201cc0058f2e80e703fc0bf856300ee009414d82b91e763b7c0398ec880cf0afc093400b8a1203ec72d85c70016020427e80671e75020602d8b571e65019e1f38e5b00b6381c328864b00de13d479584a11e6e53fc0338ec902ee0de445194ad1126165c2a482df064238f2033c4a10d1e19c4b0e853f0101002e2f8850901f6396c2e38e07125e249c45488ed11ee059479d80770eb2002c03784f502ee3cac76484a10d1e5874b1785448017396c327864d0016136403380e71e5605dc70d84a103863b2207dc5c701fe016c0bc850700ee008c0128f071e760a6c15c8edf1d9201cc79780f78fce13f434d816480173cbc02d8e5b1e6600e42cf8b57265224a4496800b10de4b441f7812a81e31944327815d02be04040f08837062103061198176817b0de49e24073807619343258153022e09d447f406b83c2497c2cb8b9c801b016c0b18edf001a05f41e48f2301823c9c035829b05460a7c79d8ef300e603ec07880f71d6238f470d81f113e901ae0608f27001a01ac15d80bd1de6049e28480ff0b4502f6006806b0576030479383c91e46142453484811d6101ae1d686510c9a058c76f8281115a228c0608f27001a05f40358f2f0c96))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0118067057a22b476488a318b1013601e800d1e4e00ec2da80030a12000473e804b0ca2193c45988a900ce03f40798eb11c7a024c009886510760404ba281470099004e01d803d0025018601e803b000600347938509000239f4025805b00c2218445580291de603a442588ed00c63cec033801381fa03cc7588e3d0092004cb288f2b0a9e3cda031c03d0c9a192c0364029807606140068f270a12000473e864d0a5a03fc2028025057200a2030c03d0076000c0008e7d0096016c420805d81ce04b201ec00d1e4e00ec2da81850536101477982ab055a0a947838f3b1d9219c4471403b9e5e00ec02e8e1a807700ec01b800d1e4e000473e8c65039a071c7958eb11d3213d41cc803c80bb00ec0068f27015e0174764806305760182031c03b015e01747648063001a3c9c0008e7d1c0e19443268f0700d601bc79d94c90ce200cc25284a110b662944ee8f2b0dee05cc27a803d101623fc76f88b3087901be01b805b01ed01ae01d8003001a3c9c0008e7d00961944327803102020434a648e991e76025441f816480c700347938e070536018478382af05560a8479d8ef31dbe5324018831a80c3060ca7e810d2cc2076a02ec00d1e4e142402e82a5054e3bcc78380ff0a0d017601b805b00ba3cec27e80f71e0e0184496967080c3000c0068f270a12000473e804b00b64b4454880df0a0e3bca02ec003001a3c9c0008e7d00961944327864d00ba3c1c0308eb101fa06040e087af1d323b7c08480952f8e0c12030c0370006003479380011cfa012c02d8e070092039c06085771e560eb41da80731dbd017601d8037000600347938509000239f4025805b030614a41db80771d62037c7798049018208d479580b5112500ee01b800d1e4e000473e805b1c0e1944326864b0b2e00ec70d805d1d6201240738039173a15dc11a8f2b00de13f41d68891112605042508f3b00e622ac45185332c3a3b7c764830504ae3c1c1b8840080bb00ec70d837b006e000c0008e7d009619443278109012a20e443d86a503f63cda01dc597006e000473e81c71d3200ec0e68eb08077586c03485f8807313d4abf803c806f00040388e7c8007003479380011cfa00e401d803700c2018c02e8e5b1d92386c0e68eb10092017c797806b0b2e000c038c5cb1e6d01ae0068f270072396c01d8ec9006e386c02f8f2f01f2151c326837d0a12000473e8c6504d6225ca458f2b006a31d479d85cd1e0e1f9c552405f81f214240c285b504d6008a027c6510c9e17ea01ec64f0c9a173426c400d807a3cbc325864f001a05ba01ec12d000239f401e8e5b02060034327864b00923ccc2d296bb00d212da024c001009e39f201ec03d00923cec27d805f1d6201ac78380011cfa012c02d864d0c9614b477982ad01d601c4498806d8e9e1aca035c05f1d62192c0248f3b09f606140008e7d0c9a0abc2498ef30a1e03fc202802505723b7c76487e3060a1ad449888b480bf192c327800d00923cec27d84b5039a017a024c18500ee3bcc0248f07092604b2024c64f0c96003402484b5030a100c07c805f9e6614d470d4049830a1944325806f09e63cac03b8ef300263ac402480fd115a1b644518ec904aa0b941bf4013800239f4009804f83de3cda009c0131c7a2d8c02f4013830a01dc7798513000239f402783b715de3c1c0098ede809f194432680f91c36013c76f899104fd013e07c8e1b000239f402d8695009e15ac8ca805f892e3c1a027c6952d86116c01985c72cce0eb42ac8144801b00f40008e7d11e623ac47a88b310c221dc0068eb1009e13c403784f909f613cc7978f3b1e56017c72d806701e603e471e8e1b03d627c202fc879000239f402586510c9e040c02f883703c207ac048852b1c79019e0008e7d0ca219340c283b715de3c1c21e8ede80bf000473e95e7024a0eb41b883e92dda3c1a027c00d1d6223ac43c88f5007a000473e804f1e5e019c0358e5b030a01b407580ad00be3bcc76f8e990a5a2284783406d80d6396c01e88f5009e3cbc0008e7d0096016c038829b00da3bcc15582a51e0e3b241cb95ac80db000473e804b00b623d401e80710536013c797806b1cb60614202406b91ea21dc0008e7d00b62d2c7994067800239f4025805b03d607b471e8f23063a3bcc0758071053e0c9c76f404f801a3ac447a8877000239f40278e5b02061684b78405f81ce071c70d404f91d60034758804f1d3223bc49f88e91252016c0b581c71e66386c29a862b10624c9a027c879000239f422f8f36801b23ac01e800d0c8a3cbc2d0800b1cb501260008e7d0c9a13e427d84f31e5e3cec795818901fa1ca429486d900533b7c78383051d91003647a8877000239f400694c51cb50036475803d0017000473e804b0ca2193c0e681c11c363a6404a8109106d000602d864f0c9600340008f270052396c085856d0b8e002c795957b1e5e13e4ab980291cb6042c006800b1e5655ec797800102d63c9a005c00b001a00a472d8415042e38f42b685c703c23cdc0328e9900023c9c32784f300be03841bf4029801a002c0328e9900023c9c01e86510c9e041402782171c7a012404b883711d600a2027c00d0016019474c810500023c9c02d864d28c6171c02788f908123cac2ee8f2f0b4253bc05b404f8016000479388e9005302dc1b9400b801600340338e99043e) (ReplayFast.packedGroup 6 0x4f443b788df12d622dc472888d05da0bac0968127027e4ce49058b5525ba1dcc118820b041a126c0b480c5054e61fc97788030e8200fc088842d0ce6036c26881870be612c427f4127884a1dbc45b8d4b2dc6340cc2392ef024e0262096d38930fe02645b6812793a23592092c197089e20b43a68d7101c2237c42296df17e215846a28519305a2e641ca8a830e5a37149458dfa81c34f44a2880e117e1014e3d485d513866342024d2cf00220784b6f882d024e1d346fd8d7117e20cfc5608ca708a60124bc886c500a61f4427281b7251d014e65381e11b8a057c09e90b32e86122c21c90bc8093329c8c281250fa21c0c27280490b220a4c0294127824e20b49678d70824f19fc96780110ac220b421f8d450e9a48b495786c31bde60bc28084b30506476a092c1e11b8a04f4852946327e2191a008c8330021018e13d834280230d1441a86c70e9a26a49c994270e9200446e18127025a35bc31d92cf194a1f24229874d135233f41ad806316560492031c819124a018c32387810382071482f412d8e9a26a4a138ca52726370c363920b16aa1dfc967823119fa04ac902865482570d6c229857f0c62065ca1b888b0c2d049e41a8820824b1d345998654823b01441b78133025e1eb40138051097e16ecab3869c822f20ac7014109b0d60414be9928101aa619c0d086f326de040c084860108e21b6c2f6808e822703bcad1861c8217329c4138ca4820b04142c6920525021bcc37e97d330d61d34b7a929b021209cc08e847106650426b8992070b1a62d45b485e6820b1d34c3596f5240e0684c7d92be82070194b00864682031f5446a40ff823e2ed207ec747084e10cc5d340fb86b611642bf86df072a15fcaac40f98a36134c31693c32abd03de07b8fdd21de07cc86d40f781ee3fa40f4900681ef07940ff913081e707ec0ff8fd081e343bc80381f7216503ae80291ad040a42c2001c4150006058204dc09b062a0d2c1f140e983220e32073d539260e1d6a072cacd00ea2f6a071ccd908890386221809880d701ac6f740cd81b632440668c9701c2569c64a40e19062324a06fc42700d9036e41a8c92819b20ac649403784da00dc01140c787865932012c0c7004a191a063c3610ae6034406380cd083a289431c8a9e819b070444382bb074900961b08025074a0ea40c582bb011d00960c2808f06c2036c0c280cd2e461cfc16c8331004a4eda06dc2b505620e8a066c405018f0afc4f540c187ee0fe4011405d80ba173c8f882d705b60dac53c40bf8b0a4f8437f8414810b488c408852f0a62181430180138dfa023c1a98085317a03740098340817b376403a8dea80c3018452a8dde816f3f84102907e816b02d482a8aa3088d02d646283d70c6a1382056c0ad239102ce3138625088d02c62de85892b4102b683783772359029e7da8d371f6207bc32940a387420ea41af964c812f29243e3409584021a1c5c64093881e265a020c0411a6902465b9806b16f9020628484c680ef0d44c55407390620262038c82b178d01be13b82c480db1c3c28c861880d7165c0cd40698e7e251a033c6210911018e5e880be80c3209c335405f880e28ba01bc7ad006d017623482ee80b70d7c0a84021a9d60082027c23915b90136168825c809709f455a4049a53a13943a183270abd00f631389e680770c1c57140399be201d46ef40378986149cc3c40318b0a0c3a014c5fd1659004e2898aee801b1424ad096b3098d002e69486231a85000e2c2845c8003000c7978037000239f40058e5b001a004c0018f2f006e002c72d80011cfa016c79b8f33040a07ec2cf8e3d1d3200e4051852b1e5500962b389e4802707840018f2f000239f401b800b1cb600365238f328007002c72d86451d62004c70d80e70052000c79580011cfa016c11a8f371122174411f40038026386c0008e7d0016396c0818003001a3c9c02586510c9e128479b80252c92171c0188e3d0126081498140318076003479384a10026386c79b80252c92171c0008e7d28e214cc01881e103f6279474c403b8026017470d40318016396c0008e7d00b625a40a0887b014e215c758965d2b463a62012c0011cfa002c72d81030006012c2a6855b1c7a03840498205009d004e012800d1e4e004c2cb85470016396c0008e7d0c8a3ac479b85d12c8e3cac07194710ab638f2012c0130b2e002c72d80011cfa1914758804919b5004e0058e5b000239f40098901110600944b48029809204b2012c00d1e4e31947958001004a39f2009c00d1e4e319479582ff005a004c79d84f7000239f4327864d09b200962e88f3680270034793968505c203e40058e5b000239f4b108ec90026229c439812506f23c1c0c584028027002c72d86510c960bf41298edf147e3c1a005c00d1e4e1424328864b007606142da803d0016386c2a380f900be0bfc26780231d9200c4b0c974505c2501412a94a700cd002e0068f27007616d40c28509000239f402d864b00c2002c779852d01fe01dc2028025057200a47838f3b1dbe3b2445688b309ee0ed445188811e5657fc4db83710b8e04dc080814280170184034800d1e4e00ec2da8003000239f419c80131e7613dc795965f0a663cdc026885510ae002c44980a71d6101360068f2701665a0c04a8e3d03463a62009c03d007606140068f270a121944325804d10d2)) (q (ReplayFast.packedGroup 6 0x61fc03f87a925de1824020843f310602c2020d6df00fe1ea4c3f804b25de02f42b7856731061084020882b0132038c228806b00a620ac0388d4b0da22eea038c4510c660cec2b2807080d734c45668a971ac90106c3f80bd0ace15bc03f87a90f22012c3f7860925de1fec03a8041090e03940df806b059628cc6b385192f821c4c2be82c906b20244073812d1bc9039e32687b91619038e6598ce9197a0cec6634053976e340c386873700a502f603f87a930fe012c30492ef016101fe977987f00fe601c02586090163281400880bc80ff4c84977815b00fe02c42df407f82b6201c0e78646809701fc025843f3106235a025d2ef023201fcb6f987f0096620c2108335088e038c2b780e681c7046403f96df30fe4bbc071882b16e630dc5ed8ce31bba113cb81404b81c6281402540e781ce34a2025cb73186e2f6c671804b1bb1039e04c8bd71b9a1b4466f407f82324bbcc3f807f2dbe04a40978717066a601cc418567318e5c4cc4c81c90de6039c4f298650282191c0a39613317e052441581448293029c82b837910d620ac30841478a5e1bf43bd81090c02023c14784a7198a05541448026828b2ce45a88b6515322d6a0a1d12f093245ea0a0d8c7038a260a097ca0500fd04a6c3f81219056026203fc119318e01fcb6f987f30ca4bbc4b8871f0ff6063c0d881ad025e620c0948b7d159a048411741298dca1d8c094412f80fe5b7cc3f986525de25c438f8421025e063c0948cff106a1fa467d8c5f0e2e1cfc07397c501a904a6977871f02862e6c0948b1917e2113ca2888dd266246d49d1814082871b441648b25172260e446e9331236a1a7ca6f8a2a82835fb45f4412f835a06c40c796df30fe619497789710e3e2df45668def02434bbc676987f18820d6436988db089e1fc41748a330cee093409087790af2164c4019433004e1bbc8d98de482435f14194407fadbe61fcc3292ef0ff601fc6768b7d188234d422787230a4608bc640818f0cee15bc0088c4a80ff5b7cc3f986525de25c438f8121182e15bc03f4121824261940978d4516922f74b818cb6825f619490687230a4632040e5856f0a9612ac8ff8955118e04bc5c58cff0096083a097c251106a5e7c67d4121b0ca5b7c5dc8b1917661c8cb7a8523089e2fc45e98c810f7615ec0c7876530a504664c581190836338c9778dcf2dbe61fc5ed8c37025e3764b80833f024104be08c841b19c64bbc6e7987f186e5b7c5ed8705084a0cd4c03871f0c3e3774096856f0da21a8c693411988360462096c77b08d2537cbdc8d8b1b2615d40a58402823361fc08c812d10564bbc4c584512dbe02641078dcd2e022f5a096c11925de0cd4415898b088e5b7cc418bd70132373421086d1256904664c58a528203068408c8100824f1e543cc8c3a80b70d7c02d8bc523e20a5c51c830e824b0b241ac952d0826112cbf040e381c60cd40088dca81c73734071882b019a509c6e74105ae4e0412083c0cb106220ac98741059b4220ac6d240e181c209946af89cf1ae503865b888fd1719036e3e2862e80fb49a4aaf40538592146c3f6952d07fe25ac4d3876c80931fac28b893b16d500fe28c86230afa1e742748801031e26744cd8909122a14ecb1585a8804304145a7401b839e16fa008c835105a00fc00896df30fe0264977802117e22b345e8864b0f462f5c00d8363175d006e211942727262e8400d8bce80430044977987f013200fc010842f00922f44029836300fa192c370876b306633a203ec51b085e1cc4a13939300fa113c181407d98b633a456f8cd480a702646e6804b06c6337a024c01130fe0264416803f00421fec11780491572619467f804b889e5c02024c7fb045e61fc04c8731009100fe010873100221fec01f882d17165b7cc3f898b17e202641178ab90093146c03a807d255e10fc67f403fa9d600840088bd116de146c398987f25de02645bc96df162a01f41b18b38804300fc02480211572036c008882d171608e4c3f85610c8e4bbc0ad806b020d0086024803f00224b74a758b7f16de2d4432687ef027e4ce40108b650afe482c3da96df30fe4bbc58a809916da2de4025942a809300445e88011007e20b44c58b8a807f00fc0248ab901b6481c029882d1b89036e4168d7080a7171c02481e10022631c02980db0c82584c32340db802230c4c638119130625c406d80e082331e341b48119065103861f0829101a9036e0e298be80a70044c3f8983318e078408193cd00a620b4653405387fa04f4416974308a642aa024c03f00224b3c5e88d5d2c7e112c90587b5267236a409f8c8919be01245258bd7289636ec46587b1088d01265e88cdf1aba4ce46d4813f19124d1446e88db11762334c3f812d28962e7a01fc03f0c6218dc00880491ae237142b08d4500a633fc44f850130fe275c035405380221d34227819701c2237c422919d15062ca40294049a5ba4b3c024844f032e036c99c85611b722604326872d0a3204945e78425082104962218dbb01325f046bc40dba726355a024ccbd2672335201fc049105a00fc65e8cff0ac203160048cb2807f0044092803f018a36ec5b68bba818b0314b6f8bba818b065c227813f2672482c5aa87730f6a08c4062809908862e840958bce818b1fbc1ac945111b6200c196872515d2163a01fc197089e0cfc21282c90e0e) (q (ReplayFast.packedGroup 6 0x1444b19833117c22bba009c01103ca1c5439d87f50a9a046c0a882812c82204400985308237082caa482210f764e4422587f503da07eca13828104321eb41f685d9031a05ac12b871305924d1408d88dd0e6a22ec3ef81ea831b0e4c2ba958b07fa149c30281330319046e1ad811b15a24d140bc826f02d5046e316851711ba236c48788cd077609ec08d81eb0283134c2a840ed81da0872079d65f0faa179c28581b8817706a430d86f30dfa5ebc2ca80d5234a5e5c11c89c505225f1423492c1066e53f418f4033806653ac05d4033806602ee418882717e100ce9c980f32722112c01980bb00e64b3c418820d176e2ebc318806c81e720cc2b78554817720c458a4033817653ac3a480d52722249494d8033284e4b749dc821b09de509c0a08831041a2eec58a838317c902ee4188bd680e703cc05d80730546039a05dd2cf01e5007e09a823b0c0a077c9f680bb003d03ce079842700a320c44138cfe803f04d42c4858b003e0142079c42701e600240b740f3960620cc21098370aa901ce2188072816f1b2c07980b6850710d42148200841b0a0ca138c83054e3354106939129d6112c5b282af1aae0ac40248d79010a0aac6d442b1898a0832157c20d055b159c26242ab8c6a037c2b78980854f4b3c141cdc5104e0832009c6030c0a225400941378506111a074c1d703b603a409b42a585864f7214dc29b0ae613b2151c437004905be659883102dd04260018b2c8203040408442a194aa064a14fc2d9101e2b0214ec3572fdd0a6e14d90cf0c2a435214dc29b23ce17448ee429b8c2a4782071c0e303b90076102801c852b01840f080e10c6a277a149c19b06b606da029c31317bd0106020805280c3010403041178082045a085c0410215025e0208096820f010408340e18082038204ac0410129024e0208092851f01049854039808200e2144c041093d002e020800a82470104091405980820162143c04116b90a160209734850701045694281808228da13fc041162109f6020854084eb0104336427380820f0202fc04100bd09ae0208b8e84cb01041c3425d80820c3212bc0411341095602093f284a701049fa424980822f62121c04126cd08fe020930c846b01049784233808237c2117c041190908860208b66843f010465f421d80822d4a10cc0411661085e0208dec842701045f74211808235ba106c0411b85082e0208b888403010467e41ff8082376a0fdc04116e107e60208da483e3010465441ed80822cea0f5c041170107a60208df883cf010470241e580822e120eec0411b8d07560208d00838701046fe41bf808236fa0dbc041194106c60208d6a835b01046b941a58082351a0d1c0411c0506860208bf28337010467c41938082377a0c4c0411bad061e0208df483030104224417b808231520bcc041164505de0208c4682eb0104682417380822d1a0b8c04118d105be0208cb482db01045de416b80822c5a0b4c04117cd05960208b7a82c70104699415f808236820aec04118f5056e0208d9682b301046bd411580823322066c0411a99031602087b2809b0da40264049819a643c02492cf0189033602080cd0c4e15bc00540cd819a079c96780090ade32ca066d5491b5203349678cd4819b15f4aa494eb16ca1e74a9187b5258d0126a75835b2a921cec3fa879d321e4b1c3bf87b50f964aac2258049061603343878115179e36e4213958b06961e4cc4892e90d3e4dbc4ab86dd130e1a2a08ad54929d6643c963877f0f9601240f340cd83ce2602024c3ad0c4e4814492971313022d1469c8d03255213bc1c1403d822a00f4a758b2e807b0454008820f084e00f431d80cc807b0044024820f007a03362b38c70807b0044107873b258e4b743bf87b5007a326a024c20f0c4e188c633990f191100f639a864d0fea1e742bd8597131a0d6404c815919124e5c633870f16d6145c024899516ea0b1c0a0803d2e9e03320acd37f0dae284208ac0410216113403fc041021601fc21380410fb25fc404986232f2e018203fc79d00fe0104356810b247e018203fc0410022083c2e386ad00fe11c4085813d02b215bc08a809300b21f620acc04102161ab409e847100fe1e742bd85c703ce189c413809317e2607c7404115808215bc2208093022a189c85f4155808202640aa815904c620c45ff4159808202644188c0a82ab010404c8831184d054e02086ad02a31f3c963414980820524008855517090526aa4856f02924b3c4188b3916ca2d6c5a2862703ce509c5974149a59e0104a138a36828b0104356414180822e844188ba2825f0104986866c81fb010407e412d832204d402885c2820b01040824129808237e43f98b34824f01044158cfc808f0a3402341198e7e0d4c14340fb8bfa0882073c041135103960208a1881c701045c6813d195102f623492a30522015c0d280d7243902c63d1942a812314d41d8407f94060e7c22b844f18bd01c60bf894880d71ce401186bd00ed014e6ca8dec8083014cad3804080a701043a4805300d6010494d801130fe4bbc10781272dbe2f44a1389990f7a2e54038807f180e2cdc6698af715be339a03fc7bd024e1fc403f809101f62c7cc508b768123372cb818c3280ff30acc508db080e32f545898bad179a1fbc07d406ba9d60102029c3630081012e6ab8d491972098c63640418096) (ReplayFast.packedGroup 6 0x61e38c805a83071c5402d41798696016a0adc56f00b5054e2b3805a829f15d402d414d869a016a0a5c57300b505163ad805a82534b3c0a581292a920514216414b80e60a120a2d39129d6112c14288c50c6201b400441298022016e2aa805a81bf113c06f411985ae04a200ec2070039007e220801e811b023408c40f98e6a03e2097d815051d01a616b806880cf1e840334027b076009a094c02b30e502c632580b0822f065c227937f0dc61d82085c0730b31039e11c80bd88d202f202dc0e72726016c0db8a05284e068a02dc05b021653ac0f2410b875a078450281a303ca26640df813d2722112c08592cf03360a4c1078289244606242bf8631032e50dc465865682174e4422581e5133206fc09e81b10c764a5c3e592cf041e061c14984d30e6a0fb45098153119e1f844ad97b681a704a40ad40bb8f6e1f04106409b8f8208ba02dc117041d015e02b82830131015e12e8098809f016c9c88145089e115c22980e700a201dc1b3804f00ba2b040c781c3083e06bc04d82d915821cfc3fc87d50ace61ccb9d80570516023c4f2814f0c0231e443e85ea81374e440f380e70ace0532027d3911062013c9d44077821620c40f8405d83aa513c0f8405b80b64e44073805d289e009a02ed39100a2114402e883100ed01769c8805108a204bc073805b03ce08e405d856700ba5ea40308071020e1ed43e981dd0a36070c26982790fc2278202ed39100c2039c39f805108a2079c3f8812f00b6120c23f84850472159cbd4807103ba1eec2bf805d0aea15cc069817b06b21e640c6814b044a05e43bd87870f1a060c1a5809b032b06040ed4183a22e447c0c185bf04f906360ce8353030244620bcd1ab07ca070c13d963081a70d7c060831707be052c1a9405d80a211440ee8061025e039c2b3810700e208e40f387f1090611fc24285f100ba0d7c06981051b121e5c0e1845b0d1a134c20590de81a7181403f911707ee023a02ec5f100a21fc4073817b06b20174302807f224501760f3817b0f32039c08280390d1a605c0e1405b82f24e440d3805108a201dc9c881a7025e01442288239035201840c784851062159c038856f00b605ec1ac879901a6634402e8105038615f414797850f722692069c06100e2146c41881dd020e1eec2bf856880b720c411c8061032202f4083814d1d82016c0e140bd86be0dd40ab87d5254602f415a83f9045a17bc2f480d307790536038873500c220c407c81dc825f014422886f1025d01c64ef80e50359009e0d3972b0f1a1e043bd846505ba0a3469681b50ff208e4013864700e208a2074c233034209440bd40278472053411598b72912009c07485fd25aa17920bec82b021505de415820c829b05341144169966a05dc214816882f34e440734153827a1f2446885d6824f00cc0d0405180a2049c0ea414982fa0ad4b3d413b8fa61a5a076c0ed090a04ec0768483223104ee23c80ed81da04ec248918082771264076d11b091e44d2027c04f055a079a027c1e708762fc43888437013209fc039804f171603b46ee8b05160235c42a18a150292500c4cd89951182233495992df25321d9c2c08583031e0654a278ca708a60a74a469443049e04ec120414981da37740f386251a8a15bc073404f83ce01cc0768ddd01ce013c11c81e731a2191c2b78da30be2351408ec70f007d013e0f3807301da377410693a5009e09fc6b8881301ce0a346a240ed837a0a640d980e701da0bc46a240edb0365f4c0d98079084218f45c5820d0132079c13f8533194e0ff4ba183572896232c42188bf16d60e046d1811f02c205240eb948903c501fe1a6808e80ef079c0398011041e08e403b8da3234a159c6ee8d710ade351403f881331a2083203fc1e700ee368c8d28ddd0022083c2b78d450c4a01cc20381530ace01fc678875d194e35c43c8879b04fe0104a92811d00665a1c4e986bb14cd01fe0f38ddd0c4a35c40398011041e1cfc3f5897508d20834083940d0f36154c02098171bf501de0bc807f1bba079c3ce823900e60044107873f0ade351442e8b6b031e26545a09221008203b46538647268a17fc3008bf102ca01da076c46901d905e603f8ddd03ce1e740398011041e08342b38d711026513203fc011041e101c0f3986b01760834678807e82e75e5cbca411d826a1c5439f826704da05cc2ba836f023a1e143c5889503ad05ce11d823d006d054e0f3870f289905266a281e700e608e45c5846b17060a8209fc6fd314503b611c97a92e620834065940c80270514009873b25364e440398831041a112c0a480ed16de054c08d8b2f259e2d1459c87d9069a2d6c2988605080903b60a48145002620c439d929b041a01cc2b785670eb21d5c5a280ed0c4a04fc4098dab16f21e4449c86e90ce905260a2801310621cec94d820d00e615bc5a2856701da05245b786251b5604fc49c8b7912b61c54c3e875b130a2dfa0a4c145010a052209fc79b0c961fac409857f22e203b44cd920b027e1ed49678b2f12fe0d6c59c416b8ace19149638867277a073c5f141658d82023a0a1c95d0285046ec86881880274e44009846703d9004e2b384070ade05cc07681ed041600440f2854d0a66004ca1382812a920884a138219089a05943ca864b023605acb8197bd02f215fc25181fa82371cec3fa85752b160d2c3c982cf26da)))) (q (q (ReplayFast.packedGroup 6 0x404b89928101aa5bd432380fb0c020314008814704c2023a00ac0d500560554017966d002a00bc00980d501ea00740d9804d2f8a0082026c015005e01ec06a8247149a004c07a81b30376007402d971300b2008425d81c90302072c053971d009a0bdc034813f10220364266808700a501ee0178013002a03d40d9801d00b61fdc0c8807b0042022c1e1402188e20084002407b8c8e5c4c06a802b00f600bc009801501ea016c0488a9b074d0246287826704be023c202802305ea09bc154408b8b0e0bea043c5a50121016e0aa80d50056020c06e80133206029c0dd808b2e26191c302801100b6056c26380530b4a0412017c0d505ae00543fb91a503525ebc11482270ef21e343bf8327049600bc043810f0c8d021eb88839d019100be0d481d703b20c040b94015802a4694323817f2d95005606a802f288e191a007c1110341002e0088004801305f403b4005a9d64b3c0098005047600540e781c10016003c0ad805b0fea509c1178087026a111c1d880fd21e60022043c03d07fa09ac8c7400f802a004c00282310476002c007813503da19140e081cf2e42021c106942700264e443fa803d07fa08bc1358659030e04a2043c01500260014118823b0016003c09a81cf0fea08bc135816a801f07b402d844702b60ec40598159022a04aca13815c8017016c043815b284e012c0b7800b04c6003a043c597000a07b400a86452e42509c0f692dd02a60a6c0fb404b8b2e02cc0254015802a001402bc23b00fd012e3108136802b00140cd8645002a4ef440c4015802a066c0ad801303da016c025828102a64b740a8805704e604dc069808701f203340b681752dc6087a043c013032e0024124405781660ec4418800a8097001411e823b0c8a066c0ad81ed2722016c3fa82892a6e07943c087cf054a054c0478729030e2af4c61818104d600f405a9190802b00140ad8645002607b402d81e525ba05449de946302a60a6c4c0804b041609cc35b80090e1e18d408b400f906205c2002c01303da4e4402d819b0fea056c96e81510c8e4fc40028885030a021c0e481c7021a18fc00782fb015602a444a81bb00d212ec5a68053036204d4103828d0306015c0b48535002a1a8c0b1408782a2191c00281ed27e2056c00987f501ea0614287936f0c0e083c09a8081a9120652002c1ed02a2191c9f8815b00261fd400280f526de083cbca400583da054432393f103ca1e040ad80130fea0014040855d010e59341d2803d20ae054c9ce408182b6077c302809d045e030a002c1512722016c10a81ed0c8e4fc40f2877f0ee6004c3fa81531462053c4f2820f0302001430298eb02ca00dc1584005b17e001482b8495046d016e0cd87f500b64e4440c811b03da05443b987810efe044c323855d010e031ca758013124a4fc4902971301024e740679057014e014c0dd803d0b4a0e941d881cb03dd044ea75819b10321dfc3c0877302a207b4a3189250382071482f8013259e4e443fa803d00b22d0c854920523220814089900283df14d4034d76b07b607bc0f98f6a803b0074034420b80e609ca0fbc1f704e503be0c08a50814b03bc9c8936f041600440aa814b047661b40ce827f014a0cbc5208bea8417004c30d81fd82aa0a520fbc8310419055600881528263401c8cc81fd21dd00760aa801c813f4ef42de8bf709424faa00ec01d1f9a07cc846406983ee0d72012c06908760044012406988761fe40088069047608ba034c0110412027c0348130813f10ec9d4843b05324b3c04f80610126041401e83fd0c42463c248912e841300440134203aeda2f82034c1af013e096421d82d30ff205e4120820b038e0a9c156806906ca0eaa098c29905a610ec0c487f90262083c12080a117c208ba0fbc959040507d617191eb159902e605c8229002501ae0a5806a830f06c41954155803a07d41048fc2825342a487581f72005032611c81a92f2e032411341119056084a009c011002502160c38325008d0126122956b052500f614282b300921384008803d00b74e442378084809300441428111104e20c403b812902b6319a01ec2b7259e016c00882b7033619cc1428407253610b441893910896012401e405b80b6055215bc2850567209cba1405b82222fd2013c02700b505ae0b5805a80ff01fc02d416582ca016a009c01300b50ac6b59805a810b021402d429b8536016a151c2a300b50236046805a82a3054402d40498092016a023c04700b50abe275805a80d701ac02d4147828e016a156d8d500b500de01b805a804b009402d42ab95fa016a006c00d00b506660cc805a80d301a402d42a7897a016a00bc01700b50a7640f805a85274b0402d428f9636016a146d87100b50a26293805a800b001402d4283a5d6016a140d8ab00b509fe1a9805a84f30d4402d426f8e9a37a2098c13100b509b6c2a805a84bb192402d4257944a016a128c92b00b5093eac5805a848350bc02d422f85e6016a116d8b900b508961aa805a84435dcc02d421d9162016a10dc9c700b50866c0b805a841f1e4c02d408f811e016a105d70900b5081e3c1805a83f7567c02d41edaa92016a0f5d33700b50796963805a837f1aec02d41bd8d82016a0dcc6bf00b506de1a7805a836b1d5c02d41b18eaa016a0d1c75300b5067639f805a83371cec02d418d8e72016a0c4c71b00b5) (q (ReplayFast.packedGroup 6 0x20c43cf8155037206f403880d100a60134106405380a6046a02ec01502b1014e0088073102605a2026c6470c02023a024ca45055900de009913d02bd00c605781d3131e14e200dc01108ae00c200cc50f0a12547200bc1770003004400b812b00a6035401c83fd00321eb406680d307da060c00080490b0a00dc2fe93e30026006c05f81c90556078a024c011019a005c095805301aa00e41fe80d307da056c01b80e302c2013485940378022005c013812a8003004406680170256014c06a803901521e6406983fd009200dc00c800100f202d402e80c9033e00c202ec0110f5a17f49f1814f0cb204cc1444053802e04ac06680d30072045200cc0190093009400b812a8033004400b8019054604aa01cc0110545006600c80c9020200dc008801701a603343de80a907d60d5c05e86b9139622f434f86a311920314110827b077e04e4066801701a60454c6780d48033004400b80d3015202f40808019019a1ae445e88c90256512c018c0270025006600c80b5084201e408b4019802e034c3e480a9017a1fbc2bf80b0802f033401880c9002a02d42bf8017018e00e405483590fe21e6400c80c52aca24340aa80c30a3618b439a81408033004401c80a90f3200c406487bb002a02d42bf8017018e0d643f8801901aa0a5c13682af0d3e06fc080864b1136252c8cb80bd029e01ac5f0815b06d900e600a801102aa030c01880c90092031426987350c9a00e42f880cd0f76005c06380b501b6174c0b28921017a422c0b440498032035409a8155032200c401c860309ce47c201cc01901aa0554018951d190e00e48f880c480730554061801901aa064409a8c05016a146c01880b3019a032439a84d32782134c28d87bb1242174c3f089b4806305540088017018e006406a80cd002a25d42fe98db016a038400980a9032e113c0298677023e09343ba93e30b7a1eb4074820f0142066200bc011003203541d684070ff20d9c00b983b121623640668025015200dc07483f302aa17f402e93a9010a067423082d9035e072408c9385013e09dc0a4804f22b5005e00880270022005c061863d016a032420383ad002601740ce829f08c20b640d7973b00c6031200bc0170b8a02a200bc011002e0404066863d004a02f406480b5080e0eb4104809500ba0214191818f000a031428c93bb2a82557a00bc0170022006406a8183004a1fe4c1d8461289e0b649d485c50356072411297c5052209840248031036e0dba00bc011030618f4012801901aa056c0ce983b043a1184a2785c526ea04640d780168033005406680190192049c00980e70156031c01c80bd0592022c00c80c9024e004c11c80b5003a0014054818106b20494b6d88db031e230407f81d8807302d400c80c9007202ac063801d024e004c2cb815701e608e400287970afa04349eb80a9025e46740c784692f5104be0088359126e50cc10c80c4824f02d401c80ab018e007409780050f2e15f42cb81e1305a5b8c0a88937024e0d7c48a844129f102ae00880ab010a0012055c011026e14cc1b387f90072060c00c80c9016a067410e82d9053e513c23097c5015603140c781ab0f724674112893901865db49c2895b0e6a25ec33c41378022006406487d50072060c2cb853304b60094c1d87f92ad60b64a2781eb04ba1e249cf40398022165c01c82a3018e004405a85970032032401c801d000a14640978101053a02f4b7180e700250066008815b0b8e165c09b80b3019a1eec05a8005025e477c00c8100816700440a9805a8033004400c81530185006600880db00320314268818d037e04ea04dc7c30135012e059804b012d0596008816502d3056c0024165802a001c00fc0610c420412003c01f026a1104003814b011e09e413496b703f60e8208dc01500c1022e039811a80bf08fc02f80c68017002c04540878016021a02dc00b00b5014e0058052809b002c0264037801600da010c00b0041003e005800e8013002c00441278016049a0b1c00b03f9038e00580e280bb002c02e40e9801603a203bc00b00ed0576005829480a3002c028415980160a82020c00b008101860058060812f002c04b41078016041a070c00b01c10416005810480e3002c038409580160252097c00b025d00e6005803880eb002c03a41238016048a0a8c00b050d051e0058b90827f002c2a1413d80161ac209bc00b04f904ae00582748253002cac4405f8016017a065c00b0195046e0058254822f002c129411580161fa2089c00b05a904460059726821f002c1c8410d8016090a080c00b046503f600587d681f7002c23840f9801635c207ac00b19fd03660058ddc81ab002c0fc40d3801607c2066c00b03cd032600581dc818f002c0ea40c58016070a061c00b035902f600581a0816b002c0c940a9801605ea053c00b17e102760058da281270f1c15640918376071405b408d827a0832045c217105608ca043c10700c101f612780ee80f70264211820080d302f411f405b846a06b40ee862d0541016603e97b480a705ec3cc81d506b2048c5d8404d802a0252002c005009a002c0d24005812620cc002404d901a024a017c02f00e600dc007842f024100de039817b085e0682017d2cf04d5003600680372b410086030804302090076008815a802b004400a815504720354015986d047602340474015802a) (ReplayFast.packedGroup 6 0x21144d6873303d21f440a9821b00e20cec005401b80360444008801b104e05644188073003a001402281530195006e00e8005020a01840088153000220ac02d894f108a26b401282110002006c0104025800220ac028821100021144010c0bb319100260108601031618140c28009000202ec00a801d000a000c4f4810500c220ac028801f02aa08442288042801300544138011000600244f6844100661c4401080730c0a180409e81591062083404e862310022654959980502a603e2010c23b0c8d003e28b844f0fe2000400780bb0e6e262438982c907fe269a004c23b0012191a001c0030132048441880008013000c30280090242051a00bc0870b81002611d86010c0a06140c589e90012108400885f102b6054c0028015002e008408e80608043012c000809b00be008407240178222025a004c185031608ec04484c9074a028c3c381df05f2005a001c011001200c41b88003049e09aa001c00908424ea40014009802201040044017802200a2004c0110012000c0ad800502aa005c3fc863d05b2513c013801f035e009401b8250804b004403f8203040d005e00883710302056c0048017004a29dc0a68005011e04cc00a801e804b004400b8371030200c40ad800304ae053c0a580ef004a0a2c01a84c8804b00440ce800306e20a4c1988469006e020200bc01100a20dc40c08155033a000c01882390476004c0a5808f04fe0a2c00a8257066201840ae8037032e43d2004c0110012004c00b8179004e0dc40c0826b000611a402791b6802f004401880090026000c234802704720dc4127818101d9002600880250062095c0088017000600241e683c9004a0a4a004c011001200541b88153005607340e7824102ba00bc8e4402b804a050a004c011004a0784001802b0012094401b944e80130044004402b8022054c00a815d015900960088057004900a60ad81b503461baa012c6470022005c0bf80250bfe09fa012c01703c205fca22972100060dc417381d9289e060200bc011002e00ac15f81e106e2053c0a581b5005200dc155817903020092014c0110056005c0a58055029e141c0ad837109be19f40148a51082e03ba015c011002e000c018802b04ae00440498282805700440f08153029e00dca4b80dd005a00ac0088003289e067400b803106e2093c0a2818104d609c40c1828f002a058c01d4025806a03440ec40178022005c0f0800300620dc40128153029e00dca4b80dd033a093ca27802d005605140c08183051e00540b1827703e900960018025002d00de008815313c9009618e8318802f005c0128371005200dc0c0826b201500de33e8461000500a60088178804b050c00bc015012202dc0e08163015900260188371049e0602001c371007a0ff40188003002e00440ad800502a608e432295a300ca004c00a80eb0012057400f91b12166042404640178022000c0a7815306e200f41fe801700264e740819056802f004432385f1002a01840a980710006063c0ad800506e200f41fe81a7002e46b40438633227a000409481230239005e008800900a2044c0ad800502a601c428b806106e2007c31285fd00f6041c02c80168007004401480250006053c0ad8371006200dc89e822724be082403e40378022009401380110052000c0a7815b06e200f41fe8031049e060413580ef21d6449c801856d09aa059c85440298022056c0188029049e5222014c025006e088c00a800306e200f41fe81d70052191c2da8048805300440018025006e088c00a815b000a0dc401e83fd009a00440a980870c8e00a4024404d9f4a46b429a91a0809300440eb815b000a033c00f85c71f4642c48978b9321d900960088003006e056c0a7815306e200f41fe803101f60094024831d2c8a0c9c06e82ab03ae00ac0c18277058a023c0998015000a007c0a1404981ee004a001c011006e056c0a5815306e200f41fe8031047208ec32280d1002603ec0ce802504fe05140c18049009a1054001982f20aa0412026c01502ba03c2024c23900620dc4c368327005601ba01bc01102a60dc401e83fd006e08e400980a5002a057409840378022054c1b8803d07fa02e401b8013082a1b3407b4037802208ac0ad803106e2093c01b40418062093a01bd48903b6009c0c04031802205540388041000220ac34f8031037e07a400a81ff0c66146c3df81bd03061cdc1b8808f006e014403d815b08a223840028013276226d40af913d041900de008863301061a7c01382d9043a006c9b687331356256c4bc815b04f60122018c0110082000441581550d3e002c018800f0e0a465c9a4805112960024013829f134618f407081e900361cca018c15500e21a7c020801d000a145c00587a3000220ac1b8802500a201ec228804d006226ac9a3820d002a07fc19d8935006d00c600882cf02f20624385869f266224248da86650cc6057c12684ab03320c245f0803103a258f42fe801500b61702026c011059e05e40c4870b0a2e000446e896b266224244d791b50cca4d1c0af824d041a17f40cc8031061101060aa80710082011e00e80048083010441380730f3e204c02e404180220134418882702aa1a7c1b88041041a005406c8075227a004c09f8053014e1c1437a934900a2189403b80470009014e4188827002a0364012801d00a2037c002404d8022))) (q (ReplayFast.packedGroup 3 0x9fc008800131b6054c3228441086e00540028265002d00160088015000204d4004808f157a095c301800502a6053c322800b0322636c2738061020e3c0c2e082bb056a0304125822d01fa1c8415680d70259002e21b800100a2004c227801500c2110421098db021e01c4036800e80030054008801b004200940a992310be208e40ad80050002000c0828061003e01c44158191041201a4033804300161ed43df821b03d100960108073104e056408880110472056c002870f246217c401f40218042004c001810500c2209c4188039021603d2010c0470022004c0008457003614cc001810500c220ac0c88637129e) (q (ReplayFast.packedGroup 1 0x44000800527da162409a92b92a3a053c004801900462af400e800c800b000409a8005003a1914003920f0d22077a002c01102b6004400086030012) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37170 : (runProg 6 (evenMask 217) (s37170,get4 s37170 0) p37170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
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
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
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
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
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
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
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
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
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
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h87 h96 h104 h110 h111 h112 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37170 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3183,Z6980,(R u1 Z4 1)⟩,⟨Z721,Z4282,Z721,Z721⟩,⟨(R Z1444 u124 124),Z5326,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u112 Z2275 112),(R Z5870 u124 124),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨(R u68 Z167 68),Z3428,(R Z7185 u111 111),(R u68 Z167 68)⟩,⟨Z941,Z4566,Z941,Z941⟩,⟨(R u32 Z1614 32),Z5477,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2618,Z6197,Z2618,Z2618⟩⟩,⟨⟨Z387,Z3651,(R Z7388 u110 110),Z387⟩,⟨Z1119,(R Z4725 u124 124),Z1119,Z1119⟩,⟨(R u68 Z1848 68),Z5586,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2753,(R Z6482 u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z583 68),Z3839,Z7643,(R u68 Z583 68)⟩,⟨Z1311,Z5049,Z1311,Z1311⟩,⟨(R u57 Z2100 57),Z5764,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2938 121),Z6749,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3263 u111 111),Z7041,(R u65 Z24 65)⟩,⟨Z745,Z4366,Z745,Z745⟩,⟨Z1500,Z5376,Z1500,Z1500⟩,⟨Z2353,Z5998,Z2353,Z2353⟩⟩,⟨⟨(R u65 Z208 65),Z3488,Z7231,(R u65 Z208 65)⟩,⟨(R u4 Z978 4),Z4606,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1689 65),Z5504,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2667,Z6274,Z2667,Z2667⟩⟩,⟨⟨Z450,Z3721,(R Z7430 u110 110),Z450⟩,⟨(R u87 Z1165 87),(R Z4949 u124 124),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u117 Z1903 117),Z5678,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2786 117),Z6528,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z623 u14 14),Z3879,(R Z7709 u111 111),(R Z623 u14 14)⟩,⟨Z1335,(R Z5099 u124 124),Z1335,Z1335⟩,⟨Z2151,(R Z5786 u124 124),Z2151,Z2151⟩,⟨(R u57 Z2954 57),Z6827,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3327,Z7095,(R u68 (R u65 Z63 65) 68)⟩,⟨Z833,Z4420,Z833,Z833⟩,⟨(R u78 Z1543 78),Z5407,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2423 u48 48),Z6070,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u78 Z274 78),Z3566,(R Z7262 u111 111),(R u78 Z274 78)⟩,⟨(R u68 Z1015 68),Z4642,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1749,Z5542,Z1749,Z1749⟩,⟨Z2705,(R Z6340 u111 111),Z2705,Z2705⟩⟩,⟨⟨Z515,Z3749,(R Z7458 u111 111),Z515⟩,⟨Z1198,Z4993,Z1198,Z1198⟩,⟨(R u104 Z1954 104),Z5704,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2843 117),Z6574,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z679 78),Z4082,(R Z7751 u111 111),(R u78 Z679 78)⟩,⟨Z1367,Z5148,Z1367,Z1367⟩,⟨Z2186,Z5813,Z2186,Z2186⟩,⟨(R u57 Z3011 57),Z6901,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3382,(R Z7133 u110 110),(R u4 Z150 4)⟩,⟨Z894,Z4518,Z894,Z894⟩,⟨(R u87 Z1590 87),Z5444,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2576,Z6138,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z335 4),Z3596,(R Z7303 u110 110),(R u4 Z335 4)⟩,⟨Z1076,(R Z4700 u124 124),Z1076,Z1076⟩,⟨Z1803,Z5564,Z1803,Z1803⟩,⟨(R u53 Z2732 53),Z6410,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z545,Z3794,Z7523,Z545⟩,⟨(R u121 Z1268 121),Z5021,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z5731,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨(R u57 Z2918 57),Z6682,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z705,Z4128,(R (R Z7827 u110 110) u111 111),Z705⟩,⟨Z1391,Z5181,Z1391,Z1391⟩,⟨Z2230,(R Z5854 u124 124),Z2230,Z2230⟩,⟨(R u64 Z3069 64),(R Z6928 u110 110),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3208 u110 110) u128 128),Z6990,(R u1 Z8 1)⟩,⟨Z725,Z4308,Z725,Z725⟩,⟨Z1450,(R Z5337 u124 124),Z1450,Z1450⟩,⟨Z2295,Z5954,Z2295,Z2295⟩⟩,⟨⟨(R u68 Z171 68),Z3446,Z7191,(R u68 Z171 68)⟩,⟨Z945,(R Z4578 u124 124),Z945,Z945⟩,⟨(R u32 Z1618 32),(R Z5485 u124 124),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2634,Z6214,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z398 1),Z3675,Z7398,(R u1 Z398 1)⟩,⟨Z1124,Z4729,Z1124,Z1124⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5663,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2758 53),Z6494,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3858,(R Z7685 u111 111),(R u68 Z590 68)⟩,⟨Z1316,(R Z5054 u124 124),Z1316,Z1316⟩,⟨(R u121 Z2117 121),Z5774,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2942 121),Z6762,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3269 64),Z7059,(R u65 Z28 65)⟩,⟨(R Z754 u111 111),Z4382,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1505,Z5381,Z1505,Z1505⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z6018 u111 111),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R u65 Z218 65),Z3495,Z7238,(R u65 Z218 65)⟩,⟨(R u4 Z986 4),(R Z4612 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1700 65),Z5508,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2672,Z6294,Z2672,Z2672⟩⟩,⟨⟨(R Z465 u14 14),Z3726,Z7435,(R Z465 u14 14)⟩,⟨(R u87 Z1174 87),Z4954,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u117 Z1911 117),(R Z5684 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2805,Z6538,Z2805,Z2805⟩⟩,⟨⟨(R u78 Z629 78),Z3883,(R Z7723 u110 110),(R u78 Z629 78)⟩,⟨Z1339,Z5106,Z1339,Z1339⟩,⟨Z2159,(R Z5793 u124 124),Z2159,Z2159⟩,⟨(R u121 Z2978 121),(R Z6845 u111 111),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3351,Z7111,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z849 65),Z4482,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1548 u96 96),Z5411,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2507,(R Z6090 u111 111),Z2507,Z2507⟩⟩,⟨⟨Z303,Z3572,Z7270,Z303⟩,⟨(R u53 Z1032 53),Z4673,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1761,Z5549,Z1761,Z1761⟩,⟨(R Z2716 u124 124),Z6361,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z523,Z3763,Z7469,Z523⟩,⟨(R u87 Z1211 87),Z5001,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u104 Z1966 104),Z5708,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6594,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z684 78),Z4092,(R (R Z7763 u110 110) u111 111),(R u78 Z684 78)⟩,⟨Z1373,Z5155,Z1373,Z1373⟩,⟨Z2194,Z5823,Z2194,Z2194⟩,⟨(R u57 Z3015 57),Z6906,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3388,(R Z7149 u111 111),(R u4 Z154 4)⟩,⟨Z901,Z4530,Z901,Z901⟩,⟨(R u87 Z1596 87),Z5452,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨Z2585,(R Z6158 u111 111),Z2585,Z2585⟩⟩,⟨⟨(R u4 Z346 4),Z3629,(R Z7340 u111 111),(R u4 Z346 4)⟩,⟨Z1093,Z4706,Z1093,Z1093⟩,⟨Z1814,(R Z5574 u124 124),Z1814,Z1814⟩,⟨(R u117 Z2738 117),Z6430,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3800,(R (R Z7561 u110 110) u111 111),(R u4 Z554 4)⟩,⟨(R u121 Z1276 121),Z5028,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R Z5747 u124 124),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u57 Z2922 57),Z6713,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z709,Z4158,(R Z7846 u111 111),Z709⟩,⟨(R u32 Z1395 32),Z5186,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2238 u111 111),Z5858,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3076,Z6935,Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 Z3219 64),(R Z7006 u111 111),(R u1 Z14 1)⟩,⟨Z732,Z4326,Z732,Z732⟩,⟨Z1471,Z5354,Z1471,Z1471⟩,⟨Z2319,Z5970,Z2319,Z2319⟩⟩,⟨⟨Z175,Z3469,Z7195,Z175⟩,⟨(R u87 Z954 87),Z4586,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5495,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2646,Z6234,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z422 65),Z3686,Z7409,(R u65 Z422 65)⟩,⟨Z1128,Z4907,Z1128,Z1128⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5668,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2762 53),Z6502,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z611,Z3866,(R Z7694 u111 111),Z611⟩,⟨Z1325,Z5076,Z1325,Z1325⟩,⟨(R u121 Z2125 121),Z5778,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,(R Z6790 u111 111),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R u32 Z3277 32) 64),Z7068,(R u65 Z32 65)⟩,⟨Z758,Z4390,Z758,Z758⟩,⟨(R u32 Z1513 32),Z5389,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2414,Z6038,Z2414,Z2414⟩⟩,⟨⟨(R Z249 u14 14),Z3503,(R Z7244 u110 110),(R Z249 u14 14)⟩,⟨(R u68 Z999 68),Z4620,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1726,Z5527,Z1726,Z1726⟩,⟨Z2683,Z6309,Z2683,Z2683⟩⟩,⟨⟨(R u78 Z478 78),Z3732,(R Z7441 u111 111),(R u78 Z478 78)⟩,⟨(R u87 Z1178 87),Z4964,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1919,(R Z5695 u124 124),Z1919,Z1919⟩,⟨(R u53 Z2809 53),Z6550,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3954,(R Z7730 u111 111),(R u78 Z634 78)⟩,⟨Z1347,Z5113,Z1347,Z1347⟩,⟨Z2171,Z5803,Z2171,Z2171⟩,⟨(R u121 Z2982 121),Z6884,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3357,Z7116,(R u68 (R u65 Z115 65) 68)⟩,⟨Z882,(R Z4502 u124 124),Z882,Z882⟩,⟨(R u32 Z1557 32),(R Z5415 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6114,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u87 Z310 87),Z3579,(R Z7284 u111 111),(R u87 Z310 87)⟩,⟨(R u117 Z1056 117),(R Z4682 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1765,Z5554,Z1765,Z1765⟩,⟨(R u53 Z2722 53),Z6374,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z531,Z3780,(R (R Z7483 u110 110) u111 111),Z531⟩,⟨Z1221,(R Z5009 u124 124),Z1221,Z1221⟩,⟨(R Z1998 u40 40),Z5717,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2882 u40 40),(R Z6618 u111 111),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u78 Z692 78),Z4108,Z7774,(R u78 Z692 78)⟩,⟨Z1379,Z5163,Z1379,Z1379⟩,⟨Z2207,Z5830,Z2207,Z2207⟩,⟨(R u121 Z3039 121),(R Z6913 u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3415,(R Z7170 u111 111),(R u4 Z158 4)⟩,⟨Z911,(R Z4544 u124 124),Z911,Z911⟩,⟨(R Z1602 u96 96),(R Z5461 u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2602,Z6174,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z366 68),Z3637,Z7351,(R u68 Z366 68)⟩,⟨Z1103,Z4714,Z1103,Z1103⟩,⟨Z1818,(R Z5578 u124 124),Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z6450,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3806,Z7589,(R u4 Z561 4)⟩,⟨Z1288,Z5034,Z1288,Z1288⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z5751 u124 124),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R u57 Z2929 57),Z6719,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z713,Z4186,Z713,Z713⟩,⟨(R u32 Z1406 32),(R Z5191 u124 124),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2242,Z5862,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6941,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3258 u111 111) u128 128),(R (R Z7031 u110 110) u111 111),(R u1 Z18 1)⟩,⟨Z737,Z4349,Z737,Z737⟩,⟨Z1495,(R Z5370 u124 124),Z1495,Z1495⟩,⟨(R (R Z2344 u110 110) u111 111),Z5986,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩⟩,⟨⟨(R u1 Z192 1),Z3473,Z7200,(R u1 Z192 1)⟩,⟨Z967,Z4598,Z967,Z967⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5499,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2661,Z6253,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z430 65),Z3713,Z7424,(R u65 Z430 65)⟩,⟨(R u87 Z1161 87),Z4920,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u53 Z1879 53),Z5674,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2782 117),(R Z6519 u110 110),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z618,Z3875,(R Z7702 u111 111),Z618⟩,⟨Z1329,Z5086,Z1329,Z1329⟩,⟨Z2137,Z5782,Z2137,Z2137⟩,⟨(R u57 Z2950 57),Z6816,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3319,Z7080,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u112 (R u78 Z788 78) 112),(R Z4410 u124 124),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1533,Z5403,Z1533,Z1533⟩,⟨Z2418,Z6054,Z2418,Z2418⟩⟩,⟨⟨(R Z254 u14 14),Z3530,Z7252,(R Z254 u14 14)⟩,⟨(R u68 Z1008 68),Z4634,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1738,Z5533,Z1738,Z1738⟩,⟨Z2692,Z6322,Z2692,Z2692⟩⟩,⟨⟨Z493,Z3738,(R Z7450 u111 111),Z493⟩,⟨Z1182,(R Z4976 u124 124),Z1182,Z1182⟩,⟨(R Z1947 u40 40),(R Z5699 u124 124),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u117 Z2833 117),(R Z6558 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z639,Z4066,Z7743,Z639⟩,⟨Z1359,Z5137,Z1359,Z1359⟩,⟨Z2182,(R Z5808 u124 124),Z2182,Z2182⟩,⟨(R u57 Z3001 57),Z6889,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3375,(R Z7124 u110 110),(R u4 Z144 4)⟩,⟨Z889,Z4510,Z889,Z889⟩,⟨Z1565,Z5427,Z1565,Z1565⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6126,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u87 Z323 87),Z3591,Z7295,(R u87 Z323 87)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4692,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1789,Z5560,Z1789,Z1789⟩,⟨(R u53 Z2726 53),Z6394,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z540,Z3787,(R Z7509 u111 111),Z540⟩,⟨(R u57 Z1242 57),Z5013,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2009 104),Z5723,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2904 104),(R Z6642 u111 111),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4116,(R (R Z7812 u110 110) u111 111),(R (R u78 Z701 78) u110 110)⟩,⟨Z1387,Z5170,Z1387,Z1387⟩,⟨Z2215,Z5834,Z2215,Z2215⟩,⟨(R u64 Z3057 64),Z6918,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3422,Z7179,(R u68 Z163 68)⟩,⟨Z916,Z4552,Z916,Z916⟩,⟨(R u64 (R u32 Z1610 32) 64),(R Z5470 u124 124),(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2609,Z6189,Z2609,Z2609⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3644,(R Z7366 u110 110),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1114,Z4719,Z1114,Z1114⟩,⟨(R u4 Z1833 4),Z5582,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),Z6462,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3830,Z7636,(R u68 Z574 68)⟩,⟨Z1302,(R Z5044 u124 124),Z1302,Z1302⟩,⟨Z2083,(R Z5758 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2933 121),Z6736,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z717,Z4270,Z717,Z717⟩,⟨Z1423,Z5318,Z1423,Z1423⟩,⟨(R Z2267 u48 48),(R Z5866 u124 124),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6956 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3205 u110 110) u128 128),Z6982,(R u1 Z5 1)⟩,⟨Z722,Z4290,Z722,Z722⟩,⟨(R (R Z1445 u96 96) u124 124),Z5331,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u112 Z2279 112),Z5871,(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨(R u68 Z168 68),Z3430,Z7186,(R u68 Z168 68)⟩,⟨(R Z942 u23 23),Z4568,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5478 u124 124),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2620,Z6198,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z389 1),Z3660,(R Z7389 u111 111),(R u1 Z389 1)⟩,⟨Z1121,(R Z4726 u124 124),Z1121,Z1121⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5660 u124 124),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2754 53),(R Z6484 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3840,(R Z7649 u111 111),(R u68 Z586 68)⟩,⟨Z1312,(R Z5051 u124 124),Z1312,Z1312⟩,⟨(R u57 Z2102 57),(R Z5765 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2939 121),Z6750,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u64 Z3265 64),Z7048,(R u65 Z25 65)⟩,⟨Z748,Z4368,Z748,Z748⟩,⟨(R u32 Z1501 32),Z5377,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2354,Z6002,Z2354,Z2354⟩⟩,⟨⟨(R u65 Z212 65),Z3489,Z7233,(R u65 Z212 65)⟩,⟨(R u4 Z980 4),Z4608,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1692 65),Z5505,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2668,(R Z6278 u110 110),Z2668,Z2668⟩⟩,⟨⟨Z456,Z3722,(R Z7431 u111 111),Z456⟩,⟨(R u87 Z1167 87),Z4950,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u117 Z1905 117),Z5679,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),Z6533,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3880,Z7710,(R u78 Z626 78)⟩,⟨Z1336,Z5100,Z1336,Z1336⟩,⟨Z2153,(R Z5787 u124 124),Z2153,Z2153⟩,⟨(R u57 Z2955 57),(R Z6835 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3331,Z7105,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z840 65),Z4470,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1544,Z5408,Z1544,Z1544⟩,⟨(R Z2426 u48 48),Z6074,(R Z2426 u48 48),(R Z2426 u48 48)⟩⟩,⟨⟨Z277,Z3568,Z7267,Z277⟩,⟨(R u68 Z1016 68),Z4644,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1752,Z5543,Z1752,Z1752⟩,⟨(R Z2713 u124 124),Z6342,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z517,Z3753,Z7461,Z517⟩,⟨(R u32 Z1200 32),Z4994,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1957,(R Z5705 u124 124),Z1957,Z1957⟩,⟨(R u117 Z2844 117),Z6582,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4086,(R Z7759 u110 110),(R u78 Z680 78)⟩,⟨Z1368,Z5149,Z1368,Z1368⟩,⟨(R Z2187 u110 110),(R Z5814 u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z3012 57),Z6902,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3384,(R Z7134 u111 111),(R u4 Z151 4)⟩,⟨Z895,Z4520,Z895,Z895⟩,⟨Z1591,Z5445,Z1591,Z1591⟩,⟨Z2581,Z6142,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z339 4),Z3613,(R Z7304 u111 111),(R u4 Z339 4)⟩,⟨Z1087,Z4701,Z1087,Z1087⟩,⟨Z1805,Z5565,Z1805,Z1805⟩,⟨(R u53 Z2735 53),Z6414,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z546,Z3795,(R Z7527 u110 110),Z546⟩,⟨(R u121 Z1270 121),Z5023,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2059 104),Z5738,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u57 Z2919 57),(R (R Z6690 u110 110) u111 111),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z706,Z4134,(R Z7828 u110 110),Z706⟩,⟨Z1392,Z5182,Z1392,Z1392⟩,⟨Z2235,Z5855,Z2235,Z2235⟩,⟨(R u64 Z3070 64),(R Z6929 u111 111),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3209 u110 110),(R Z6997 u110 110),(R u1 Z9 1)⟩,⟨Z728,Z4310,Z728,Z728⟩,⟨Z1459,Z5338,Z1459,Z1459⟩,⟨Z2299,Z5958,Z2299,Z2299⟩⟩,⟨⟨(R u68 Z172 68),Z3462,Z7192,(R u68 Z172 68)⟩,⟨(R u87 Z948 87),(R Z4580 u124 124),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5486,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2635,(R Z6218 u110 110),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z415 65),Z3677,Z7399,(R u65 Z415 65)⟩,⟨Z1125,Z4730,Z1125,Z1125⟩,⟨(R u68 Z1859 68),Z5664,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2759 53),Z6496,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3859,Z7688,(R u68 Z592 68)⟩,⟨Z1317,(R Z5055 u124 124),Z1317,Z1317⟩,⟨(R u121 Z2119 121),Z5775,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2943 121),Z6771,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 (R u32 Z3271 32) 64),Z7060,(R u65 Z29 65)⟩,⟨(R Z755 u111 111),Z4384,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1507,Z5386,Z1507,Z1507⟩,⟨(R (R Z2374 u14 14) u48 48),Z6022,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩⟩,⟨⟨(R u65 Z219 65),Z3498,Z7239,(R u65 Z219 65)⟩,⟨(R u4 Z987 4),Z4614,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1712,Z5522,Z1712,Z1712⟩,⟨Z2677,Z6298,Z2677,Z2677⟩⟩,⟨⟨(R Z466 u14 14),Z3727,Z7436,(R Z466 u14 14)⟩,⟨(R u87 Z1175 87),Z4960,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u117 Z1913 117),Z5685,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2806,Z6541,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z631 78),Z3884,(R Z7724 u111 111),(R u78 Z631 78)⟩,⟨Z1340,Z5109,Z1340,Z1340⟩,⟨Z2161,Z5794,Z2161,Z2161⟩,⟨(R u121 Z2979 121),(R Z6859 u110 110),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3352,Z7113,(R u4 (R u1 Z90 1) 4)⟩,⟨Z859,Z4492,Z859,Z859⟩,⟨Z1553,(R Z5412 u124 124),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6094,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z304 u23 23),Z3574,(R Z7274 u110 110),(R Z304 u23 23)⟩,⟨(R u53 Z1041 53),Z4674,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1762,Z5550,Z1762,Z1762⟩,⟨(R Z2717 u124 124),Z6362,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z525,Z3775,Z7472,Z525⟩,⟨(R u87 Z1212 87),Z5002,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z1975 u110 110),(R Z5714 u124 124),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6602,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z686 78),Z4098,(R Z7766 u111 111),(R u78 Z686 78)⟩,⟨Z1374,Z5156,Z1374,Z1374⟩,⟨Z2196,Z5824,Z2196,Z2196⟩,⟨(R u121 Z3036 121),Z6907,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3390,Z7156,(R u4 Z155 4)⟩,⟨Z903,Z4534,Z903,Z903⟩,⟨(R u87 Z1597 87),Z5453,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2598,Z6162,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z351 4),Z3632,Z7343,(R u4 Z351 4)⟩,⟨Z1098,Z4708,Z1098,Z1098⟩,⟨Z1815,Z5575,Z1815,Z1815⟩,⟨(R u117 Z2739 117),(R Z6434 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3801,Z7567,(R u4 Z555 4)⟩,⟨(R u121 Z1277 121),Z5030,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u104 Z2066 104),Z5748,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u57 Z2926 57),Z6714,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z710,Z4169,(R (R Z7849 u110 110) u111 111),Z710⟩,⟨Z1398,(R Z5187 u124 124),Z1398,Z1398⟩,⟨Z2239,Z5859,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6936,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3220 64),(R Z7012 u110 110),(R u1 Z15 1)⟩,⟨Z733,Z4330,Z733,Z733⟩,⟨Z1472,(R Z5360 u124 124),Z1472,Z1472⟩,⟨Z2320,Z5974,Z2320,Z2320⟩⟩,⟨⟨(R u1 Z176 1),Z3470,Z7197,(R u1 Z176 1)⟩,⟨(R u87 Z956 87),Z4587,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u32 Z1623 32),(R Z5496 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2648,Z6238,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z424 65),Z3707,Z7411,(R u65 Z424 65)⟩,⟨(R u87 Z1157 87),Z4917,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u68 Z1864 68),(R Z5669 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2763 53),Z6503,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z613,Z3868,Z7695,Z613⟩,⟨Z1326,Z5078,Z1326,Z1326⟩,⟨(R u121 Z2126 121),Z5779,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),Z6791,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 (R u32 Z3279 32) 64),Z7070,(R u65 Z33 65)⟩,⟨(R u32 Z766 32),Z4392,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 Z1515 32),Z5393,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2415,Z6042,Z2415,Z2415⟩⟩,⟨⟨(R Z250 u14 14),Z3505,(R Z7245 u111 111),(R Z250 u14 14)⟩,⟨(R u68 Z1002 68),Z4626,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1729,(R Z5529 u124 124),Z1729,Z1729⟩,⟨Z2689,Z6310,Z2689,Z2689⟩⟩,⟨⟨(R u78 Z479 78),Z3733,Z7442,(R u78 Z479 78)⟩,⟨(R u87 Z1179 87),Z4965,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1924,Z5696,Z1924,Z1924⟩,⟨(R u53 Z2817 53),(R Z6553 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z635 78),Z4050,Z7733,(R u78 Z635 78)⟩,⟨Z1348,Z5114,Z1348,Z1348⟩,⟨Z2176,(R Z5804 u124 124),Z2176,Z2176⟩,⟨(R Z2998 u124 124),Z6885,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3359,Z7119,(R u68 (R u65 Z116 65) 68)⟩,⟨Z885,(R Z4504 u124 124),Z885,Z885⟩,⟨(R u32 Z1559 32),(R Z5416 u124 124),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6118,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u87 Z315 87),Z3581,Z7285,(R u87 Z315 87)⟩,⟨(R u117 Z1058 117),(R Z4684 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1782,Z5555,Z1782,Z1782⟩,⟨(R u53 Z2723 53),Z6382,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z532,Z3782,(R Z7486 u111 111),Z532⟩,⟨Z1224,Z5010,Z1224,Z1224⟩,⟨Z2003,Z5719,Z2003,Z2003⟩,⟨(R u104 Z2895 104),Z6622,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4110 u124 124),(R Z7800 u111 111),(R u78 Z695 78)⟩,⟨Z1381,Z5164,Z1381,Z1381⟩,⟨Z2210,Z5831,Z2210,Z2210⟩,⟨(R u121 Z3040 121),(R Z6914 u111 111),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3417,Z7173,(R u68 Z160 68)⟩,⟨Z913,Z4546,Z913,Z913⟩,⟨(R u32 Z1607 32),Z5462,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2605,Z6178,Z2605,Z2605⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3639,(R Z7358 u110 110),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1108,Z4716,Z1108,Z1108⟩,⟨(R u4 Z1822 4),Z5579,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z6453,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3809,Z7633,(R u4 Z563 4)⟩,⟨Z1296,Z5035,Z1296,Z1296⟩,⟨(R u112 (R u104 Z2073 104) 112),Z5752,(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,⟨(R u121 Z2930 121),(R Z6728 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z714,Z4188,Z714,Z714⟩,⟨(R u32 Z1407 32),Z5192,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2244,(R Z5863 u124 124),Z2244,Z2244⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6942 u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3259 u128 128),(R Z7034 u111 111),(R u65 Z20 65)⟩,⟨Z739,(R Z4358 u124 124),Z739,Z739⟩,⟨Z1497,Z5371,Z1497,Z1497⟩,⟨(R (R Z2345 u110 110) u111 111),Z5989,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3477,(R Z7212 u111 111),(R u65 Z202 65)⟩,⟨Z970,Z4600,Z970,Z970⟩,⟨(R u32 Z1627 32),(R Z5500 u124 124),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2662,Z6254,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z431 65),Z3715,Z7425,(R u65 Z431 65)⟩,⟨(R u87 Z1162 87),Z4937,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u53 Z1885 53),Z5675,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2783 117),(R Z6521 u111 111),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z619,Z3876,Z7703,Z619⟩,⟨Z1330,Z5087,Z1330,Z1330⟩,⟨Z2141,(R Z5783 u124 124),Z2141,Z2141⟩,⟨(R u57 Z2951 57),Z6822,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3321,Z7083,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u112 (R u78 Z797 78) 112),(R Z4412 u124 124),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u78 Z1534 78),Z5404,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2419,Z6058,Z2419,Z2419⟩⟩,⟨⟨(R u78 Z262 78),Z3531,(R Z7253 u110 110),(R u78 Z262 78)⟩,⟨(R u68 Z1010 68),Z4636,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1743,Z5537,Z1743,Z1743⟩,⟨Z2693,Z6330,Z2693,Z2693⟩⟩,⟨⟨Z499,Z3739,Z7451,Z499⟩,⟨(R u32 Z1193 32),Z4977,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z1948 u40 40),Z5701,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u117 Z2834 117),Z6561,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z640,Z4074,(R Z7744 u110 110),Z640⟩,⟨Z1363,(R Z5145 u124 124),Z1363,Z1363⟩,⟨(R Z2183 u110 110),Z5809,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z3002 57),Z6896,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3376,Z7126,(R u4 Z145 4)⟩,⟨Z890,Z4511,Z890,Z890⟩,⟨Z1566,(R Z5428 u124 124),Z1566,Z1566⟩,⟨Z2560,Z6129,Z2560,Z2560⟩⟩,⟨⟨(R u87 Z327 87),Z3593,Z7296,(R u87 Z327 87)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4693,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1790,Z5561,Z1790,Z1790⟩,⟨(R u53 Z2728 53),Z6402,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z541,Z3789,Z7513,Z541⟩,⟨(R u57 Z1248 57),(R Z5018 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2010 104),Z5724,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2907 u128 128),Z6646,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4118,(R Z7815 u111 111),(R (R u78 Z702 78) u110 110)⟩,⟨Z1388,Z5171,Z1388,Z1388⟩,⟨Z2219,(R Z5835 u124 124),Z2219,Z2219⟩,⟨Z3060,Z6920,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3424,Z7180,(R u68 Z164 68)⟩,⟨Z917,Z4554,Z917,Z917⟩,⟨(R u32 Z1611 32),Z5471,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2610,Z6190,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z377 68),Z3645,(R Z7367 u111 111),(R u68 Z377 68)⟩,⟨Z1115,Z4720,Z1115,Z1115⟩,⟨(R u4 Z1834 4),Z5583,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2750 117),Z6466,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3833,(R Z7639 u110 110),(R u68 Z577 68)⟩,⟨Z1305,Z5045,Z1305,Z1305⟩,⟨(R u57 Z2086 57),Z5759,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),(R Z6744 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z718,Z4274,Z718,Z718⟩,⟨(R Z1441 u96 96),Z5319,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2268 u48 48),(R Z5867 u124 124),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3158,Z6957,Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3206 u128 128),(R Z6988 u110 110),(R u1 Z6 1)⟩,⟨Z723,Z4293,Z723,Z723⟩,⟨(R (R Z1446 u96 96) u124 124),Z5332,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 Z2281 112),(R Z5872 u124 124),(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R u68 Z169 68),Z3441,Z7188,(R u68 Z169 68)⟩,⟨(R Z943 u23 23),Z4569,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5479,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨Z2622,Z6202,Z2622,Z2622⟩⟩,⟨⟨(R u1 Z392 1),Z3671,(R (R Z7392 u110 110) u111 111),(R u1 Z392 1)⟩,⟨Z1122,(R Z4727 u124 124),Z1122,Z1122⟩,⟨(R u68 Z1853 68),Z5661,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2756 53),Z6486,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3841,(R Z7657 u111 111),(R u68 Z587 68)⟩,⟨Z1313,Z5052,Z1313,Z1313⟩,⟨(R u121 Z2112 121),Z5766,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2940 121),Z6752,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 Z3266 64),(R Z7050 u111 111),(R u65 Z26 65)⟩,⟨Z752,Z4376,Z752,Z752⟩,⟨(R u32 Z1502 32),(R Z5379 u124 124),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2356,Z6010,Z2356,Z2356⟩⟩,⟨⟨(R u65 Z213 65),Z3491,(R Z7235 u111 111),(R u65 Z213 65)⟩,⟨(R u4 Z982 4),(R Z4609 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1694 65),(R Z5506 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2669,(R Z6282 u111 111),Z2669,Z2669⟩⟩,⟨⟨(R Z461 u14 14),Z3724,Z7432,(R Z461 u14 14)⟩,⟨(R u87 Z1169 87),Z4951,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u117 Z1907 117),Z5681,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2788 117),Z6534,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3881,Z7713,(R u78 Z627 78)⟩,⟨Z1337,Z5101,Z1337,Z1337⟩,⟨Z2154,Z5788,Z2154,Z2154⟩,⟨(R u57 Z2956 57),(R Z6836 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3337,Z7107,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z843 65),Z4478,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u78 Z1545 78),(R Z5409 u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u112 (R u104 Z2498 104) 112),Z6082,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩⟩,⟨⟨Z281,Z3569,(R Z7268 u110 110),Z281⟩,⟨Z1018,Z4646,Z1018,Z1018⟩,⟨Z1755,Z5546,Z1755,Z1755⟩,⟨(R Z2714 u124 124),Z6350,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z518,Z3756,(R Z7465 u111 111),Z518⟩,⟨(R u32 Z1202 32),(R Z4999 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u104 Z1962 104),(R Z5706 u124 124),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z6586 u110 110),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u78 Z681 78),Z4088,(R Z7760 u111 111),(R u78 Z681 78)⟩,⟨Z1370,Z5151,Z1370,Z1370⟩,⟨(R Z2188 u110 110),(R Z5815 u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z3013 57),Z6903,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3385,Z7143,(R u4 Z152 4)⟩,⟨Z897,Z4522,Z897,Z897⟩,⟨(R u87 Z1593 87),Z5450,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨Z2582,Z6150,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z340 4),Z3614,Z7305,(R u4 Z340 4)⟩,⟨Z1088,Z4704,Z1088,Z1088⟩,⟨Z1808,Z5572,Z1808,Z1808⟩,⟨(R u53 Z2736 53),Z6418,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3797,(R Z7528 u111 111),(R u4 Z548 4)⟩,⟨(R u121 Z1271 121),(R Z5026 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u104 Z2061 104) 112),(R Z5740 u124 124),(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,⟨(R u57 Z2920 57),(R Z6694 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z707,Z4150,(R Z7830 u111 111),Z707⟩,⟨Z1393,(R Z5184 u124 124),Z1393,Z1393⟩,⟨(R Z2236 u111 111),Z5856,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u64 Z3071 64),Z6932,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3211,(R Z6998 u111 111),(R u1 Z12 1)⟩,⟨Z729,Z4312,Z729,Z729⟩,⟨Z1469,Z5339,Z1469,Z1469⟩,⟨Z2316,Z5962,Z2316,Z2316⟩⟩,⟨⟨(R u68 Z173 68),Z3465,Z7193,(R u68 Z173 68)⟩,⟨(R u87 Z950 87),Z4584,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u32 Z1620 32),Z5487,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2639,(R Z6222 u111 111),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z418 65),Z3683,Z7406,(R u65 Z418 65)⟩,⟨Z1126,Z4731,Z1126,Z1126⟩,⟨(R u68 Z1860 68),Z5666,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2760 53),Z6497,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z595,Z3861,Z7692,Z595⟩,⟨Z1320,Z5056,Z1320,Z1320⟩,⟨(R u121 Z2121 121),(R Z5776 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2944 121),Z6781,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 (R u32 Z3273 32) 64),Z7063,(R u65 Z30 65)⟩,⟨(R Z756 u111 111),Z4386,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1509,(R Z5387 u124 124),Z1509,Z1509⟩,⟨Z2412,Z6030,Z2412,Z2412⟩⟩,⟨⟨Z225,Z3500,Z7241,Z225⟩,⟨(R u4 Z989 4),Z4616,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1718,Z5523,Z1718,Z1718⟩,⟨Z2678,Z6302,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z472 78),Z3729,Z7437,(R u78 Z472 78)⟩,⟨(R u87 Z1176 87),Z4962,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u117 Z1914 117),Z5686,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2807 53),Z6542,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3885,(R (R Z7727 u110 110) u111 111),(R u78 Z632 78)⟩,⟨Z1341,Z5111,Z1341,Z1341⟩,⟨Z2164,Z5795,Z2164,Z2164⟩,⟨(R u121 Z2980 121),Z6867,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3353,(R Z7114 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨Z864,Z4493,Z864,Z864⟩,⟨(R u32 Z1554 32),Z5413,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6102,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z306 u23 23),Z3575,(R Z7275 u111 111),(R Z306 u23 23)⟩,⟨(R u53 Z1043 53),Z4676,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1763,Z5551,Z1763,Z1763⟩,⟨(R Z2718 u124 124),Z6366,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z526,Z3776,(R Z7480 u111 111),Z526⟩,⟨(R u87 Z1215 87),Z5003,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z1977,Z5715,Z1977,Z1977⟩,⟨Z2859,Z6610,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z689 78),Z4102,Z7769,(R u78 Z689 78)⟩,⟨Z1375,Z5161,Z1375,Z1375⟩,⟨Z2198,(R Z5825 u124 124),Z2198,Z2198⟩,⟨(R u121 Z3037 121),Z6908,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3412,Z7165,(R u4 Z156 4)⟩,⟨Z905,Z4538,Z905,Z905⟩,⟨Z1598,Z5455,Z1598,Z1598⟩,⟨Z2599,Z6164,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z361 68),Z3633,(R Z7349 u110 110),(R u68 Z361 68)⟩,⟨Z1100,(R Z4710 u124 124),Z1100,Z1100⟩,⟨Z1816,Z5576,Z1816,Z1816⟩,⟨(R u117 Z2740 117),(R Z6438 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3803,Z7576,(R u4 Z557 4)⟩,⟨(R u121 Z1279 121),Z5032,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z5749,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,⟨(R u57 Z2927 57),Z6716,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z711,(R Z4178 u124 124),Z711,Z711⟩,⟨(R u32 Z1401 32),Z5189,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2240 u111 111),(R Z5860 u124 124),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6937,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3221 64),(R Z7013 u111 111),(R u1 Z16 1)⟩,⟨Z734,Z4334,Z734,Z734⟩,⟨Z1473,Z5361,Z1473,Z1473⟩,⟨Z2321,Z5978,Z2321,Z2321⟩⟩,⟨⟨(R u1 Z180 1),Z3471,(R Z7198 u110 110),(R u1 Z180 1)⟩,⟨Z958,Z4588,Z958,Z958⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5497,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2649,Z6242,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z427 65),Z3710,Z7421,(R u65 Z427 65)⟩,⟨(R u87 Z1158 87),(R Z4918 u124 124),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1871,Z5670,Z1871,Z1871⟩,⟨(R u117 Z2780 117),(R Z6517 u110 110),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z614,Z3873,Z7697,Z614⟩,⟨Z1327,Z5080,Z1327,Z1327⟩,⟨(R u121 Z2128 121),(R Z5780 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),(R Z6803 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R u32 Z3282 32) 64),Z7077,(R u65 Z34 65)⟩,⟨(R (R Z780 u14 14) u48 48),Z4400,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1518,(R Z5394 u124 124),Z1518,Z1518⟩,⟨Z2416,Z6046,Z2416,Z2416⟩⟩,⟨⟨Z251,Z3506,Z7246,Z251⟩,⟨(R u68 Z1004 68),Z4629,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1735,Z5530,Z1735,Z1735⟩,⟨Z2690,Z6314,Z2690,Z2690⟩⟩,⟨⟨(R u78 Z485 78),Z3735,Z7444,(R u78 Z485 78)⟩,⟨(R u87 Z1180 87),Z4974,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1942,Z5697,Z1942,Z1942⟩,⟨(R u53 Z2818 53),(R Z6554 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z637,Z4058,Z7736,Z637⟩,⟨Z1349,Z5129,Z1349,Z1349⟩,⟨Z2177,Z5805,Z2177,Z2177⟩,⟨Z2999,Z6886,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3372,Z7120,(R u68 (R u65 Z117 65) 68)⟩,⟨Z887,Z4506,Z887,Z887⟩,⟨(R u32 Z1560 32),Z5417,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6122,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u87 Z317 87),Z3585,(R (R Z7287 u110 110) u111 111),(R u87 Z317 87)⟩,⟨(R u117 Z1059 117),Z4688,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1787,(R Z5556 u124 124),Z1787,Z1787⟩,⟨(R u53 Z2724 53),(R Z6386 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z535,Z3783,Z7504,Z535⟩,⟨(R Z1234 u96 96),Z5011,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u104 Z2004 104),Z5720,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2897 104),Z6634,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4112 u124 124),Z7801,(R u78 Z699 78)⟩,⟨Z1384,Z5168,Z1384,Z1384⟩,⟨Z2212,(R Z5832 u124 124),Z2212,Z2212⟩,⟨(R u121 Z3041 121),Z6915,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3418,Z7176,(R u68 Z161 68)⟩,⟨Z914,Z4548,Z914,Z914⟩,⟨(R u32 Z1608 32),Z5465,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2607,Z6182,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z371 68),Z3641,(R Z7359 u111 111),(R u68 Z371 68)⟩,⟨Z1110,Z4717,Z1110,Z1110⟩,⟨(R u4 Z1827 4),Z5580,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),Z6454,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3823,Z7634,(R u4 Z564 4)⟩,⟨Z1299,Z5042,Z1299,Z1299⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5753,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u121 Z2931 121),Z6731,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z715,Z4254,Z715,Z715⟩,⟨Z1418,Z5316,Z1418,Z1418⟩,⟨Z2245,Z5864,Z2245,Z2245⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6943 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3260 u111 111) u128 128),Z7037,(R u65 Z21 65)⟩,⟨Z742,(R Z4360 u124 124),Z742,Z742⟩,⟨Z1498,Z5372,Z1498,Z1498⟩,⟨(R Z2346 u110 110),Z5990,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u65 Z206 65),Z3481,Z7213,(R u65 Z206 65)⟩,⟨(R u4 Z973 4),Z4602,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1663 1),Z5501,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6262,Z2665,Z2665⟩⟩,⟨⟨Z436,Z3718,Z7427,Z436⟩,⟨(R u87 Z1163 87),Z4938,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u53 Z1891 53),Z5676,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2784 117),(R Z6522 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z621 u14 14),Z3877,Z7707,(R Z621 u14 14)⟩,⟨Z1331,Z5096,Z1331,Z1331⟩,⟨Z2147,Z5784,Z2147,Z2147⟩,⟨(R u57 Z2952 57),Z6824,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3323,Z7085,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u112 (R u78 Z799 78) 112),Z4416,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1535,(R Z5405 u124 124),Z1535,Z1535⟩,⟨Z2420,Z6061,Z2420,Z2420⟩⟩,⟨⟨(R u78 Z263 78),Z3563,(R Z7254 u111 111),(R u78 Z263 78)⟩,⟨(R u68 Z1012 68),(R Z4638 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1744,(R Z5539 u124 124),Z1744,Z1744⟩,⟨Z2699,(R Z6334 u110 110),Z2699,Z2699⟩⟩,⟨⟨Z512,Z3741,Z7453,Z512⟩,⟨(R u32 Z1196 32),Z4978,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1949,(R Z5702 u124 124),Z1949,Z1949⟩,⟨(R u117 Z2835 117),Z6562,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z641,Z4078,(R Z7745 u111 111),Z641⟩,⟨Z1364,Z5146,Z1364,Z1364⟩,⟨(R Z2184 u110 110),(R Z5811 u124 124),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z3003 57),(R Z6898 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3378,Z7129,(R u4 Z148 4)⟩,⟨Z891,Z4512,Z891,Z891⟩,⟨Z1569,Z5429,Z1569,Z1569⟩,⟨Z2572,Z6130,Z2572,Z2572⟩⟩,⟨⟨Z329,Z3594,Z7298,Z329⟩,⟨(R u117 Z1067 117),Z4696,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1791,Z5562,Z1791,Z1791⟩,⟨(R u53 Z2729 53),Z6406,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z543,Z3791,Z7514,Z543⟩,⟨(R u57 Z1253 57),Z5019,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u104 Z2013 104),(R Z5729 u124 124),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u57 Z2916 57),(R Z6674 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4120,(R Z7823 u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1389,Z5179,Z1389,Z1389⟩,⟨Z2224,(R Z5836 u124 124),Z2224,Z2224⟩,⟨Z3061,Z6921,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3425,Z7183,(R u68 Z165 68)⟩,⟨(R Z938 u23 23),Z4556,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u32 Z1612 32),Z5472,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2611,Z6193,Z2611,Z2611⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3647,Z7372,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1116,(R Z4722 u124 124),Z1116,Z1116⟩,⟨(R u4 Z1838 4),(R Z5584 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z6474,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3835,(R Z7640 u111 111),(R u68 Z580 68)⟩,⟨Z1309,Z5046,Z1309,Z1309⟩,⟨(R u57 Z2089 57),Z5760,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2936 121),(R Z6745 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z719,Z4276,Z719,Z719⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5324 u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u112 Z2269 112),Z5868,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u64 Z3172 64),Z6977,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3207 u110 110) u128 128),(R Z6989 u111 111),(R u1 Z7 1)⟩,⟨Z724,(R Z4302 u124 124),Z724,Z724⟩,⟨Z1447,Z5336,Z1447,Z1447⟩,⟨(R Z2292 u124 124),Z5914,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u68 Z170 68),Z3445,Z7190,(R u68 Z170 68)⟩,⟨(R u87 Z944 87),Z4572,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u32 Z1617 32),Z5484,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2623,Z6206,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z396 1),Z3674,(R Z7395 u111 111),(R u1 Z396 1)⟩,⟨Z1123,(R Z4728 u124 124),Z1123,Z1123⟩,⟨(R u68 Z1854 68),Z5662,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2757 53),Z6493,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3854,(R Z7670 u111 111),(R u68 Z589 68)⟩,⟨Z1315,Z5053,Z1315,Z1315⟩,⟨(R u121 Z2115 121),Z5767,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2941 121),(R Z6761 u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 (R u32 Z3268 32) 64),Z7051,(R u65 Z27 65)⟩,⟨(R Z753 u111 111),Z4380,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u32 Z1504 32),Z5380,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2365,(R Z6014 u110 110),Z2365,Z2365⟩⟩,⟨⟨(R u65 Z214 65),Z3493,Z7236,(R u65 Z214 65)⟩,⟨(R u4 Z984 4),(R Z4610 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1698 65),(R Z5507 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,Z6286,Z2671,Z2671⟩⟩,⟨⟨(R Z462 u14 14),Z3725,Z7434,(R Z462 u14 14)⟩,⟨(R u87 Z1172 87),Z4952,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u117 Z1909 117),Z5682,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2789 117),Z6537,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z628 78),Z3882,(R Z7715 u111 111),(R u78 Z628 78)⟩,⟨Z1338,Z5105,Z1338,Z1338⟩,⟨Z2157,Z5791,Z2157,Z2157⟩,⟨(R u121 Z2977 121),Z6837,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨Z88,Z3341,Z7110,Z88⟩,⟨(R u65 Z845 65),Z4480,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1546 78),Z5410,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R Z6086 u110 110),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u110 110) u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z302 u23 23),Z3570,(R Z7269 u111 111),(R Z302 u23 23)⟩,⟨Z1023,Z4648,Z1023,Z1023⟩,⟨Z1760,(R Z5548 u124 124),Z1760,Z1760⟩,⟨Z2715,Z6358,Z2715,Z2715⟩⟩,⟨⟨Z519,Z3757,Z7466,Z519⟩,⟨(R u87 Z1209 87),Z5000,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R u104 Z1963 104),Z5707,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2846 117),(R Z6590 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z683 78),Z4090,Z7761,(R u78 Z683 78)⟩,⟨Z1372,(R Z5154 u124 124),Z1372,Z1372⟩,⟨Z2189,Z5816,Z2189,Z2189⟩,⟨(R u57 Z3014 57),Z6905,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3386,(R Z7148 u110 110),(R u4 Z153 4)⟩,⟨Z899,Z4524,Z899,Z899⟩,⟨(R u87 Z1594 87),(R Z5451 u124 124),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2584,(R Z6154 u110 110),Z2584,Z2584⟩⟩,⟨⟨(R u4 Z345 4),Z3620,Z7318,(R u4 Z345 4)⟩,⟨Z1090,Z4705,Z1090,Z1090⟩,⟨Z1813,Z5573,Z1813,Z1813⟩,⟨(R u117 Z2737 117),Z6422,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3799,(R Z7543 u111 111),(R u4 Z551 4)⟩,⟨(R u121 Z1274 121),Z5027,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5742,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R u57 Z2921 57),(R Z6702 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z708,Z4154,(R (R Z7843 u110 110) u111 111),Z708⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨(R Z2237 u111 111),(R Z5857 u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3072,Z6934,Z3072,Z3072⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3216 64),(R Z7005 u110 110),(R u1 Z13 1)⟩,⟨Z731,Z4314,Z731,Z731⟩,⟨Z1470,Z5353,Z1470,Z1470⟩,⟨Z2318,Z5966,Z2318,Z2318⟩⟩,⟨⟨(R u68 Z174 68),Z3467,Z7194,(R u68 Z174 68)⟩,⟨Z952,Z4585,Z952,Z952⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5494,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2645,Z6226,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z421 65),Z3684,(R Z7408 u111 111),(R u65 Z421 65)⟩,⟨Z1127,Z4732,Z1127,Z1127⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5667,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2761 53),Z6498,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z599,Z3862,(R Z7693 u110 110),Z599⟩,⟨Z1322,Z5074,Z1322,Z1322⟩,⟨(R u121 Z2123 121),Z5777,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2945 121),Z6788,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3275 64),Z7066,(R u65 Z31 65)⟩,⟨(R Z757 u111 111),Z4388,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1511 32),Z5388,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2413,Z6034,Z2413,Z2413⟩⟩,⟨⟨Z228,Z3501,Z7243,Z228⟩,⟨(R u4 Z990 4),Z4618,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1720,Z5524,Z1720,Z1720⟩,⟨Z2680,Z6306,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z473 78),Z3730,(R Z7440 u110 110),(R u78 Z473 78)⟩,⟨(R u87 Z1177 87),(R Z4963 u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u117 Z1917 117),Z5694,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2808 53),Z6549,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3886,(R Z7728 u110 110),(R u78 Z633 78)⟩,⟨Z1346,(R Z5112 u124 124),Z1346,Z1346⟩,⟨Z2166,Z5802,Z2166,Z2166⟩,⟨(R u121 Z2981 121),Z6876,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3355,(R Z7115 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z869,Z4496,Z869,Z869⟩,⟨(R u32 Z1556 32),Z5414,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6110,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z307 u23 23),Z3577,(R Z7283 u110 110),(R Z307 u23 23)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4680,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1764,Z5553,Z1764,Z1764⟩,⟨(R u53 Z2721 53),Z6370,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z529,Z3778,Z7481,Z529⟩,⟨(R u87 Z1218 87),Z5004,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1995,Z5716,Z1995,Z1995⟩,⟨(R u64 Z2877 64),(R Z6614 u110 110),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4106,(R Z7773 u111 111),(R u78 Z690 78)⟩,⟨Z1377,(R Z5162 u124 124),Z1377,Z1377⟩,⟨Z2202,Z5827,Z2202,Z2202⟩,⟨(R u121 Z3038 121),Z6909,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3413,(R (R Z7167 u110 110) u111 111),(R u4 Z157 4)⟩,⟨Z908,(R Z4542 u124 124),Z908,Z908⟩,⟨(R u87 Z1599 87),Z5460,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨Z2601,Z6170,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z365 68),Z3635,(R Z7350 u111 111),(R u68 Z365 68)⟩,⟨Z1101,(R Z4712 u124 124),Z1101,Z1101⟩,⟨Z1817,Z5577,Z1817,Z1817⟩,⟨(R u117 Z2741 117),Z6442,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3805,Z7586,(R u4 Z560 4)⟩,⟨(R u121 Z1280 121),(R Z5033 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z5750 u124 124),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R u57 Z2928 57),Z6717,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z712,(R Z4180 u124 124),Z712,Z712⟩,⟨(R u32 Z1405 32),(R Z5190 u124 124),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2241 u111 111),(R Z5861 u124 124),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6938,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3237,(R Z7028 u111 111),(R u1 Z17 1)⟩,⟨Z736,Z4338,Z736,Z736⟩,⟨Z1476,Z5362,Z1476,Z1476⟩,⟨(R (R Z2342 u110 110) u111 111),Z5982,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3472,(R Z7199 u111 111),(R u1 Z186 1)⟩,⟨(R u87 Z961 87),Z4590,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5498,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2660,Z6246,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z428 65),Z3712,Z7423,(R u65 Z428 65)⟩,⟨(R u87 Z1160 87),Z4919,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u53 Z1874 53),Z5671,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2781 117),(R Z6518 u110 110),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z615,Z3874,(R Z7701 u110 110),Z615⟩,⟨Z1328,(R Z5085 u124 124),Z1328,Z1328⟩,⟨Z2136,Z5781,Z2136,Z2136⟩,⟨(R u57 Z2949 57),Z6804,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3317,(R Z7079 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u78 Z786 78),Z4408,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u78 Z1532 78),Z5396,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2417,Z6050,Z2417,Z2417⟩⟩,⟨⟨(R Z253 u14 14),Z3527,Z7250,(R Z253 u14 14)⟩,⟨(R u68 Z1006 68),Z4630,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1736,Z5531,Z1736,Z1736⟩,⟨Z2691,Z6318,Z2691,Z2691⟩⟩,⟨⟨Z490,Z3737,(R Z7449 u110 110),Z490⟩,⟨(R u87 Z1181 87),Z4975,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1945 u40 40),Z5698,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u53 Z2820 53),(R Z6557 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z638,Z4062,(R Z7737 u110 110),Z638⟩,⟨Z1358,(R Z5135 u124 124),Z1358,Z1358⟩,⟨Z2178,Z5806,Z2178,Z2178⟩,⟨(R u57 Z3000 57),Z6887,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3373,Z7123,(R u68 (R u65 Z118 65) 68)⟩,⟨Z888,Z4509,Z888,Z888⟩,⟨(R u32 Z1563 32),Z5422,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6124,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u87 Z321 87),Z3589,(R Z7290 u111 111),(R u87 Z321 87)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4690,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1788,Z5557,Z1788,Z1788⟩,⟨(R u53 Z2725 53),(R Z6390 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z538,Z3786,(R Z7508 u110 110),Z538⟩,⟨(R u57 Z1239 57),Z5012,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 Z2007 104),(R Z5722 u124 124),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2901 104),(R Z6638 u110 110),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4114,Z7810,(R (R u78 Z700 78) u110 110)⟩,⟨Z1386,(R Z5169 u124 124),Z1386,Z1386⟩,⟨Z2214,Z5833,Z2214,Z2214⟩,⟨(R Z3050 u124 124),Z6917,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3420,Z7177,(R u68 Z162 68)⟩,⟨Z915,Z4550,Z915,Z915⟩,⟨(R u32 Z1609 32),Z5469,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2608,Z6186,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z372 68),Z3642,Z7362,(R u68 Z372 68)⟩,⟨Z1113,Z4718,Z1113,Z1113⟩,⟨(R u4 Z1828 4),(R Z5581 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),Z6458,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3828,Z7635,(R u4 Z566 4)⟩,⟨Z1300,Z5043,Z1300,Z1300⟩,⟨(R u104 Z2079 104),Z5755,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z2932 121),Z6733,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z716,Z4260,Z716,Z716⟩,⟨Z1422,Z5317,Z1422,Z1422⟩,⟨(R Z2264 u48 48),Z5865,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6944,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3261 u111 111) u128 128),Z7038,(R u65 Z23 65)⟩,⟨Z743,Z4362,Z743,Z743⟩,⟨Z1499,Z5374,Z1499,Z1499⟩,⟨(R Z2347 u111 111),Z5994,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3483,Z7227,(R u65 Z207 65)⟩,⟨(R u4 Z976 4),Z4604,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1680,(R Z5503 u124 124),Z1680,Z1680⟩,⟨Z2666,Z6266,Z2666,Z2666⟩⟩,⟨⟨Z440,Z3719,Z7429,Z440⟩,⟨(R u87 Z1164 87),Z4948,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u117 Z1900 117),(R Z5677 u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),Z6526,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z622 u14 14),Z3878,(R Z7708 u110 110),(R Z622 u14 14)⟩,⟨Z1332,Z5098,Z1332,Z1332⟩,⟨Z2149,Z5785,Z2149,Z2149⟩,⟨(R u57 Z2953 57),(R Z6826 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3325,Z7093,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u1 Z814 1),Z4418,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1536 78),Z5406,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2421,Z6066,Z2421,Z2421⟩⟩,⟨⟨(R u78 Z268 78),Z3564,(R Z7261 u110 110),(R u78 Z268 78)⟩,⟨(R u68 Z1013 68),(R Z4640 u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1746,Z5540,Z1746,Z1746⟩,⟨Z2704,(R Z6338 u111 111),Z2704,Z2704⟩⟩,⟨⟨Z514,Z3745,(R Z7457 u110 110),Z514⟩,⟨(R u32 Z1197 32),Z4992,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u104 Z1951 104),Z5703,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6570,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z651,Z4080,Z7749,Z651⟩,⟨Z1365,Z5147,Z1365,Z1365⟩,⟨(R Z2185 u110 110),Z5812,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z3010 57),Z6899,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3380,Z7132,(R u4 Z149 4)⟩,⟨Z892,Z4514,Z892,Z892⟩,⟨Z1572,Z5430,Z1572,Z1572⟩,⟨Z2573,Z6134,Z2573,Z2573⟩⟩,⟨⟨Z334,Z3595,Z7300,Z334⟩,⟨(R u117 Z1069 117),(R Z4697 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1799,(R Z5563 u124 124),Z1799,Z1799⟩,⟨(R u53 Z2731 53),Z6409,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z544,Z3793,Z7520,Z544⟩,⟨(R u121 Z1265 121),Z5020,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2029 u111 111),Z5730,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2917 57),(R Z6678 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4126,(R Z7824 u111 111),(R (R u78 Z704 78) u110 110)⟩,⟨Z1390,(R Z5180 u124 124),Z1390,Z1390⟩,⟨Z2225,Z5837,Z2225,Z2225⟩,⟨(R u64 Z3063 64),Z6924,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3427,(R Z7184 u110 110),(R u68 Z166 68)⟩,⟨(R Z940 u23 23),Z4558,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5473,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨Z2613,Z6194,Z2613,Z2613⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3649,(R Z7374 u111 111),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1118,(R Z4724 u124 124),Z1118,Z1118⟩,⟨(R Z1839 u40 40),(R Z5585 u124 124),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u117 Z2752 117),(R Z6478 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3837,Z7641,(R u68 Z581 68)⟩,⟨Z1310,(R Z5048 u124 124),Z1310,Z1310⟩,⟨(R u57 Z2095 57),Z5762,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),Z6746,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z720,Z4278,Z720,Z720⟩,⟨(R (R Z1443 u96 96) u124 124),Z5325,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u112 Z2273 112),(R Z5869 u124 124),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u64 Z3174 64),(R Z6979 u111 111),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37170 ok37170)
