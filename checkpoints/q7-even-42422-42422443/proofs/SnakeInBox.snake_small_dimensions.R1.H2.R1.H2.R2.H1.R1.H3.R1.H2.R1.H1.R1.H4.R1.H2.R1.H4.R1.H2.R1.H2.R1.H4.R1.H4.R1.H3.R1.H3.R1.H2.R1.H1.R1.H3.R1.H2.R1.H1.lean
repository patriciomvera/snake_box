import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s37972 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 115457101795695841518534718) (lf 1022420481317765168) (lf 90117)) (node (lf 8191075032088930599054) (lf 1144013269854748677) (lf 1153029267752779812) (lf 8191075032088930599054)) (node (lf 136351858458776) (lf 1116987273641558060) (lf 136351858458776) (lf 136351858458776)) (node (lf 14967038111) (lf 16643981402) (lf 14967038111) (lf 14967038111))) (node (node (lf 1187973) (lf 3227941) (lf 972891875365814352) (lf 1187973)) (node (lf 8486285992611741450374) (lf 1089660) (lf 7674737350748855124028) (lf 8486285992611741450374)) (node (lf 46734412161093) (lf 1080959576402952238) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 9371981930616901648462) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3424597) (lf 720654012684435470) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 139646433460231) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784583) (lf 15301640246) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 1022405085738827788) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893717) (lf 3391869) (lf 828744801788035094) (lf 5972893717)) (node (lf 3959840787) (lf 1080977170870698062) (lf 3959840787) (lf 3959840787)) (node (lf 52232775720983) (lf 102260621803578) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 1022407285701640218) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1204357) (lf 3195139) (lf 1022424879901212728) (lf 1204357)) (node (lf 1319065) (lf 126452763508790) (lf 7305766428382346068006) (lf 1319065)) (node (lf 105016045559979) (lf 837765192095285294) (lf 105016045559979) (lf 105016045559979)) (node (lf 17248805073) (lf 139654620758136) (lf 17248805073) (lf 17248805073))) (node (node (lf 2885902347) (lf 3309873) (lf 5903597691702104670220) (lf 2885902347)) (node (lf 11879653543) (lf 1035941173053407310) (lf 7674737355146901635140) (lf 11879653543)) (node (lf 98531217821732469624815622) (lf 12080218164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487591464) (lf 1117018059967332436) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1812111379) (lf 3490139) (lf 7674728318260832927758) (lf 1812111379)) (node (lf 91277957880799342247591950) (lf 1116988375703683118) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 113813078204559) (lf 113255738097718) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 140752723214348) (lf 1974385) (lf 1974385))) (node (node (lf 1270046982567772170) (lf 10604306486) (lf 6936768489915630878746) (lf 1270046982567772170)) (node (lf 64324987297813) (lf 1144031963700510806) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441649815) (lf 9150548933142830039098) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 1022418281220735008) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 303109) (lf 3195149) (lf 1022431477239513148) (lf 303109)) (node (lf 55528894275619) (lf 1144016568389681157) (lf 7674692308155511570480) (lf 55528894275619)) (node (lf 12685107373) (lf 9150422825756193669166) (lf 12685107373) (lf 12685107373)) (node (lf 843875) (lf 1035953265466703948) (lf 843875) (lf 843875))) (node (node (lf 9887797121270329483268) (lf 3522875) (lf 7674593209172499939340) (lf 9887797121270329483268)) (node (lf 12550774955) (lf 1035945571099918422) (lf 999907975907491910) (lf 12550774955)) (node (lf 5436416071) (lf 7896134304032744914996) (lf 5436416071) (lf 5436416071)) (node (lf 2056429) (lf 8486529212276024311894) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 3178857) (lf 6789077440436839301140) (lf 1220629)) (node (lf 8781442908838841073806) (lf 12483543098) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 101553901283135817486237712) (lf 125351037190198) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958563) (lf 1022439170734014478) (lf 958563) (lf 958563))) (node (node (lf 1269909) (lf 11543814188) (lf 1153018272367902752) (lf 1269909)) (node (lf 6936804533563976614036) (lf 1144050655398183032) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882073) (lf 15435874380) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496542763149099064) (lf 1022413883442593828) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 204807) (lf 3211543) (lf 1022435875420307518) (lf 204807)) (node (lf 8412526037914533249156) (lf 1089626) (lf 1153024871048380472) (lf 8412526037914533249156)) (node (lf 1144019321196232862) (lf 927837186790375470) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1099008066820260004) (lf 1117005965339295822) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 113810124955787) (lf 3260743) (lf 936825695286984716) (lf 113810124955787)) (node (lf 90673421238059478307651620) (lf 1035953267681312868) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5302231115) (lf 9150666023434607001652) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 1035953266943115364) (lf 7584194637) (lf 7584194637))) (node (node (lf 87421443301523) (lf 3482023) (lf 1153024868632461332) (lf 87421443301523)) (node (lf 132503030849705) (lf 16644292728) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134467) (lf 136347764326454) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 1022435872601735188) (lf 2023651) (lf 2023651))) (node (node (lf 105014166282395) (lf 1116988374025961518) (lf 1153043561135718432) (lf 105014166282395)) (node (lf 93696104730989123407855638) (lf 837764094731173932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 52232909905947) (lf 15301640276) (lf 52232909905947) (lf 52232909905947)) (node (lf 1007675) (lf 846767996055027750) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 90119) (lf 140203773386943) (lf 936845486160740400) (lf 90119)) (node (lf 8191210140077751713934) (lf 1089590) (lf 1153043561404153892) (lf 8191210140077751713934)) (node (lf 1531963) (lf 9150512896649229615148) (lf 1531963) (lf 1531963)) (node (lf 140202699579599) (lf 131956697071716) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1253521) (lf 3162407) (lf 140751447810128) (lf 1253521)) (node (lf 1384489) (lf 17046741118) (lf 1153040264479834172) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 963869282075590708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 1026938369496236116) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715087) (lf 3359063) (lf 7010510423617259749390) (lf 10805715087)) (node (lf 1433647) (lf 94568603877420) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 1015862) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735087) (lf 1022413881831981068) (lf 8523735087) (lf 8523735087))) (node (node (lf 10268893333) (lf 3506557) (lf 1153025968278323222) (lf 10268893333)) (node (lf 12148170899) (lf 117658348077140) (lf 12148170899) (lf 12148170899)) (node (lf 65427317907527) (lf 1144016568389828666) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712114405) (lf 1022420479841370138) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1204359) (lf 3326211) (lf 1022435875017654328) (lf 1204359)) (node (lf 3422855203) (lf 9060712502) (lf 1153030367398641702) (lf 3422855203)) (node (lf 9224227824150620029082) (lf 963865983540707374) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2105561) (lf 1117005965339246668) (lf 2105561) (lf 2105561))) (node (node (lf 11476770955) (lf 3522869) (lf 1152999579327774732) (lf 11476770955)) (node (lf 12416589993) (lf 117656670355540) (lf 8191291225207982391364) (lf 12416589993)) (node (lf 127008023060679) (lf 12080332852) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 126452159529044) (lf 893003) (lf 893003))) (node (node (lf 3422773267) (lf 3318163) (lf 7969885230639977381902) (lf 3422773267)) (node (lf 97318524510375) (lf 98966650437684) (lf 97318524510375) (lf 97318524510375)) (node (lf 8191291231262545068174) (lf 113258019799094) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510992432) (lf 1022405085873045518) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671579283) (lf 1294343) (lf 1153024869035114522) (lf 10671579283)) (node (lf 101716973740197) (lf 136350046027866) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068439) (lf 1080966172667232314) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130775) (lf 1022424878290599968) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1351813) (lf 3162383) (lf 1022439173821022268) (lf 1351813)) (node (lf 55528894341157) (lf 1089612) (lf 1153024870511509552) (lf 55528894341157)) (node (lf 34638576148527) (lf 117659421818926) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892579) (lf 1144039658134208588) (lf 1892579) (lf 1892579))) (node (node (lf 774698310208405636) (lf 3547567) (lf 8191147079233580695564) (lf 774698310208405636)) (node (lf 12550758563) (lf 1117010364392734806) (lf 1153040265822011472) (lf 12550758563)) (node (lf 5973286981) (lf 1080962874132299828) (lf 5973286981) (lf 5973286981)) (node (lf 2056431) (lf 9371981935014948159574) (lf 2056431) (lf 2056431))) (node (node (lf 10182981044251920580612) (lf 3309929) (lf 7969714097152671875092) (lf 10182981044251920580612)) (node (lf 1450033) (lf 102265185321018) (lf 1450033) (lf 1450033)) (node (lf 132505178595529) (lf 8322236470) (lf 132505178595529) (lf 132505178595529)) (node (lf 974931) (lf 1022405086275698708) (lf 974931) (lf 974931))) (node (node (lf 10805747853) (lf 94567060701228) (lf 7969822190140798730272) (lf 10805747853)) (node (lf 9002857884217955877012) (lf 810742496027377708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691760790363645214744) (lf 17046683724) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 136905641107641) (lf 1022421580024102948) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 204817) (lf 3326231) (lf 1022431477776384068) (lf 204817)) (node (lf 30239724216359) (lf 15301640199) (lf 1153030368606601272) (lf 30239724216359)) (node (lf 4765294659) (lf 963865983540953134) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 8855401038958056620110) (lf 1892455) (lf 1892455))) (node (node (lf 7600770206283894702214) (lf 3440973) (lf 140746884448268) (lf 7600770206283894702214)) (node (lf 97318390292621) (lf 1117018060974129252) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 927843783054671926) (lf 13893197963) (lf 13893197963)) (node (lf 7315693613) (lf 1117019159747559526) (lf 7315693613) (lf 7315693613))) (node (node (lf 711652314142883974) (lf 3473779) (lf 1153035863748902932) (lf 711652314142883974)) (node (lf 797232803100295312) (lf 10603888716) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 48933972369429) (lf 12482936890) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056371) (lf 1022401787874983958) (lf 2056371) (lf 2056371))) (node (node (lf 122606352326799) (lf 98965106638900) (lf 7674593222366639472676) (lf 122606352326799)) (node (lf 31339772813353) (lf 117659287601196) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696389844703002650) (lf 1015892) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020088513050675347516) (lf 1130507971215212582) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 155659) (lf 9445881521099197104318) (lf 1022435874480783408) (lf 155659)) (node (lf 19327623192) (lf 113258623778870) (lf 792724800862027814) (lf 19327623192)) (node (lf 33539064422427) (lf 1116987273641623596) (lf 33539064422427) (lf 33539064422427)) (node (lf 1144036915261587614) (lf 131956831289446) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 1646745) (lf 3309863) (lf 1022439175700070488) (lf 1646745)) (node (lf 7046766631) (lf 117656804573260) (lf 8191237178713918963774) (lf 7046766631)) (node (lf 1026930679425286276) (lf 1116991671687888948) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 117656066375764) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456909) (lf 3211609) (lf 1153012773601722382) (lf 11879456909)) (node (lf 26941189316623) (lf 11678236718) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929465358) (lf 117653516156982) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 1022420478901846028) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416393365) (lf 3408255) (lf 8191291199919214952470) (lf 12416393365)) (node (lf 33538930286643) (lf 136350046027860) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215151126) (lf 9150512904345811009594) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 1022431474957811738) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1335435) (lf 3383707) (lf 140752723574840) (lf 1335435)) (node (lf 11208532131) (lf 927843786880041018) (lf 1153043561538371622) (lf 11208532131)) (node (lf 1548349) (lf 1116988373153005614) (lf 1548349) (lf 1548349)) (node (lf 2105505) (lf 6040485964) (lf 2105505) (lf 2105505))) (node (node (lf 13624270987) (lf 3178809) (lf 7674521151578461880332) (lf 13624270987)) (node (lf 3020251171) (lf 125353386082388) (lf 1153043563551637572) (lf 3020251171)) (node (lf 127008023109831) (lf 136351522422836) (lf 127008023109831) (lf 127008023109831)) (node (lf 909387) (lf 136347764326484) (lf 909387) (lf 909387))) (node (node (lf 12013707411) (lf 3391845) (lf 936826794798612494) (lf 12013707411)) (node (lf 97318524477583) (lf 113260301500470) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092016033906830) (lf 131948912214070) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419117745) (lf 1022418280012775438) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12550627467) (lf 10604306516) (lf 1153035864151556122) (lf 12550627467)) (node (lf 103916265447589) (lf 1117018062517633124) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798002144061571222) (lf 9371972912422530613306) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 972865487086747680) (lf 2039929) (lf 2039929)))) (node (node (node (lf 188423) (lf 3326223) (lf 140750105632828) (lf 188423)) (node (lf 88255274414894044026257412) (lf 13825531982) (lf 1153029268558086192) (lf 88255274414894044026257412)) (node (lf 1432213954964701230) (lf 131953073193006) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 59930430971941) (lf 1117024657037197388) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 9961593089371192508422) (lf 3195205) (lf 1153022669072302092) (lf 9961593089371192508422)) (node (lf 26941055131685) (lf 125353386082394) (lf 1153043564893814872) (lf 26941055131685)) (node (lf 7047159881) (lf 963869284625989684) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 1035953265466703962) (lf 1859755) (lf 1859755))) (node (node (lf 12147925139) (lf 3441003) (lf 6936768486617095995412) (lf 12147925139)) (node (lf 62125695672361) (lf 1294412) (lf 62125695672361) (lf 62125695672361)) (node (lf 16174948553) (lf 1144039658134208566) (lf 16174948553) (lf 16174948553)) (node (lf 679987) (lf 1022413882368851988) (lf 679987) (lf 679987))) (node (node (lf 1319053) (lf 837765197262700590) (lf 1153025968949411872) (lf 1319053)) (node (lf 31339772796951) (lf 94563637575724) (lf 31339772796951) (lf 31339772796951)) (node (lf 12691900403601361141784) (lf 125358150811726) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 9445854497302812229816) (lf 1022431475628900388) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 598041) (lf 3277083) (lf 140752723673156) (lf 598041)) (node (lf 88858040197222780681601030) (lf 15435874311) (lf 1153043562746331192) (lf 88858040197222780681601030)) (node (lf 14161584323) (lf 8855401021365870575662) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798886) (lf 1026933971449757774) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187857) (lf 3457359) (lf 7674521152677973508110) (lf 1187857)) (node (lf 130304007577765) (lf 1117019160485757030) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388872717) (lf 1080966172666970166) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 1144050653250683000) (lf 16175177957) (lf 16175177957))) (node (node (lf 963857191810515078) (lf 3375481) (lf 1153009475603660822) (lf 963857191810515078)) (node (lf 1080961229026295952) (lf 136350046027852) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12544308436063486623812) (lf 126456320278586) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 9224480056518695862450) (lf 846759199962005526) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014032031887) (lf 12080021511) (lf 8191147092427720228900) (lf 105014032031887)) (node (lf 66524279119897) (lf 131952938975276) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826911) (lf 126458199326806) (lf 1826911) (lf 1826911)) (node (lf 1711436585663037500) (lf 1022431475763118118) (lf 1711436585663037500) (lf 1711436585663037500))))) (node (node (node (node (lf 548883) (lf 17249067249) (lf 140749300523056) (lf 548883)) (node (lf 10805829785) (lf 117656670355510) (lf 828753597881057318) (lf 10805829785)) (node (lf 94905178124558541550665754) (lf 94566322225196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826977) (lf 136355548954736) (lf 1826977) (lf 1826977))) (node (node (lf 1006739467) (lf 3408175) (lf 124809468772446) (lf 1006739467)) (node (lf 3825606697) (lf 113258758045774) (lf 8191327250706466537534) (lf 3825606697)) (node (lf 56630151028807) (lf 7600896326860307644468) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500738601) (lf 8322236500) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14027202705) (lf 3359067) (lf 7674674275065304383502) (lf 14027202705)) (node (lf 34637770743823) (lf 963865988372807726) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609573945543) (lf 131948912148534) (lf 122609573945543) (lf 122609573945543)) (node (lf 16040911023) (lf 1022431474018287628) (lf 16040911023) (lf 16040911023))) (node (node (lf 14564139161) (lf 3539327) (lf 1153043560464629782) (lf 14564139161)) (node (lf 33538930286629) (lf 1026938373388664918) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748119) (lf 1116994970223018042) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 1022407286104293408) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1597603) (lf 3260681) (lf 891816086956720188) (lf 1597603)) (node (lf 12013854883) (lf 1026922978548154426) (lf 1153022671488221232) (lf 12013854883)) (node (lf 68723570810925) (lf 837765193840148526) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248690337) (lf 1144031961552699468) (lf 17248690337) (lf 17248690337))) (node (node (lf 42334217707533) (lf 3359035) (lf 1153009474932572172) (lf 42334217707533)) (node (lf 3154468875) (lf 9060712532) (lf 936857581124190278) (lf 3154468875)) (node (lf 8486466157489772093574) (lf 1026919677798481972) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 1080981565830021206) (lf 614443) (lf 614443))) (node (node (lf 14161207443) (lf 3359079) (lf 999877189581914126) (lf 14161207443)) (node (lf 105015105872015) (lf 126454441230390) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434513) (lf 1035945568885194806) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818464107209818288) (lf 1022425976594284558) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805797005) (lf 131951999623280) (lf 7674593220167616217120) (lf 10805797005)) (node (lf 134702591025317) (lf 126454441410662) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 688204) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164312) (lf 124805308022816) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1237127) (lf 3277077) (lf 1022424880303865918) (lf 1237127)) (node (lf 125905692598437) (lf 1106004) (lf 1153040263674527792) (lf 125905692598437)) (node (lf 140200551768223) (lf 963865983540887598) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076773038304280612) (lf 963883575726997582) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 96217938927759) (lf 3342661) (lf 1153025967607234572) (lf 96217938927759)) (node (lf 33538393350181) (lf 136348502523994) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027399365) (lf 9150611980239078457396) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 136347764326490) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10256632912558071889926) (lf 3375473) (lf 7969822183543728963604) (lf 10256632912558071889926)) (node (lf 11216124826914660876304) (lf 1294426) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5839167571) (lf 1144040757645852726) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 1022421578950361108) (lf 2007267) (lf 2007267))) (node (node (lf 1548429) (lf 927837189810274350) (lf 1153030366995988512) (lf 1548429)) (node (lf 65424767508519) (lf 1116987273641377836) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885001) (lf 13825441870) (lf 16711885001) (lf 16711885001)) (node (lf 2056315) (lf 140752723410980) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1187975) (lf 3277089) (lf 1022439174492110918) (lf 1187975)) (node (lf 96218610196643) (lf 16644087928) (lf 855787290273235004) (lf 96218610196643)) (node (lf 8338874188302428700867) (lf 95665833852974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846534) (lf 8486529207877977800782) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5435957263) (lf 3260753) (lf 6493974567954688507918) (lf 5435957263)) (node (lf 103915460010125) (lf 131950456045680) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124496039062568972) (lf 13825065014) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584211047) (lf 1022395190134030348) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410071) (lf 3473785) (lf 6789194535126662774806) (lf 3825410071)) (node (lf 3959857203) (lf 963883580558852174) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 139650460008506) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 1022435872735952918) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218043535) (lf 1026919677798285319) (lf 7010609514903689986084) (lf 122606218043535)) (node (lf 136901614280873) (lf 927836086473424940) (lf 136901614280873) (lf 136901614280873)) (node (lf 69825364418639) (lf 139652339056726) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902529118) (lf 140752723427366) (lf 14093884496544902529118) (lf 14093884496544902529118)))))) (node (node (node (node (node (lf 155653) (lf 141304358953151) (lf 846773495223779376) (lf 155653)) (node (lf 8191210140627843104918) (lf 1144013269854748679) (lf 1153030367264423972) (lf 8191210140627843104918)) (node (lf 1116994424494424216) (lf 1144008871808434220) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17114587343) (lf 1015898) (lf 17114587343) (lf 17114587343))) (node (node (lf 1253509) (lf 3260709) (lf 1022435876628267088) (lf 1253509)) (node (lf 1035920284480454790) (lf 1015815) (lf 1153030368875036732) (lf 1035920284480454790)) (node (lf 55531042054213) (lf 12080037940) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129454243941) (lf 1117005965608026190) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 5436088337) (lf 3473749) (lf 1153009475066789902) (lf 5436088337)) (node (lf 8707709976289488486540) (lf 139647037456508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 15435874358) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 1022407284762116108) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825475609) (lf 3416479) (lf 1153022669743390742) (lf 3825475609)) (node (lf 92484965266054652776169490) (lf 1117005967889727566) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48934106488855) (lf 1026922976333365306) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 1022408385213284378) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1335429) (lf 3227907) (lf 1022425979412856888) (lf 1335429)) (node (lf 1319057) (lf 126452897726518) (lf 7674701309857208188966) (lf 1319057)) (node (lf 103916399648939) (lf 11677384750) (lf 103916399648939) (lf 103916399648939)) (node (lf 14966988961) (lf 17046683772) (lf 14966988961) (lf 14966988961))) (node (node (lf 5033385995) (lf 3195187) (lf 7305550241306580729868) (lf 5033385995)) (node (lf 12416524455) (lf 1117005966346223694) (lf 8191246189211708604484) (lf 12416524455)) (node (lf 98531217821735768226848774) (lf 113261777895476) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751488355205353373736) (lf 1144039658134208596) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3422724115) (lf 3539291) (lf 8191237152325639897102) (lf 3422724115)) (node (lf 91277957943850287122169870) (lf 95668115832878) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131406606491847) (lf 1026933971449659446) (lf 131406606491847) (lf 131406606491847)) (node (lf 62129856913489) (lf 140754333827084) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1270064574753816586) (lf 102265185689658) (lf 1153018271965249562) (lf 1270064574753816586)) (node (lf 93091568025198314593337380) (lf 125354929586266) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415255) (lf 963872583160873018) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 846764697520144416) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 565253) (lf 3244301) (lf 972880880249536572) (lf 565253)) (node (lf 29140078370853) (lf 1144016568389681159) (lf 7969840213335401267248) (lf 29140078370853)) (node (lf 12685058221) (lf 11677564974) (lf 12685058221) (lf 12685058221)) (node (lf 811075) (lf 1080989262411497548) (lf 811075) (lf 811075))) (node (node (lf 9731940491) (lf 3195197) (lf 6936768482219049484300) (lf 9731940491)) (node (lf 11745452195) (lf 1080981567239487574) (lf 1153043563685855302) (lf 11745452195)) (node (lf 5973286983) (lf 927840485325258804) (lf 5973286983) (lf 5973286983)) (node (lf 1941707) (lf 1026938371106963542) (lf 1941707) (lf 1941707))) (node (node (lf 46732801122323) (lf 3211625) (lf 1153003977911222292) (lf 46732801122323)) (node (lf 8781505959783715651726) (lf 102265185206330) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12396716465226540187664) (lf 126450683035702) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958547) (lf 124804100063246) (lf 958547) (lf 958547))) (node (node (lf 12684845197) (lf 11543830572) (lf 7010591498306157215776) (lf 12684845197)) (node (lf 9002857885867424759972) (lf 95669054717996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526426865737) (lf 16107044940) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956299993) (lf 1022418281489170468) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 335879) (lf 3227927) (lf 1022439173955239998) (lf 335879)) (node (lf 8412526040113556504708) (lf 737287) (lf 7969849224932702535736) (lf 8412526040113556504708)) (node (lf 139650795946142) (lf 8486430111093989425198) (lf 139650795946142) (lf 139650795946142)) (node (lf 1062975421309026468) (lf 113258019848270) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 113811198697611) (lf 3293511) (lf 1153035863212032012) (lf 113811198697611)) (node (lf 90673421238057828838834188) (lf 1080989263955099748) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107537483) (lf 1144013269855338548) (lf 6107537483) (lf 6107537483)) (node (lf 7584194605) (lf 9371981942711529554020) (lf 7584194605) (lf 7584194605))) (node (node (lf 118207768879251) (lf 3359091) (lf 8191210134026410508308) (lf 118207768879251)) (node (lf 132503030849681) (lf 1294460) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430134419) (lf 1144050653250650166) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 1022439171136667668) (lf 2023635) (lf 2023635))) (node (node (lf 88521357582479) (lf 95666572329006) (lf 140748226625568) (lf 88521357582479)) (node (lf 93696104703966975552176150) (lf 11543347244) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909840411) (lf 15435874388) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089211) (lf 1022420480646676518) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 155655) (lf 9445881521099734106334) (lf 1022431476434206768) (lf 155655)) (node (lf 1318945) (lf 442375) (lf 140748495061028) (lf 1318945)) (node (lf 34638710399027) (lf 927836089560449068) (lf 34638710399027) (lf 34638710399027)) (node (lf 122609976598687) (lf 136354743648356) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 1384593) (lf 3211559) (lf 140752723771472) (lf 1384593)) (node (lf 2751782949) (lf 17046683655) (lf 999902478349353020) (lf 2751782949)) (node (lf 97926681115941660810297348) (lf 98962086740020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243881) (lf 1035945568885194836) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879456911) (lf 3408215) (lf 7305658328797149446158) (lf 11879456911)) (node (lf 26941189349415) (lf 94568603926572) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104501263) (lf 17046683702) (lf 52232104501263) (lf 52232104501263)) (node (lf 7449731119) (lf 828739303894351884) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805780631) (lf 3539325) (lf 7674737329858134196246) (lf 10805780631)) (node (lf 12550824099) (lf 10603937876) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 927843783457488954) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114357) (lf 1022421579353014298) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1335431) (lf 3416479) (lf 1022439173552586808) (lf 1335431)) (node (lf 2886000675) (lf 139647037456438) (lf 8191291208715307974694) (lf 2886000675)) (node (lf 9224227824150619963546) (lf 95663551856686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777825) (lf 113258019799116) (lf 1777825) (lf 1777825))) (node (node (lf 13624254603) (lf 3408183) (lf 5903624713299868942348) (lf 13624254603)) (node (lf 828759099802173604) (lf 117656804573268) (lf 936856481612562500) (lf 828759099802173604)) (node (lf 118211393151171) (lf 125356405981236) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 1144040757645852756) (lf 892971) (lf 892971))) (node (node (lf 5570256915) (lf 3342687) (lf 891790798524825614) (lf 5570256915)) (node (lf 105015240155307) (lf 1116991674238566452) (lf 105015240155307) (lf 105015240155307)) (node (lf 8781587041621250719886) (lf 117653516222518) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510795824) (lf 1022407284896333838) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671579275) (lf 1294471) (lf 1153025968546758682) (lf 10671579275)) (node (lf 101716973740181) (lf 10604216410) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1116994970223067194) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 1022425977802244128) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1613957) (lf 3211535) (lf 103361073143868) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 622599) (lf 1153025970023153712) (lf 88253503491431971867082756)) (node (lf 69823216705591) (lf 11677679662) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 1080990361923141708) (lf 1859779) (lf 1859779))) (node (node (lf 1171471) (lf 3359043) (lf 1153018271025725452) (lf 1171471)) (node (lf 12550758539) (lf 117656804884566) (lf 999913473465630800) (lf 12550758539)) (node (lf 7047028805) (lf 1116991671688134708) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 1117010363654537302) (lf 1958091) (lf 1958091))) (node (node (lf 83418980840614172431630340) (lf 3342697) (lf 1153009475469443092) (lf 83418980840614172431630340)) (node (lf 62125695688749) (lf 1026922980225876026) (lf 62125695688749) (lf 62125695688749)) (node (lf 16174948559) (lf 1035953265466703926) (lf 16174948559) (lf 16174948559)) (node (lf 974899) (lf 1022407285298987028) (lf 974899) (lf 974899))) (node (node (lf 12684894357) (lf 810743599498428462) (lf 1153022670414479392) (lf 12684894357)) (node (lf 9002857885867424645268) (lf 9371756731943835041836) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12691900403601495457816) (lf 13825114190) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 141303956054201) (lf 1022424878559035428) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 335889) (lf 3162395) (lf 1022435875822960708) (lf 335889)) (node (lf 56628540153895) (lf 15301927012) (lf 936849884542795832) (lf 56628540153895)) (node (lf 97322144410151951708749891) (lf 95663552102446) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 65427989127239) (lf 9150548944137946316878) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 7600842263877932630150) (lf 3457357) (lf 7674512145478718750734) (lf 7600842263877932630150)) (node (lf 95119232770189) (lf 125353386279012) (lf 95119232770189) (lf 95119232770189)) (node (lf 113263322349706) (lf 102260219002934) (lf 113263322349706) (lf 113263322349706)) (node (lf 8389501005) (lf 1144040757646032998) (lf 8389501005) (lf 8389501005))) (node (node (lf 7895918115861830975622) (lf 3506547) (lf 1153043560330412052) (lf 7895918115861830975622)) (node (lf 1080961229026328744) (lf 117658348077132) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 46734814781461) (lf 117660227125306) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 1022405086409916438) (lf 1859795) (lf 1859795))) (node (node (lf 87421577519247) (lf 837768495797583924) (lf 1153012775078117412) (lf 87421577519247)) (node (lf 66524279136309) (lf 11543461932) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696389844702937114) (lf 17046683732) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1711436586065756220) (lf 1022424878693253158) (lf 1711436586065756220) (lf 1711436586065756220))))) (node (node (node (node (lf 286731) (lf 9408965512754617893054) (lf 124806381764656) (lf 286731)) (node (lf 19327623184) (lf 113258757996598) (lf 1153018272770555942) (lf 19327623184)) (node (lf 34638576115739) (lf 963864884297777196) (lf 34638576115739) (lf 34638576115739)) (node (lf 1827033) (lf 136354877866086) (lf 1827033) (lf 1827033))) (node (node (lf 1646761) (lf 3326247) (lf 124809066119256) (lf 1646761)) (node (lf 3288670245) (lf 136348502523980) (lf 1153029269497610302) (lf 3288670245)) (node (lf 125357547602052) (lf 1144013269854765108) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454227529) (lf 1144031961552699476) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14026940557) (lf 3227993) (lf 6936768483318561112078) (lf 14026940557)) (node (lf 61026184060967) (lf 95668115439662) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858300615) (lf 6040420406) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194287) (lf 1022421578413490188) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563877013) (lf 3441023) (lf 1153035863883120662) (lf 14563877013)) (node (lf 31339638579237) (lf 10604216404) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511405016791359471638) (lf 927843786141843514) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 1022435873004388378) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597579) (lf 3178761) (lf 855787289937690684) (lf 1597579)) (node (lf 11476967587) (lf 102260219002885) (lf 140748629278758) (lf 11476967587)) (node (lf 33539064504365) (lf 95665833558062) (lf 33539064504365) (lf 33539064504365)) (node (lf 17248755921) (lf 131948912214092) (lf 17248755921) (lf 17248755921))) (node (node (lf 13624369291) (lf 3227961) (lf 7674539165976971395084) (lf 13624369291)) (node (lf 3959791659) (lf 126452763508820) (lf 140750642544708) (lf 3959791659)) (node (lf 7896134315035445444742) (lf 12080611380) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909355) (lf 1144050653250650196) (lf 909355) (lf 909355))) (node (node (lf 14161191059) (lf 3424613) (lf 1153035863346249742) (lf 14161191059)) (node (lf 105015240155279) (lf 10603888694) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712209) (lf 136347495596086) (lf 1712209) (lf 1712209)) (node (lf 1153054011731837136) (lf 846754801915494414) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 102815008776339) (lf 117658348478550) (lf 140747823972378) (lf 102815008776339)) (node (lf 103916265447573) (lf 125354929782884) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076770979996205891734) (lf 9372062984415078187066) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440295513) (lf 1022435873407041568) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 319495) (lf 3178773) (lf 140752723607612) (lf 319495)) (node (lf 99517413499043) (lf 688133) (lf 1153030368069730352) (lf 99517413499043)) (node (lf 105015911243935) (lf 136351119769646) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731139018789) (lf 1144046255204073548) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81605370723237347941498886) (lf 3227973) (lf 7010609501709550452748) (lf 81605370723237347941498886)) (node (lf 26941055131661) (lf 131950321729626) (lf 140751984722008) (lf 26941055131661)) (node (lf 13490512069) (lf 98964368736308) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 125352647884890) (lf 2056395) (lf 2056395))) (node (node (lf 12147957909) (lf 3457387) (lf 7674638249566820237332) (lf 12147957909)) (node (lf 11215841098488869093392) (lf 13825720398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16174948497) (lf 1080990361923141686) (lf 16174948497) (lf 16174948497)) (node (lf 111830139851395718072385586) (lf 1022418280415428628) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1548449) (lf 11678031918) (lf 1153029267484344352) (lf 1548449)) (node (lf 34638441930791) (lf 94564040228908) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 126457662455886) (lf 14564384969) (lf 14564384969)) (node (lf 1121531563521802424) (lf 1022439172210409508) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 598057) (lf 3178785) (lf 140754334285892) (lf 598057)) (node (lf 88859811084653856798556166) (lf 15436144742) (lf 140749837238328) (lf 88859811084653856798556166)) (node (lf 13624729795) (lf 963865986091106350) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563297027211302) (lf 1080977167783510094) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1140973581) (lf 3178833) (lf 8191029986742780477454) (lf 1140973581)) (node (lf 103915728511117) (lf 126452897906790) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 1116994970222805046) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175177901) (lf 138001326563388) (lf 16175177901) (lf 16175177901))) (node (node (lf 1253401) (lf 3408249) (lf 7305658333195195957270) (lf 1253401)) (node (lf 1080961228892078224) (lf 10604216396) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308436063486623764) (lf 131953878499386) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007157) (lf 1022424877619511318) (lf 2007157) (lf 2007157))) (node (node (lf 122606218076303) (lf 12080701492) (lf 792723701350400036) (lf 122606218076303)) (node (lf 11511025036863824265240) (lf 136350985551916) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232909938767) (lf 131955757547606) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089087) (lf 1022435873809694758) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548899) (lf 17249018097) (lf 846777891659677752) (lf 548899)) (node (lf 1319071) (lf 117653515976711) (lf 846767996390572070) (lf 1319071)) (node (lf 94905178124558541550600218) (lf 8855464070661142249516) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967054545) (lf 16107143280) (lf 14967054545) (lf 14967054545))) (node (node (lf 1812045835) (lf 3457327) (lf 140752723886174) (lf 1812045835)) (node (lf 7046832169) (lf 963883579015348302) (lf 1153040264614051902) (lf 7046832169)) (node (lf 56630687948871) (lf 7896044232040197341236) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 139646433181780) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674638256168252850316) (lf 3391835) (lf 1153022669206519822) (lf 7674638256168252850316)) (node (lf 34637770711055) (lf 95668115554350) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 136347495530550) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718415) (lf 1022435872064864268) (lf 17114718415) (lf 17114718415))) (node (node (lf 1269787) (lf 125353386082309) (lf 140747555536918) (lf 1269787)) (node (lf 33538930286613) (lf 1080981568917209174) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653084887) (lf 1144016568389894202) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800663) (lf 1022408385615937568) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 1022425979681292348) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 1080966174076698682) (lf 7010609521500759752752) (lf 8338730055520019054755)) (node (lf 1423205656064114732) (lf 7896044228741662457902) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1153043564894748832) (lf 125351037190220) (lf 1153043564894748832) (lf 1153043564894748832))) (node (node (lf 9887652990688889487364) (lf 3391803) (lf 7674584201973245181964) (lf 9887652990688889487364)) (node (lf 3959775267) (lf 139646903238740) (lf 1153035867104346182) (lf 3959775267)) (node (lf 8486466157489704943750) (lf 1116991671688069172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133264657432618) (lf 1117010363385856086) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013756563) (lf 3408231) (lf 1153043559927758862) (lf 12013756563)) (node (lf 131403384938639) (lf 136350046027830) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418185) (lf 1080981565829988406) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011731607728) (lf 936826794463068174) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12684894363) (lf 131951999639664) (lf 1153012774809681952) (lf 12684894363)) (node (lf 134702591025301) (lf 131951999549552) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603593) (lf 14362001484) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872496543863466164280) (lf 140748226584608) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1368199) (lf 3293461) (lf 936853182742134846) (lf 1368199)) (node (lf 125906229502117) (lf 14362386518) (lf 1153043562209460272) (lf 125906229502117)) (node (lf 105015844126878) (lf 1080959575597350958) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076771388835266596) (lf 113255738146894) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 113810124972175) (lf 3162439) (lf 7674728317161321299980) (lf 113810124972175)) (node (lf 26941055082509) (lf 9060712538) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270277) (lf 9371972909123995729972) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 1144050653250650202) (lf 1941613) (lf 1941613))) (node (node (lf 10256777027746147745798) (lf 3408241) (lf 828743702276407316) (lf 10256777027746147745798)) (node (lf 97318524526761) (lf 15302115428) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 1117024657037197366) (lf 6107603027) (lf 6107603027)) (node (lf 2007251) (lf 1022424877485293588) (lf 2007251) (lf 2007251))) (node (node (lf 846764701211852940) (lf 963865983540641797) (lf 8191291205416773091360) (lf 846764701211852940)) (node (lf 34638307680295) (lf 102266124582956) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711884953) (lf 139651802185806) (lf 16711884953) (lf 16711884953)) (node (lf 1024123) (lf 140754334023716) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1253511) (lf 3326241) (lf 124807858159686) (lf 1253511)) (node (lf 127005338443943) (lf 16643981319) (lf 1153025970828460092) (lf 127005338443943)) (node (lf 1613893) (lf 9371972905825460846638) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 1026933973060452430) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2214731789) (lf 3293521) (lf 7305631307199385174030) (lf 2214731789)) (node (lf 130303739076749) (lf 1144046255204073479) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249124497688531337228) (lf 688182) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523751535) (lf 1022398488668962828) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893719) (lf 3187075) (lf 6936768487716607623190) (lf 5972893719)) (node (lf 3959873587) (lf 113260301598798) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587207) (lf 927843783054819386) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131061) (lf 1022439171270885398) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365592727) (lf 1035926879402246196) (lf 8191201135623248773156) (lf 122608365592727)) (node (lf 136901614280857) (lf 94564040409132) (lf 136901614280857) (lf 136901614280857)) (node (lf 1576329145188270158) (lf 15301640282) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 14093884496544902529086) (lf 140754334040102) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 286725) (lf 141304358756543) (lf 1130506872374657072) (lf 286725)) (node (lf 8191210140627843104910) (lf 102263507337270) (lf 936838889426518052) (lf 8191210140627843104910)) (node (lf 136351858360472) (lf 927836086876094508) (lf 136351858360472) (lf 136351858360472)) (node (lf 14966972575) (lf 17046683738) (lf 14966972575) (lf 14966972575))) (node (node (lf 1384581) (lf 3309861) (lf 1022439175163199568) (lf 1384581)) (node (lf 1035923583082487942) (lf 1106044) (lf 8191291220809935880252) (lf 1035923583082487942)) (node (lf 55531042086981) (lf 98961147215924) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 9372062995410194464846) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436219409) (lf 3490133) (lf 7674584203072756809742) (lf 5436219409)) (node (lf 8707709974640019669132) (lf 11544018988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61029271347279) (lf 16107044918) (lf 61029271347279) (lf 61029271347279)) (node (lf 7449927727) (lf 1022408384273760268) (lf 7449927727) (lf 7449927727))) (node (node (lf 5972959257) (lf 3441021) (lf 7674692293861860409366) (lf 5972959257)) (node (lf 12550840499) (lf 113260301877326) (lf 12550840499) (lf 12550840499)) (node (lf 52232641470535) (lf 1116994970222952506) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852564533) (lf 1022413882771505178) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1597573) (lf 3260675) (lf 936849884207251512) (lf 1597573)) (node (lf 2617548835) (lf 131950321729590) (lf 1153025969352065062) (lf 2617548835)) (node (lf 105015911211163) (lf 927837185984872494) (lf 105015911211163) (lf 105015911211163)) (node (lf 17248805025) (lf 113255335444556) (lf 17248805025) (lf 17248805025))) (node (node (lf 9597722763) (lf 3375413) (lf 7674485122781442850828) (lf 9597722763)) (node (lf 11879653541) (lf 113258758373454) (lf 891820485338775620) (lf 11879653541)) (node (lf 118210990497987) (lf 12080283700) (lf 118210990497987) (lf 118210990497987)) (node (lf 909421) (lf 1080990361923141716) (lf 909421) (lf 909421))) (node (node (lf 5570207763) (lf 3162463) (lf 1153029266276384782) (lf 5570207763)) (node (lf 91277957943850287122137102) (lf 12080889908) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122609439662223) (lf 1080977167783411766) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129454063665) (lf 1022398488803180558) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1270064576834265106) (lf 1294341) (lf 1153022670011826202) (lf 1270064576834265106)) (node (lf 93091568025198314593337364) (lf 126454441230426) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 9371909862027747311674) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 1022420480244023328) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1155205) (lf 3260685) (lf 1022435875286089788) (lf 1155205)) (node (lf 55528357437477) (lf 1144016568994218042) (lf 8191201142220318539824) (lf 55528357437477)) (node (lf 103916332548268) (lf 113261375242286) (lf 103916332548268) (lf 103916332548268)) (node (lf 811043) (lf 1117018059967332428) (lf 811043) (lf 811043))) (node (node (lf 11610988683) (lf 3244351) (lf 7231916387398939181068) (lf 11610988683)) (node (lf 12550791339) (lf 1080981567373705302) (lf 140750776762438) (lf 12550791339)) (node (lf 7047028807) (lf 1026919677798547508) (lf 7047028807) (lf 7047028807)) (node (lf 1941675) (lf 8855473100950141190230) (lf 1941675) (lf 1941675))) (node (node (lf 46732801155093) (lf 3228009) (lf 6789122476433113088020) (lf 46732801155093)) (node (lf 8781505959783715618958) (lf 927843788423544890) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716465226405969936) (lf 131948912263222) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 958515) (lf 140752723230734) (lf 958515) (lf 958515))) (node (node (lf 1269901) (lf 1080958477495304236) (lf 7231952427191074488352) (lf 1269901)) (node (lf 9002857885867424759956) (lf 9150368781461153497132) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426865689) (lf 16643981388) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905775325369) (lf 846766896543399972) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 598023) (lf 3277079) (lf 124807321288766) (lf 598023)) (node (lf 8412526040113757855876) (lf 1106010) (lf 1153025970560024632) (lf 8412526040113757855876)) (node (lf 1144019321196232862) (lf 927837189072076846) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1099004218327990436) (lf 1144027563506171982) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 113811198828687) (lf 3342663) (lf 1153040261258608652) (lf 113811198828687)) (node (lf 97318390292645) (lf 1117018060839911524) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107553867) (lf 12482723894) (lf 6107553867) (lf 6107553867)) (node (lf 8389501029) (lf 1144039658134405220) (lf 8389501029) (lf 8389501029))) (node (node (lf 118208171548823) (lf 3391859) (lf 1153025968144105492) (lf 118208171548823)) (node (lf 132503030833321) (lf 17046945918) (lf 132503030833321) (lf 132503030833321)) (node (lf 117661905731730) (lf 12482871354) (lf 117661905731730) (lf 117661905731730)) (node (lf 2023603) (lf 124804502716436) (lf 2023603) (lf 2023603))) (node (node (lf 105014166282391) (lf 1144009971924451374) (lf 6789149506826970382372) (lf 105014166282391)) (node (lf 93696104730988573316399126) (lf 113261241024556) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 50033349713947) (lf 16107044948) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056379) (lf 1130506871703568422) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 286727) (lf 9445881521099734106302) (lf 936845487771353136) (lf 286727)) (node (lf 158331889188880) (lf 1105974) (lf 6789194543922755797030) (lf 158331889188880)) (node (lf 34638710399003) (lf 9371873825534146887724) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699579551) (lf 15301836900) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1646737) (lf 3227943) (lf 140751448006736) (lf 1646737)) (node (lf 3288670247) (lf 17046757502) (lf 1153043563014766652) (lf 3288670247)) (node (lf 97926681115943860034904068) (lf 1035926877187260468) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755017) (lf 1080981565829988436) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14026940559) (lf 3424599) (lf 7674593210272011567118) (lf 14026940559)) (node (lf 26941189349391) (lf 1026915283644481580) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 113254932774966) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194343) (lf 1022418279878557708) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416393367) (lf 3359103) (lf 8191246163922941165590) (lf 12416393367)) (node (lf 12550824083) (lf 126454441230420) (lf 12550824083) (lf 12550824083)) (node (lf 65427317907479) (lf 8412643141396086767674) (lf 65427317907479) (lf 65427317907479)) (node (lf 16443547829) (lf 1022424877887946778) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597575) (lf 3482023) (lf 124806918635576) (lf 1597575)) (node (lf 3422871587) (lf 12483338298) (lf 1153035864956862502) (lf 3422871587)) (node (lf 9224218816401005428890) (lf 1035923578652377134) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2105553) (lf 1144027563506122828) (lf 2105553) (lf 2105553))) (node (node (lf 10403045515) (lf 3424567) (lf 7231790286609372577804) (lf 10403045515)) (node (lf 1400875) (lf 125353251864660) (lf 1153035866970128452) (lf 1400875)) (node (lf 127007486173379) (lf 126455917625396) (lf 127007486173379) (lf 127007486173379)) (node (lf 909411) (lf 1117024657037197396) (lf 909411) (lf 909411))) (node (node (lf 10134659219) (lf 3514795) (lf 1153030365788028942) (lf 10134659219)) (node (lf 97318524510351) (lf 1294390) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297806) (lf 6040485942) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507191877809) (lf 1022408384407977998) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12550660251) (lf 10604306508) (lf 1153029267081691162) (lf 12550660251)) (node (lf 103915996995749) (lf 139648580960346) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571270) (lf 102262903619642) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 936836690067718176) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1105927) (lf 3244303) (lf 124807187071036) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 1105996) (lf 7674728336952530599984) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 125356003328046) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 1117019159478976588) (lf 1859747) (lf 1859747))) (node (node (lf 43433863553039) (lf 3490115) (lf 7010591487311040937996) (lf 43433863553039)) (node (lf 6862972516324592599178) (lf 1144031961552699399) (lf 1153043564356943952) (lf 6862972516324592599178)) (node (lf 5973352521) (lf 1144013269855010868) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 9372062999808240975958) (lf 1958059) (lf 1958059))) (node (node (lf 10182981059645284720644) (lf 3359083) (lf 7010510426915794632724) (lf 10182981059645284720644)) (node (lf 62125695688745) (lf 1116994972773449786) (lf 62125695688745) (lf 62125695688745)) (node (lf 14027448465) (lf 1080989262411497526) (lf 14027448465) (lf 14027448465)) (node (lf 811091) (lf 1022408384810631188) (lf 811091) (lf 811091))) (node (node (lf 1319061) (lf 95666437537838) (lf 1153024869437767712) (lf 1319061)) (node (lf 34638441930803) (lf 11543167020) (lf 34638441930803) (lf 34638441930803)) (node (lf 103972048106303450790821912) (lf 117661569302606) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1153058410315284696) (lf 1022425978070679588) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 598033) (lf 3195163) (lf 1022439174357893188) (lf 598033)) (node (lf 30239724199971) (lf 15435874309) (lf 1153035866164822072) (lf 30239724199971)) (node (lf 13356277955) (lf 1080959575597416494) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 963883578277150798) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7600842271574581174406) (lf 3490125) (lf 1153002877996924942) (lf 7600842271574581174406)) (node (lf 103915728511141) (lf 1080990363466727526) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388921869) (lf 963872580610506806) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389500973) (lf 1117024657305698416) (lf 8389500973) (lf 8389500973))) (node (node (lf 963853893275631750) (lf 3539315) (lf 140747421319188) (lf 963853893275631750)) (node (lf 8855234388183685070992) (lf 10603937868) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48933972254741) (lf 12482986042) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 1022408384944848918) (lf 1859763) (lf 1859763))) (node (node (lf 105014032031895) (lf 12080021509) (lf 6936768495413189017636) (lf 105014032031895)) (node (lf 66524279136297) (lf 125355869110316) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696388194831515674) (lf 14362034262) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436586065690684) (lf 1022425978204897318) (lf 1711436586065690684) (lf 1711436586065690684))))) (node (node (node (node (lf 548875) (lf 141304358969585) (lf 140749300326448) (lf 548875)) (node (lf 158331889188880) (lf 8926167094) (lf 7010591501604692099110) (lf 158331889188880)) (node (lf 32439015923739) (lf 963864886579478572) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827025) (lf 15436054630) (lf 1827025) (lf 1827025))) (node (node (lf 7379454317793767374980) (lf 3457325) (lf 140751984681048) (lf 7379454317793767374980)) (node (lf 3825541157) (lf 9060712524) (lf 1153030369009254462) (lf 3825541157)) (node (lf 125357748953220) (lf 102266661453876) (lf 125357748953220) (lf 125357748953220)) (node (lf 62129454227497) (lf 131948912263252) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879587985) (lf 3277145) (lf 7674638246268285353998) (lf 11879587985)) (node (lf 34637904994319) (lf 927837191353778222) (lf 34637904994319) (lf 34637904994319)) (node (lf 122609573945547) (lf 125351037075510) (lf 122609573945547) (lf 122609573945547)) (node (lf 17114718439) (lf 1022424876948422668) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416458905) (lf 3473791) (lf 1153040261929697302) (lf 12416458905)) (node (lf 33538661834773) (lf 139648580960340) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610110882003) (lf 9371873833230728282170) (lf 122610110882003) (lf 122610110882003)) (node (lf 8121147479) (lf 1022439171539320858) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1335443) (lf 3211529) (lf 882808887701962812) (lf 1335443)) (node (lf 12013838499) (lf 963872583899070522) (lf 6936804530807277813808) (lf 12013838499)) (node (lf 68723570860085) (lf 102266258800686) (lf 68723570860085) (lf 68723570860085)) (node (lf 14564335777) (lf 136347495596108) (lf 14564335777) (lf 14564335777))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 6493974566855176880140) (lf 7453250302387237781643)) (node (lf 3020251147) (lf 131950321729620) (lf 7969930297422576746566) (lf 3020251147)) (node (lf 8486430125394151096454) (lf 139650057355316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811083) (lf 139646433460308) (lf 811083) (lf 811083))) (node (node (lf 10403111059) (lf 3457381) (lf 8191327224318187470862) (lf 10403111059)) (node (lf 131404458762415) (lf 117658348077110) (lf 131404458762415) (lf 131404458762415)) (node (lf 62127843434573) (lf 117653784674358) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153054011731837104) (lf 1022420479036063758) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 102815008776331) (lf 10604306522) (lf 7674584212968361459744) (lf 102815008776331)) (node (lf 134702859493557) (lf 1080990365010231398) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061472918) (lf 1144016568390221882) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440164409) (lf 999887084851019808) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 581639) (lf 3195157) (lf 140750105829436) (lf 581639)) (node (lf 125906229436579) (lf 1089620) (lf 936845486496284720) (lf 125906229436579)) (node (lf 140200551866543) (lf 11677958190) (lf 140200551866543) (lf 140200551866543)) (node (lf 64328208785445) (lf 136347764326476) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 9961593105863934074886) (lf 3260741) (lf 8191201122429109239820) (lf 9961593105863934074886)) (node (lf 33538124898341) (lf 131950455947354) (lf 140752387375198) (lf 33538124898341)) (node (lf 14027399367) (lf 8486529193584326639668) (lf 14027399367) (lf 14027399367)) (node (lf 2056363) (lf 126452159529050) (lf 2056363) (lf 2056363))) (node (node (lf 810731505810817156) (lf 3506539) (lf 1153018271562596372) (lf 810731505810817156)) (node (lf 91882494582086001678942224) (lf 1294420) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1080978823360086160) (lf 1117019159478976566) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2023669) (lf 846758100450377748) (lf 2023669) (lf 2023669))) (node (node (lf 1220749) (lf 11677319175) (lf 7674737335355692335136) (lf 1220749)) (node (lf 34638441930775) (lf 1035922479140749356) (lf 34638441930775) (lf 34638441930775)) (node (lf 16711885015) (lf 131955220676686) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315055288) (lf 124805576458276) (lf 1153058410315055288) (lf 1153058410315055288)))) (node (node (node (lf 79791760605869320014184452) (lf 3211553) (lf 1022431477910601798) (lf 79791760605869320014184452)) (node (lf 88859811120682653817520134) (lf 16107217008) (lf 7231979464182001549372) (lf 88859811120682653817520134)) (node (lf 14161600707) (lf 1035923578652672046) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 1117005965339344974) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731791) (lf 3211601) (lf 1153003977508569102) (lf 2214731791)) (node (lf 130304812916909) (lf 1144040758250029158) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124497688531386436) (lf 1144016568389681206) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906676909) (lf 124807724097604) (lf 15906676909) (lf 15906676909))) (node (node (lf 1677910037) (lf 3424633) (lf 8191102048734865047574) (lf 1677910037)) (node (lf 1466419) (lf 139648580960332) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 136351925076026) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389599349) (lf 1022425977131155478) (lf 8389599349) (lf 8389599349))) (node (node (lf 122608365592731) (lf 98964972666932) (lf 1153018272636338212) (lf 122608365592731)) (node (lf 94300641405253634983526424) (lf 11543740460) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 69825364451415) (lf 136353804124246) (lf 69825364451415) (lf 69825364451415)) (node (lf 69826975096895) (lf 1022439172344627238) (lf 69826975096895) (lf 69826975096895))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304291852528) (lf 1022420481854636088) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 125351036895237) (lf 1153024869840420902) (lf 10805829785)) (node (lf 94905178115550791936065562) (lf 6862999539014284247086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17248805081) (lf 139654083887216) (lf 17248805081) (lf 17248805081))) (node (node (lf 2885787659) (lf 3211569) (lf 17181728872) (lf 2885787659)) (node (lf 7046897705) (lf 113258758094926) (lf 1153043563148984382) (lf 7046897705)) (node (lf 98530627489893313900199942) (lf 837768492777685044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807456308923179341512744) (lf 1035953265466703956) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1204243) (lf 3440987) (lf 1153024868229808142) (lf 1204243)) (node (lf 91276186993368266130636814) (lf 1035923582410866734) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 122609573945487) (lf 8322121782) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718383) (lf 1022439170599796748) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738707987) (lf 136348368306183) (lf 7674566195271317061658) (lf 50031738707987)) (node (lf 31339638464533) (lf 1117010365936238678) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881943) (lf 963872580879171642) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 1022413883174158368) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 106501) (lf 3326217) (lf 1130512370738184252) (lf 106501)) (node (lf 1351717) (lf 1116994971095728186) (lf 7231970450385677025328) (lf 1351717)) (node (lf 103916399665325) (lf 837765194242801710) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859683) (lf 131948912263244) (lf 1859683) (lf 1859683))) (node (node (lf 9887797105876965343236) (lf 3440955) (lf 8191093036038052151308) (lf 9887797105876965343236)) (node (lf 11745468587) (lf 1026938369496236039) (lf 8191327255104513048646) (lf 11745468587)) (node (lf 1646665) (lf 1144013269854945332) (lf 1646665) (lf 1646665)) (node (lf 1958125) (lf 117656066408534) (lf 1958125) (lf 1958125))) (node (node (lf 14161240211) (lf 3424615) (lf 140747018665998) (lf 14161240211)) (node (lf 7010555477762724118670) (lf 10604216374) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418129) (lf 1117010363385823286) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011597390000) (lf 1022431474152505358) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1319067) (lf 136350046150776) (lf 6936768493214165762080) (lf 1319067)) (node (lf 103915996881045) (lf 1144046257351671920) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 737356) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872496543863466033208) (lf 140752723378208) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1630343) (lf 3326229) (lf 1022431477373730878) (lf 1630343)) (node (lf 6641602578041397330052) (lf 14362402902) (lf 140749300367408) (lf 6641602578041397330052)) (node (lf 139650796044462) (lf 1144009971320061998) (lf 139650796044462) (lf 139650796044462)) (node (lf 134705543946405) (lf 1026933971449708622) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 113811198713999) (lf 3211591) (lf 882782499758440460) (lf 113811198713999)) (node (lf 33538393350157) (lf 139647037456474) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564335817) (lf 8855473082258443518004) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 139646433460314) (lf 7584194661) (lf 7584194661))) (node (node (lf 84023517546404981246148614) (lf 3441009) (lf 1153022669609173012) (lf 84023517546404981246148614)) (node (lf 97318524526737) (lf 15436333158) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107619411) (lf 131949717749814) (lf 6107619411) (lf 6107619411)) (node (lf 2007219) (lf 1022425976996937748) (lf 2007219) (lf 2007219))) (node (node (lf 88521357615255) (lf 963865983540641799) (lf 1153035864554209312) (lf 88521357615255)) (node (lf 34638307581975) (lf 837764093791649836) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117012018962432152) (lf 14362001492) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1040507) (lf 1022413883576811558) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384583) (lf 3178789) (lf 140752723689542) (lf 1384583)) (node (lf 127005338427555) (lf 16644104312) (lf 8191237177614407335996) (lf 127005338427555)) (node (lf 46734412128323) (lf 8855473078959908634670) (lf 46734412128323) (lf 46734412128323)) (node (lf 1071983720075411622) (lf 9371972923417646891086) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288473613) (lf 3342673) (lf 7674566188674247294990) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 136348502556792) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 14362001462) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1022399588180606988) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214797333) (lf 3219847) (lf 1153018271696814102) (lf 2214797333)) (node (lf 3691405347) (lf 1026933975342153806) (lf 3691405347) (lf 3691405347)) (node (lf 52232775721031) (lf 102260219150394) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 124804636934166) (lf 8389566565) (lf 8389566565))) (node (node (lf 122608365592719) (lf 1080962875541815348) (lf 1153024869706203172) (lf 122608365592719)) (node (lf 101716906541208) (lf 1026915279751970860) (lf 101716906541208) (lf 101716906541208)) (node (lf 14967038159) (lf 15435874394) (lf 14967038159) (lf 14967038159)) (node (lf 14093884496544902398014) (lf 1022418282294476848) (lf 14093884496544902398014) (lf 14093884496544902398014)))))) (node (node (node (node (node (lf 548869) (lf 140204310257855) (lf 1022424879364341808) (lf 548869)) (node (lf 8191210140627843072142) (lf 442373) (lf 1153035864822644772) (lf 8191210140627843072142)) (node (lf 1116994424494424216) (lf 927836087278747692) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 17114587295) (lf 126459138850916) (lf 17114587295) (lf 17114587295))) (node (node (lf 1646725) (lf 3326245) (lf 124808529248336) (lf 1646725)) (node (lf 1035923583015338118) (lf 17046683653) (lf 1153035866433257532) (lf 1035923583015338118)) (node (lf 97926090784102505085681668) (lf 927840484519755828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273498697) (lf 1144027563506499662) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9731956877) (lf 3539285) (lf 1153011674090078222) (lf 9731956877)) (node (lf 8707709976289488437388) (lf 94568603811884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784527) (lf 16643981366) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 792710506875322380) (lf 8523735119) (lf 8523735119))) (node (node (lf 5973155865) (lf 3473789) (lf 1153024868766679062) (lf 5973155865)) (node (lf 12148170915) (lf 1144027565653999694) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470487) (lf 102262903504954) (lf 52232641470487) (lf 52232641470487)) (node (lf 7852433461) (lf 846761398985261082) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1138823) (lf 3293443) (lf 1022431476971077688) (lf 1138823)) (node (lf 2885984291) (lf 136348368306230) (lf 8191246172719034187814) (lf 2885984291)) (node (lf 9224227824150620029098) (lf 95663149203502) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777873) (lf 1080977167783411788) (lf 1777873) (lf 1777873))) (node (node (lf 10403029131) (lf 3424565) (lf 8190993956846249820172) (lf 10403029131)) (node (lf 12416524453) (lf 1144027564110495822) (lf 1153030369411907652) (lf 12416524453)) (node (lf 118211393167559) (lf 117659824472116) (lf 118211393167559) (lf 118211393167559)) (node (lf 893027) (lf 1117019159478976596) (lf 893027) (lf 893027))) (node (node (lf 1812127763) (lf 3244383) (lf 7674737325460087685134) (lf 1812127763)) (node (lf 91277957943849737030778894) (lf 927840489888661556) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8781650092566125297862) (lf 1117005965339246646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577312605488510992464) (lf 1022399588314824718) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1270064576834265098) (lf 1294469) (lf 7674692296060883664922) (lf 1270064576834265098)) (node (lf 93091568025196665124454420) (lf 131951999451226) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 1026922976333479994) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 855771896774901792) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1220741) (lf 3326221) (lf 999902478013808700) (lf 1220741)) (node (lf 55528894308389) (lf 622597) (lf 846773493948710960) (lf 55528894308389)) (node (lf 1564735) (lf 11677630510) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 125352647884876) (lf 1876195) (lf 1876195))) (node (node (lf 11611021453) (lf 3350935) (lf 7674638245168773726220) (lf 11611021453)) (node (lf 11745452171) (lf 1117010364258517078) (lf 8191327260602071187536) (lf 11745452171)) (node (lf 5436416069) (lf 1035926877187506228) (lf 5436416069) (lf 5436416069)) (node (lf 1958115) (lf 1035945570361720918) (lf 1958115) (lf 1958115))) (node (node (lf 10182836929063844724740) (lf 3260777) (lf 7674566191972782178324) (lf 10182836929063844724740)) (node (lf 8781505959233624260750) (lf 963872585442574394) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448521) (lf 136347495645238) (lf 14027448521) (lf 14027448521)) (node (lf 974947) (lf 140754333843470) (lf 974947) (lf 974947))) (node (node (lf 1548443) (lf 94566926483500) (lf 7674674284960909033504) (lf 1548443)) (node (lf 9002839869819446395028) (lf 98967589650476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900403601495457864) (lf 1015884) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 141303956283609) (lf 1022420480512458788) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 204805) (lf 3293463) (lf 1022425980218163268) (lf 204805)) (node (lf 1368103) (lf 15301910628) (lf 1153029269094957112) (lf 1368103)) (node (lf 1597507) (lf 9371873826633658515502) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 8412679181188222074958) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 6420178585566483398790) (lf 3375437) (lf 1153043559793541132) (lf 6420178585566483398790)) (node (lf 103915728511147) (lf 1117018059967332359) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893198019) (lf 102259682132022) (lf 13893198019) (lf 13893198019)) (node (lf 7315693645) (lf 9150666050922397696102) (lf 7315693645) (lf 7315693645))) (node (node (lf 118208171532435) (lf 3424627) (lf 936830093333495828) (lf 118208171532435)) (node (lf 132503030833297) (lf 113260301500492) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972369477) (lf 113262180548666) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056419) (lf 140752723279892) (lf 2056419) (lf 2056419))) (node (node (lf 122606352326807) (lf 98964972421172) (lf 7010510435711887654948) (lf 122606352326807)) (node (lf 1515577) (lf 11543412780) (lf 1515577) (lf 1515577)) (node (lf 12765696389844703002698) (lf 16643981396) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1711436586065756268) (lf 1022421580158320678) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 548871) (lf 9445881521099733975230) (lf 972874283179769904) (lf 548871)) (node (lf 158331889188880) (lf 8926101558) (lf 6936768496512700645414) (lf 158331889188880)) (node (lf 33539064487963) (lf 94564040474668) (lf 33539064487963) (lf 33539064487963)) (node (lf 140202699514015) (lf 139653278580836) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1384601) (lf 3260711) (lf 140754334384208) (lf 1384601)) (node (lf 3825541159) (lf 113258757996620) (lf 140750105673788) (lf 3825541159)) (node (lf 109964384813188) (lf 1080962874132054068) (lf 109964384813188) (lf 109964384813188)) (node (lf 66527500754985) (lf 1117010363385823316) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805715085) (lf 3178841) (lf 8191102044336818536462) (lf 10805715085)) (node (lf 34637904994343) (lf 94568604205100) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364581849158054887438) (lf 5637767222) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114734831) (lf 846753702403866636) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563877015) (lf 3383707) (lf 1153030366324899862) (lf 14563877015)) (node (lf 1482805) (lf 131951999451220) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 8855364999165921312826) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 1022425977399590938) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1204363) (lf 3514795) (lf 140749837197368) (lf 1204363)) (node (lf 3422904355) (lf 12483354682) (lf 1153040263003439142) (lf 3422904355)) (node (lf 9224227823600260169882) (lf 1080959575597170734) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1712289) (lf 117653516222540) (lf 1712289) (lf 1712289))) (node (node (lf 11476787339) (lf 3473719) (lf 7674512144379207122956) (lf 11476787339)) (node (lf 3154485291) (lf 125351037140999) (lf 1153040265016705092) (lf 3154485291)) (node (lf 127008023044291) (lf 131953475846196) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007727) (lf 1144046255204073556) (lf 1007727) (lf 1007727))) (node (node (lf 10403094675) (lf 3375461) (lf 8191291195521168441358) (lf 10403094675)) (node (lf 105015240155303) (lf 10603823158) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781650092566125265038) (lf 126450682986550) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057660081) (lf 1022413881966198798) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12550627475) (lf 113260301967438) (lf 936833391868379162) (lf 12550627475)) (node (lf 99517816152213) (lf 1035953269224816740) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 8486529196882861523002) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 1022431475360464928) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 122887) (lf 3260687) (lf 138001326604348) (lf 122887)) (node (lf 88255274414891845003001860) (lf 13825515598) (lf 882802290967740464) (lf 88255274414891845003001860)) (node (lf 69823216672815) (lf 126455514972206) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 126452159529036) (lf 1876069) (lf 1876069))) (node (node (lf 9961448974183116652550) (lf 3178821) (lf 7674674273965792755724) (lf 9961448974183116652550)) (node (lf 1417261) (lf 125353251864666) (lf 140751447851088) (lf 1417261)) (node (lf 7047094345) (lf 8412679166894570913844) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 1144031961553010774) (lf 1859787) (lf 1859787))) (node (node (lf 10268876947) (lf 3391851) (lf 6789194534027151147028) (lf 10268876947)) (node (lf 62125695688721) (lf 1144016570537721914) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178595473) (lf 1117018059967332406) (lf 132505178595473) (lf 132505178595473)) (node (lf 811059) (lf 792714904921833492) (lf 811059) (lf 811059))) (node (node (lf 12684894349) (lf 95666571755566) (lf 7674701306558673305632) (lf 12684894349)) (node (lf 31339772796967) (lf 94563100704812) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900403601495359512) (lf 13825163342) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1153058410315284664) (lf 936838889090973732) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 335897) (lf 3244315) (lf 124807723941956) (lf 335897)) (node (lf 56628540203047) (lf 15436128358) (lf 1153040264211398712) (lf 56628540203047)) (node (lf 13624713411) (lf 963865983809404974) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 9371909873022863589454) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600842271574514024582) (lf 3440975) (lf 7305586271203111387150) (lf 7600842271574514024582)) (node (lf 97318390243469) (lf 1117019160351539302) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 102260621656118) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 1144046255204171888) (lf 7315497005) (lf 7315497005))) (node (node (lf 963857191877664902) (lf 3252619) (lf 6789122477532624715798) (lf 963857191877664902)) (node (lf 1080961229026328720) (lf 125354929586252) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 64327403610133) (lf 125356808634426) (lf 64327403610133) (lf 64327403610133)) (node (lf 1728691) (lf 1022413882503069718) (lf 1728691) (lf 1728691))) (node (node (lf 122606218076311) (lf 12080685108) (lf 7674638258362913259556) (lf 122606218076311)) (node (lf 66524279136281) (lf 126455380754476) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825607806998102042) (lf 125358687682646) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020088513050675347516) (lf 936839988602601510) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 286739) (lf 17249067257) (lf 140752723509296) (lf 286739)) (node (lf 158331889188880) (lf 117653515976709) (lf 7231952430489609371686) (lf 158331889188880)) (node (lf 94905178124558541550665770) (lf 9371909854331165917228) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2105567) (lf 139653412798566) (lf 2105567) (lf 2105567))) (node (node (lf 1138699) (lf 3359023) (lf 140752723837016) (lf 1138699)) (node (lf 7046766629) (lf 139646433067015) (lf 1153035866567475262) (lf 7046766629)) (node (lf 1630279) (lf 837768491838160948) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 136347495645268) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14027071633) (lf 3342681) (lf 1153018271159943182) (lf 14027071633)) (node (lf 25841409253391) (lf 95668115505198) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 126450682921014) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 1022425976460066828) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563942553) (lf 3506559) (lf 999881587628425238) (lf 14563942553)) (node (lf 29140480991253) (lf 117658348109910) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748167) (lf 963872580610719802) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 124804905369626) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597587) (lf 3227913) (lf 1022424880169648188) (lf 1597587)) (node (lf 11476983971) (lf 102263641817146) (lf 828759095439196208) (lf 11476983971)) (node (lf 68723570860077) (lf 837765193303277614) (lf 68723570860077) (lf 68723570860077)) (node (lf 17248755873) (lf 1117010363385823308) (lf 17248755873) (lf 17248755873))) (node (node (lf 1155085) (lf 3309881) (lf 7674566187574735667212) (lf 1155085)) (node (lf 3959808043) (lf 136347495596039) (lf 8191291226307494019142) (lf 3959808043)) (node (lf 8486466154191170060422) (lf 98961684267060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 1026938369496268886) (lf 811051) (lf 811051))) (node (node (lf 12013723795) (lf 3506533) (lf 1153040261392826382) (lf 12013723795)) (node (lf 105015105904783) (lf 10603937846) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523155985) (lf 1026938369496236086) (lf 44535523155985) (lf 44535523155985)) (node (lf 1085498367919390896) (lf 1022424877082640398) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805797013) (lf 126454441500774) (lf 1153011675298037792) (lf 10805797013)) (node (lf 101716973625493) (lf 1117019162029260902) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 13825065036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 1022439171941974048) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1171591) (lf 3227925) (lf 140754334220348) (lf 1171591)) (node (lf 99517413531813) (lf 688135) (lf 1153035865627951152) (lf 99517413531813)) (node (lf 140200551866527) (lf 139649654702126) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280644) (lf 139646433460300) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 87420906365067) (lf 3293509) (lf 1153024868095590412) (lf 87420906365067)) (node (lf 24741897609229) (lf 136348368306266) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270279) (lf 8855464075059188760628) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 1144040757645852762) (lf 1663147) (lf 1663147))) (node (node (lf 1237015) (lf 3285391) (lf 7674674278363839266836) (lf 1237015)) (node (lf 11216124826914795094032) (lf 14362591318) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1728595) (lf 126452159529014) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 1022420479438716948) (lf 2056437) (lf 2056437))) (node (node (lf 1548437) (lf 11678048302) (lf 8191246169420499304480) (lf 1548437)) (node (lf 31339772698647) (lf 1080958476085542956) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384921) (lf 136353267253326) (lf 14564384921) (lf 14564384921)) (node (lf 1153058410180837560) (lf 140748495020068) (lf 1153058410180837560) (lf 1153058410180837560)))) (node (node (node (lf 1106053) (lf 3244321) (lf 1022435875957178438) (lf 1106053)) (node (lf 88859811120685952419553286) (lf 16107233392) (lf 7674701321951836094524) (lf 88859811120685952419553286)) (node (lf 14161633475) (lf 1080959575597465646) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 113258019897422) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473615) (lf 3244369) (lf 1153006176531857422) (lf 3288473615)) (node (lf 130304007577741) (lf 131950321827952) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124497688531386380) (lf 622646) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 15234719848) (lf 1957999) (lf 1957999))) (node (node (lf 2214797335) (lf 3449251) (lf 1153012774138593302) (lf 2214797335)) (node (lf 3691421747) (lf 113260301549646) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486509076) (lf 12483264570) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121131109) (lf 1022431474689376278) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014031999119) (lf 1026919680013271092) (lf 1153022670682914852) (lf 105014031999119)) (node (lf 11511308765289616048152) (lf 139649520484396) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364451407) (lf 14362312790) (lf 69825364451407) (lf 69825364451407)) (node (lf 69826438225983) (lf 124805710676006) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 1138821) (lf 3162371) (lf 882806688678707256) (lf 1138821)) (node (lf 10805829777) (lf 125353251864630) (lf 7231979452087373643814) (lf 10805829777)) (node (lf 94905178124557991190806554) (lf 98967723868206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14967054497) (lf 16644014200) (lf 14967054497) (lf 14967054497))) (node (node (lf 1812062219) (lf 3260721) (lf 17181925480) (lf 1812062219)) (node (lf 11342766245) (lf 1026933973798649934) (lf 140750239891518) (lf 11342766245)) (node (lf 98531217785703672605851654) (lf 9371783757939645825076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751456828358694338600) (lf 1080989262411497556) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1543675923) (lf 3473755) (lf 7305793436785970806798) (lf 1543675923)) (node (lf 91277957943850287122169894) (lf 1080959578684653614) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967695) (lf 113255335444534) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 124803965845516) (lf 16040714415) (lf 16040714415))) (node (node (lf 50031738707979) (lf 95668115922990) (lf 1153009475872096282) (lf 50031738707979)) (node (lf 33538661720085) (lf 117658348388438) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 8855401027962940342330) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 828750299010629664) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 172037) (lf 3178765) (lf 936852083230507068) (lf 172037)) (node (lf 29140078338083) (lf 102263642095674) (lf 7305757426680649449520) (lf 29140078338083)) (node (lf 12685107381) (lf 8855274920576303972398) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 8322236492) (lf 827491) (lf 827491))) (node (node (lf 81000834017446539126980612) (lf 3473723) (lf 1153011673955860492) (lf 81000834017446539126980612)) (node (lf 11611234467) (lf 1026938371845161046) (lf 1153040265150922822) (lf 11611234467)) (node (lf 4899528773) (lf 927840484922605620) (lf 4899528773) (lf 4899528773)) (node (lf 1941731) (lf 1144031961552732246) (lf 1941731) (lf 1941731))) (node (node (lf 7748434236364146507923) (lf 3457383) (lf 5903633724897170210836) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 139648580960310) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12396576851988690042896) (lf 117656066375734) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 974965) (lf 1022435872199081998) (lf 974965) (lf 974965))) (node (node (lf 10403094669) (lf 10604306556) (lf 7674638256163890004000) (lf 10403094669)) (node (lf 134702322458773) (lf 136350046060664) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 15301640268) (lf 48934106603545) (lf 48934106603545)) (node (lf 113643491687329514818043960) (lf 1022408385884373028) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 139271) (lf 3162391) (lf 972881979761164350) (lf 139271)) (node (lf 8412490009117514285188) (lf 737285) (lf 7010609525898806263864) (lf 8412490009117514285188)) (node (lf 139650796044446) (lf 927837186387722286) (lf 139650796044446) (lf 139650796044446)) (node (lf 1099008066820260036) (lf 1080977167783460942) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 96217938911371) (lf 3227975) (lf 1153030365653811212) (lf 96217938911371)) (node (lf 33538124849165) (lf 1035953267547095140) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 9150620987438333214772) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 9150621013826612281444) (lf 8389533805) (lf 8389533805))) (node (node (lf 10256777044238889312262) (lf 3457393) (lf 7010609506107596963860) (lf 10256777044238889312262)) (node (lf 132503030849709) (lf 16107421808) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586627) (lf 1144046255204073526) (lf 6107586627) (lf 6107586627)) (node (lf 2056439) (lf 1022431474555158548) (lf 2056439) (lf 2056439))) (node (node (lf 88521357615247) (lf 95666572050478) (lf 1153040262600785952) (lf 88521357615247)) (node (lf 93696104730989123407855654) (lf 837764094328520748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909905995) (lf 737364) (lf 52232909905995) (lf 52232909905995)) (node (lf 1007707) (lf 1022418281623388198) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646727) (lf 3195173) (lf 140754334302278) (lf 1646727)) (node (lf 783718705347707014) (lf 1015813) (lf 1153029269363392572) (lf 783718705347707014)) (node (lf 55531042021443) (lf 1035923580129165358) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108012517094375590) (lf 1035941172315209806) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5435957261) (lf 3375445) (lf 8191075022739054264334) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 1144050653250650119) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523139599) (lf 737334) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584210991) (lf 1022401787203895308) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410069) (lf 3375485) (lf 7674674279463350894614) (lf 3825410069)) (node (lf 3691405331) (lf 1035941174596911182) (lf 3691405331) (lf 3691405331)) (node (lf 65427317923927) (lf 963872580610654266) (lf 65427317923927) (lf 65427317923927)) (node (lf 8389566549) (lf 1022405086678351898) (lf 8389566549) (lf 8389566549))) (node (node (lf 7010483411371519295630) (lf 1116991671687872519) (lf 7674701308757696561188) (lf 7010483411371519295630)) (node (lf 136351858458792) (lf 1080958476085723180) (lf 136351858458792) (lf 136351858458792)) (node (lf 17114587351) (lf 16107044954) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544365527102) (lf 846773493613166640) (lf 14093884496544365527102) (lf 14093884496544365527102)))))))
set_option maxRecDepth 524288 in
private def p37972 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f945468a2f14ca29cc38087990daa0d7c9f589c3088e0acc21b8a0d06f64d8445f88bd118225844bb88c912a6259c4cc86bb0ea6177c40046d58fc62a343f28a2f13ae113422e8a0d04de3fa2351d3ef0ece1d7c36487e50eae1a8c56886d50e6a1ccc32f87cf0cc20aa408c804b012a4cc402e867b150a28bc5398fe5086e10d44e1825b13e53f968278fe50cda40f236ad3ef0d924fa436a82a90e694fbe3af86c90eae1ccc26e87cc8dab2b4435186d51c1a1f9482b93ef06ce4fc236acad10d461b5436487e50e72383482b93ef02260c0c9f8cd6f086e2fb29f7ca6714d602529f6c11701294fa63af87570f9d2b463af87570f9a06643e746a38eae1d7c35187ce959f2b4456780949ccf17d42fb8e66a7c34c5441a44958096125241cc8390292255c42c534d8ba23c8e03a934d122921fe41b896f11ed1a8e9f0875f0d921d5c39087b10e6a1ccc3e682a9023213740cc909f27d20b3c17982ed1e463f6c01e829727da1a8c4a1897d10fe09341128ffb14ce4cc29f6c4c5099641fc839805d009602529f4c2a90fca11141b4838f07623f6c14b93e914ce4fae36a86c92662025402b8346a7d30c24199832f1e8e3fec11293e903b23c8a9f4c04f007a026407980cf049e2134440c96f11014f863b386c90fca1d5c9f087350cc20bb422253e7821a02529f2c199012939b62fb8e6ca7c71bb45f653e18ece1d7c3c587cf076219829efc35f0e260d0a9eed2dd0efe1aa43f353db835a4b9622092e4a72b1f8c38e9394a7b323044648922a7af1f8c3d5871510194f563f0844b0ec54ee69dc880c921b25dc48653d383320aa49e8c11901294f3e46488c0a79b22bc9e5c961127d4d863f0844b26c1263625886788ff7263445c87dd0ff61d2c20b53c9a60225fa9b2c64126c94f1e3cc87010ff14f1608580e8a787126c33752d7a5ae253e1548406929b246c4a7894ca783083c0d0887310d725ec43553bf90f24ef69a68074916725bc45948b7925222da2c8c55d0b214eee3f2845510214ee63b28426a76f1bec3fc53b592a61aea9d9c70f10154ec63d6880a9997126c96149818efe332a415c82b13014ebe29a872aa6e71f7c27186eb26e54eb616286d8a7571f9416284550e3a204c3b2842ea753039429653a78fca0b1422a871d084e1d944094919931e24623ffc7dd0ffd4e9638387fea7471c3c40847638f3a1ff20b8c13502e116d637d879d0ff10dbe3f2845710250dae1b7808b06d516be2da87630b5d4e8638487dd0f3a113c3fd539f89d2139c01d539d8fba1f9c416939b8fba1e6438087faa733190433953978c921c5c25887af0d011fc6375877f0fe14e5622a880ca7270a7c33053918c921934140494d8bce1d3435d48319062253435d538f8c0218ea44cc6bb063e253c4c1889892431aec4bf898f129920be4178920a71b1bac9c5c5f70fba1d0c3f3897f106224644c692f48e8717dc27287070fba1cfc3a187f925fa179a9c4c98312354e1e3fc92fda5fa246a9c2c6830ce14e0e49e8992a703192c326803aa6ff1e6c2fc87f8a6fb261c475c96111d54dee39493799302260c4ad53778dc64d9c3948897131e25629bac4e30fba4dce4c8882b12362634418897f0fce1d0c2f353718df64dbe3ee87faa6db0394162845306854dae1628342a6d3191c37a9336905b4d4c4c645098c8222ec45f882b105a226449d8953064e19cc28486ba927b25dc49e5367855e0d2c18f440188021aea9b2c49b0ce54d8e35d891f12c2254a9b0c37b082d4d7e15b837b083d4d762ac858e8ff31f743fc535b8a661c9a9acc5e709ee24644c788e6a6af06b4217535592324d4e4c7897e9137258444d535184fe1c64141534f825a05529a6c95710710f2e024829f046209821e0c3c10eba0f2a9a5c05b05420cbc13f534982fa04840a38211268f21540d3c97d10e906960d3801103494d1607d820ca68704cc0988770a683002400581a0a67f0e14213459b8eca1dbc2d645958b2a166c3b8533d808e064404a533b8c9219d436c53398462097a99bc7e505821b6299ac04505f60322999c32f08b54cc602d82a301294cbe22d871d08bd4cb614c83f2a62f4c5c1a9532b811a022c03c8283007212da994d1e30e4a4772993c2f306e54c9632487e30f561dc2991c3b907fe1e241305321880a0ff43c583c8a63f06dc0dd83c8a63b0ec41fe531b8392073c1e45319930624ea98bc89d262b25f443f531180b64c42989c29f26250006009800104961ba4127531380b608c4141530f865e4c3a988c28300460252987c05b05420a1246dc97b11b54c36418930b92fe1fba984d3090fde25fc41888b912c6105c35b8752a6131a9c35593078ea6105c982c96712ee22f24aac8ed0d7620bc4aa53038e3e14c2980c98f11714bfe3ee837b0f3a107c97787faa5fb20ac4c85277895600ea869d27521a613c493b52e98c7e1e1437492e8a5f70e141e452f98c8e197a97bc23d06920b8297ac7dd0e0e13943fc87490bcd4bce26d87cca5e31e0437684390fd14bbe4c892ed930622ea975c379082d4ba6124865aa5cf1f7448c891b106220ac4bf89910fce1a943fc52e5858210aa971c7dd0e120abc3fd92e18d762644200c983129d0ffe200808f07fd4b7e3ba86eb0fd14b763ef855b0bcd4b6e23684d30f12124296cc98f13194b5e044808f06e5) (ReplayFast.packedGroup 6 0x3a2064c04501910556023815482d301640b446618c8e1982332c6470cc919fe324867e8cfb192433e467b8c9219ea33cc6490cf10976024825c84cb0124132426180920982131c04904c5123e025848e8927012c249449180961242213c7e5084d10a63f2842888571f94215442d8fca10b2978c7db25e1198e32386628ccf191c333543180ae50c2a16c7db2859509e3ed9426a633012498c544b8de25002a0cc6f328314e4602d9390a5b7012c96d544985ba0b6485f481f903e0072a23c0e7015e02c436c544580ea051c42a8834a887386c62a834b17e9510625b864b08ea1dc2a1fc771027e50e2a1ec6d105960b243b8943b8ac2158c01d54398da250e29f5c18100864faaa1cc6cf016a4e02a1bd20f246a0f5c8bd447788ee13ac0178564a86b1c043385431821a145ca1854338eb21d843e65431816203a2a17c05700b60d02a16c7df0fc236b2a15c7890c8e19843e782a726ad50a63c487cca84f1f7c3ee8edca83b1ea4388898d8c9226323ebc7d725e701742d74ec78f321e6c763465f8f124bcc32f47d78f5216bc2d8847509691f563ea87550fad506e27480e101694fc62ec93f0a6af1f343e7819907f94c6603e802b04c122e63ed88b8a61b190438287a104de19c23fdc7db0ff54c2e3be86e50fb64c2a8f3c77d0dca1fa63ed87e8927f1924a1347ef85820c0203bca810fb6012ca0085df00ee50643f78a6713de2704372877d1412485451682b3086e24fc8a68a8911724d828a6c7a5242d24fe1bd9419138210dc159804b2802299c3be86e50fb6111c98647ef80ee5064540804b280201241c78a67138210e412487ef283522563d293948fdf01dc16285df0fde22543b29357134d22563f78083071e02142ef807707fa0b144d393570eba1f3a3f7c07708a6269a339c961112910868fe9161073a498203bca810fb6012ca008047009210843ac86490eda01dc3398a6713a628b453789ef0dca1df41e483c7141210c41f3844906f609bc3d087ef07be22b44c248bb89ca4b7203bc077010a10849c886490102011402489d314de19cc4f7894d087a28241b489c104de3f7478282db1f7d19ce210864914de274c03b80852722020c0238049071e28241fe826f1fbe3d341ce8fbe88432a040259401008e01dc0118049010a177c21086730fe6453453389d3145a27bc31f8709056e113413f8a0908ba509c3ce837b14de09bc90f91e70ca619c449d893f1306258445d88af26c20f7c21883e70781485621f894d808e01243c592fa8ce71f6c025940100ee008c042827f284e453453389d3151228b45048a6f0c7e1b943d293b3242e0adc38287a104de17c422d94050c1e296c5278a61093613944a693190ce54536023804913de1e2ca0e44218096500403b8023010a09fca138421242a45329ffc7110a9614ba8a6c7f301060e3c04283fd00ee008c13f8047009211744e98a2d141229bc226826f229948569ff8a66a29b48548a6839d23cd4ffe50489d314de09bc03b8085004609fc02493ff138209248f5450990d60682210c5df08422a243d286192765108603b8085004609fca138a81009650042ef842115121f6c3d293b3242e111c22d860f14ce274c5168a0914de293c3728435056e4bac38287a104de14223f5c7db0fd54bae15b92ea8843021404085df27fe0da454487a527661c3c90b8739003e0094a158421285150ae0238045003e00940ed842528531b6428a84eaa84f1e9ca0342e785ce1b62a12c7110a961ce29a9c70d0e6949e62ae85f50bd11fee3f493530ff549d693a927891e3258447852758ca649d2a11c5f50ff14c3620b88b9a61a22e29f5c56d27d5165e2cb8770a8431f8415b8449082d4ffe022804927fd507e0238049283b0e1421f83c8a83711148fe5419808a01241af82bd0601505e45283a2a82b1b3439c5413913622fa982d3050ea5504624d92a2912f263c44b540f85163fda9f4d3e900e950361968333085d502e03a93e901815026388854b0e654ffe16093fea42f1c3c40651e58092012c8f292190ca6485aa03c70d0cf5501630693b2a8071ea42ea87cca803191c3c4865ea7ff1104182493592c224d29fec6050c754fee380866e906f25bc41b807490f723f410788c710f521fe2a1887f00e94f8603a93e104954fe649989771309212604c804f01a221244bd887326894fde0c68094a7eb0cbc1404e6d842a39b42e753f3921e217e4bd885ea7e3176c04a53efa796247a4b2c98312ca1d4a5e3d3ef17b610d45e353ef886e10e464a4839907201d2619c20f1866218a9f5d3eb0292244442ac97d10a94fae26485d0a7d31f6441a509f90ee085a83fc11f02b521060c78168834f069c42050739772126c5c2504f8aa60252351c6a31c4540f63ab8e22915b25dc4564ffb8f0a259e4bb89670ea5244e4b789129fd321cc7f2c97b10913f6e1078e6d922630ce4b7887695a32b447368ebc95a317d42fc8e768eaf1d5c6bb4953a79622fa460c8f50fb325f4420475f832e045404a475788963422351c44b089a30ca2efc6a327de1d9c3af86c90eae1cd439987cf15a20aa408c85df0fb20254998805d0cf61b5457945df8bbe1f66024804b213e3f6c32990728bbf1df437281190eae1d7c3e78ad10c7e177a36ad09f1ff619b483f45df8d921d9c3af93310cf60aa404a87e30fb2)) (q (ReplayFast.packedGroup 6 0x54064c487eaa9ff1b5c18154fd8aba156c74654fb831e05baa7cc2a3050941fe38e82c520fd53de9aa85eaa9eb065420254f3905e2624a2f54f1870a0f12a48c441292153be0a081daa9db062c0b454eb84b653a637a8666a9cf1dfca2f9355264d539635487e6a9c715642b854e18582109aa6fc3850ee1537621694db858a118aa6cc82f132e1ff2a6bc7910eea4b9aa6ac99129a720ac3f354d18dca1df43f354cf85824cfaa66c55b296552f63d394bca99712c4293447188e2123aa64c7ab0e2a202a973d2e70bce1aa435887e7105a1fe2a63c78712cd52ce3bf92f525ce179c4c894b2a98b4b642f394b38d621fe2484c4850f0615642b888ff121252cc2c754bd8cf219fc35e8719272652f413f54c3905a1fa2a60c23504b952fe4828988a97b08c433054bb88da12caa5cc4850ae213d4a5bc8eb120552d63ca94892967125c33c54b18eee15742de94a0a95f15b48b554ada712179aa55c77f28bd52a624388d900e949e693c87b9294f24e44b854a5858a0d1aa51c3e707855286242940aa93f02b4073549d825a05a2a4dc82b12e5526609a9497831a05a2a4ac54d0c75524e3bb86850f755246160842ca91f10fc216548d85520ff2a45c835112209c2a44c55d0b7a4b74a43c58f121a2472a42c291106d520e1628426a90351dc2f5547f815a03ba8efd1e323be1edc8e5547d906a22841ab547b8d0a4f7637393dca817502c993547993224e249935477a6aa1fa2a3ac6ed0fd151ce14e828f12ed4bd69c4882b25e951c6410884aa8df02b4074546d8e3a51ae3d2880aa8d31c749d854678e3a2042a32c65728c715c4a30c905126d517e37587e6a8bb1dd4a2dc6eb28a651669aa87e6a8af0434076451189ca144496e54558e364ec2a29c55d28a3138c2f3544f892e19baa23c71b0c06202a288c91f11e21442a1ac2a504c9503627285e6a81715c4480891ca80b00dc0b453fb826a05a21acc83511420d629fac5af0b5a158c0b453dd890a195a9e1c7a527731c6c40548ef91de24342c753b5821603b29bbc2af129514a63658528a6eb48bc33692bea6cf11b425b535f903e20a29acc5bd0f714c9e27192dca64700f4a05531d8fbe4d62984c7db26114bfe02b9446a5eb1f6c9ee52eb86964dda32fc6470cbd49e63cf93c2a0ff1f8c9dc498f8dbe4dd24c1c2a7264525f62fb92f492f7112c97f49778c8250d24bac7e5281925be3f092ea92db014483f496b8c824fea4b4c7e32809258e02d93f492c31f7493c495f831a0ff24abc6ff26cd2546224935e8ec71f743b14947854e4c724a2c111264d106e3f0841a8caf18fc32b4147807e051a337c6410cdd09460208250849b0104126424f8082093a125c041049512260218488890f010c243448b8086122a05fc03d017d02ee01e80ba817b00f405e40c1807a03020aec05102b9056e028815a82bf01440af415980a205620a5c03f0295033e02780ce81a7013c06940d1809e034206ac04f01a909ce029827284eb014c13a427180a609c20a6c03f02991236021848c84ef014c13b4149807e052224fc055093d128602a84a0893b015424e44a380aa128a3fec7dd0ff919c632086709263260c498483d931e20f241dc98f107524e64c789389213263c484482592ae209246ac95711a9223e4ab888e9107255c441484592ae2112496c957128d227e4ab889e909f255c42748f992ae23e2470c95711c1208e4b7882291bf25bc4a248d392de234a446c96f1119218e4b7886290af25bc42b48c992de237a454c8c9115111ae496846a920b24b448248ed925a23b24a5c961276925264b0895e926725dc4ba48a792ee229a480c977120124ae4bb8932918f231c49548d9918e2362494c8c71295245e463891691fb231c47e48e5918e2392492c9291291228649488a0912324a44484885925222121c1c97d070520864be882091a325f446848c392fa230a436c97d10d9207e4bd881e919b25ec492488992f622223a9c96d0ea5232e4b58752914725a43a9483d92c61d4a35dc9510d7511ae466846a9077232c235438391460e0a03ac83d00e920d641d8074906720d403a4829906601d200ec82900392096412801c904f209c00e482390460072410c8210039513624286e70f0613e405b8305047a196a9c2c6f90c824e1248dc9911306246c2f753a58fba4e9220bc7e1082d107e3f0841e88331f8420c441d8fc210723f3c7db0fcd1fb63ed87eca5bf1f6c96f48018fba20022f5c7df0bd517be3ef85ee8bcf1f7c2f345e98fbe17a22f6c7df0bd9196631f86588cb718fc32d484180b221028a6c7e32299485e3f19216a78b015c9e254078c92501a972c7e525c94f6e3f293daa7bf0af49ef53a38fc64e8a9d9c7e327654eee38e93baa7631f8c9d8535180b64d429c9c64727254d3e023934ea6db1c7c9b6417180b205c29bfc70726fd4cfe3f2933ea6730a7c99c533582264cd213fc05b04fd0a0602d82808507016c141428780b60a1a25bc05d096d12ee02e84ba896b017425a44b380ba12ca25cc05d0971203e3f1880e901b1f8c40648118fc62042405c7e31015204e3f18812850b016c142425f8092097a217c7e5085d08ee326823a88f3192c23c40eb80ae03aa077c05701dd1a06324868082d701640b5416d80b205b20b7c05902dd03b602b80ec81cf015c07340e980ae) (q (ReplayFast.packedGroup 6 0x44f4b0687b702da267425480948b4b16942d58770957b44dc029911100aa44b47a38f45157a16942d58771047259f414182a3227a1f3488d8a7b8f6e29eab3ec055225a3d147a385ab0b4a1dc42bc913700a64444005805f00c259dc89e967d0f6e446caff838f075643b4b40c21510ea21540a3567d80be01840328e6c957b44dc029911100aa44b455e86690cee59dc89e8f451e8e5834029911100aa44b402f806100ca018cb3e911b0f6e2adc0b68091031243b410a856d10ee449446f846d0d3e193c248567d831a57fc0b6838902721dc255ed13700a6444402a912d26ce4494b3e9313220e199489e8653155e2af42de8ae6acfb59f4b3fc18d0fa959f60b680350faa59ee1518282acf304b40c4816cacef19dc3e6534f83124d3ab3ac23104b919fe150867eace70f2c33d567187160b2421356258eee589286ad0d523f60b6c922566f8e5e1cb436c566d80b2015c104566b833615742f75631890a58c2a59c55b0bee52cab34c79d26dd586eb0d8970aa2f545ca29473da9861fe239dc73d0d7a1ceab33d3550bd9599638d860f06dd598e3f3949ba9361ee2b30c3770f4620f2b2fc4970a66149a93cc6fd0c821a2493c565d831a05bab2dc93912fd59664c389490e4d595e25887af0b59508e3cd9422acab1bd418154af8d221ee2968d2b1295e4b424ccd3cf13324dbab29d6230cb1594607e835301761f6444e564f8f72529c337564da6de1acc20b564b914e24cc4b383a50ad21ef2b24c7bb2c8f24cc4ae56458f5e19e2b21c70d0e65590638793b0ac7f1edc2b8563d9296228ab1dd57b26dd58e630194c8a92b087ca4a563788e2123c23685acac6b1ea43e65633926a247ab18c65709ea58be4768936ac5b0ddc41e562b905e26243f654a3932a264c49a89330cb21eec11e94a2ac531d941e1561dac3a2652b13c25b0dea0bfa498c93112b55686ad08992ac4b1a4432b5623926225cab10d2d926dd587e1c48151078958764a48728ac374b643fc56198f02585e21a87e8aa2b1bd4a8a56158efe1f9ab09c39d049558460c687c90f8a583e0b6960d827204dc3b8560b893a21464728850ac1300d40f194ecac0f15b408f814a90f7040c43d853eac0b0e2c164842cac07051c1f988b710b558063368272abff06341518402912719b413984a311ca224aafec85f02b157ee01e80ff105157e607d803d00a2047c41c4fdb9fb61722afbc3b702a957d631486270e7157ce3c68666abe3239443455ef8ada11a4243452f82820e742b683c7198914a6294852e91431c544094355906a22841aa55dbabb621f2af6c48726eb236442352d3a6ea4b4aaacc08f2ab157ae0ac801704e157a6af28148a57f0dc415487d4a32b465495f55e78e3a116440851958b164652af2c8d910b9578e1528304ab5b1b7cad655e1898a20daaefc09306e1577636186d705fd52760c4949c82bb060408f858302b9576e4448272ab4b041cad255d982761dc2aebc11f0291575608f95c4aba708d413055d1853e09faae7c147002202eaae6d5bd0495572e2d0816cab93220442180baab8f04840a455c592da570e43095c190aa0522adfc88910f956f6442885aab770f5c1128274ab6b0264ada55b98fb2212aadbc6f50db20bac330556b828e55ac0ad40d38132034aadac0d110961f6405e55b3814a041c07455b18e8e1d3cac2d36f25df4bbc20b5277a87656142d6816724ed56be1528260ab5b4dec3f355ab854e097aad4c4cd020621faad3cbc719662fd42198d76ab4b029406455a388ba039422f55a192661eeaacfc5f529ad56762ae85591d31566e352936eab3320f44b8559786f64c22acac12702b1564e07b80f5237d564604f80d0a1f3040c07c90f891f7249447d558f83220f22ac6d0771fe619b4849558b9eee16048425589831a1012ac3d49b0fd55616a1d85b0ab071e649cd938312d5560609f803aaaff0224202557d856e0c8a9b3c4d326cd55ee4998992aaf30894125557785de097aabacf65073e3f52ab9c33302160da2a6dc42d29b610a2ab8c2c1085555162ac9544aadf062c0b7556d828e55ae42a8860aad31b14216556786ee544283fc45520fd55961629532aac70a5c9de556188aa0b149ca8765085d557e3ba87eaa8eb1dfca3a555d8dce54daaadc84510b15566044837087070e0c419555789c613e2aaac7910ff9554e37587ecaaa31ac496e554f826a05aaa97c2c52a5e520aaa6c2c10882109aaa5c99713121ffc3fe86a50e7e1f9aaa4c6cd085d551e2dc87cc931b1c5c3d7898caa8b0ddc4b355438e962002aa0c43512dd54fe3bf87eaaa7b1e4c4b3553b857a0c0a5ffc6eb17fd306e37286ed183517a62ad85e8aa731c7422a8812aa6f121432d553584b60f22a6ec43f070a5374a985533887e4cfaa98c43f2a1941fe162939520fe1d94a97c1c7085d54b69cf86d8aa571f9c41687fcaa5350f421654cb8e2e532aa93c78d25f154963c494bcaa471ad42f355218f4a203aa8fc0a50075547637687e6aa371c2463e551986ee1e04a8855178dd651da762c7a10f463b12a8ac25b0cc12ffe3768bfeaa271ebc33d53cda79a0f7aa88c6410f42259aa87c1c1085954361c28428a6ef1c2c9bb42cb859610aa713c4e509c6389aa85c857028d54263ba877f1d59541e41e897eaa0b1d344a553bfa77e0832a81c8371099) (ReplayFast.packedGroup 6 0x1e9c2025755851200d4ba9d24705225d46141920eae9f15b4ba6c48f24795d2e01b846702d615e424e574988da5d1e269848eae8b03fc27880bcae87079c0b757418c4a4922b9fc09b01795cf60e691508c131eb430496f4ae3b23dc47a88c90fb25c74ae1c4c1093930ce0bb8c3302b539460ba95c31ca15cee920851b22255ce60e890c2ae6f0a8c1fe55b581e613c428395b4ae6b136c04a5733813203cc0685731867248eab97c6f10e69453640a914cae5b135c259572b90ea085ab94c11f268d5c9e2c5849cae4b04b40fb816aae4718cc9245721ab66114cb59571f8e362042b8ec01501795c6e147828b246a0edc8f655e180aa5782b8cc02100520252b8bc01f004e02521dcc3b907521dc2b8ac4c10a0214fab82c1ef2e09573e3ec95ceae2701449df57118f521e9c25b570f875209821ddc15507560eec3b8454d8a9a4fc2b86c7170cf55c2e02a80432e1312fc9df570782fa571a054c0a901561b62b82c59d2a9d5c0e28380d0aceb0a7cb3a57018a06034241cc03f10715bfe01f8181099a20e2b7ec4690cda127ab7dc1f1293d5be604c84f1017d553e0c7954eadef011408780948a2f145c28fc51f0db15bd638d8812a8ab1824a2a56f38de25022b78c56d10a60522b77c58302b55bb6090839d028d39361478e4cadd7014cb74c835116e0fcab73c177024e30cc0ac4ab7956e0522b72c13510815b8e29284b2adc30a2c112824eadbf0a9c33055d582ea5752b6ec101277d0cb6057832d01d54d1e107934702915b6e269852529755b6602184c927795b5e26c848eadab027c06756d38b063df2b68c0ad27015b3636896cc9f872d945a0844b16593d4e02c8135270206ac0b44f4b9e963f0c80e839f1ea55b3e07a8f3cad9b0c146708302ad971c947d756c99e9206047d94e9d8d123a72b63c4f101fe0302b5fc39b02fe051ab52c1751ca3047c0ac4e4d87a60fca725c6891c0d335e3248cd72d4a12147288cd98d06393266bc6910d0a392c2428ea499ab191c3248cd519b21a2466b56bbad7641bc2639086a81f5afca078fd4ad8b0e7cabc4f61830a05f47b056c38092011418256c181f656be04d80ba99c3191c32695ae99bf338466f4f4bad823d5c1cc8f4aad830e6c1ce8fc6ab1f0ffcac78404ad7f0a5c1488fbead7b010c0208fcaad77133c2659068a7c308949f056b981f6040c78c56a9906e20cc42195cf90aa573a7dbc03f00863d6a7d5c7610ed616b436386cf0a4e3d247d78fab1f665a14b548fb6ad6f0edca8a56b580a6013c79656b3814a03aab23d6470e5159de39296769fbb3f74809828d1fed3f7614d82911fb95ac6432815aad5f04849f556ad8116022420356ab8122024c2034e598bee3962b54c5010afa3962b53cf590ada4162b52c6470c923ab4753cea10d063a9a2e4c15b27e61722b51c6831c2533863418ce0ad431a1466e569f994a32ac2428ca0ad3b03ecb4dc09b0176069e0d3820ead33130441955158c8e1934a8a56978a3612d2b4ac6531f515a4e0bb815aad23191c3248e8b0d0a3a22b47c7610ed6192432585b30b62146425a568da13a425c3db9030ad17036c29656898d7217b2a32c6e7090a5192b43d0710ada425ab42cfa90ada3ecab41c51d2b6559f6323864b092159de1888354ace73f547b2839d2059572e4448828aa2b0a9c130532ba0f242442c18f7a9e8f0d7c39a4f238df61e449b74ae78f1a5452032c05100ca43d255ecf230b9127e641a88b7265919d626184690ada12842e688e1122916ae37a92f88b4f063cae543bf831e168410fc4d70bb9019610f8055225a16ac2d091370b4e0efc8768065224a4b6c2368a7b0f1a27e489e4065877e43b402a912d0b56168489b857900a644442b680650cea193c1e591070ca644f2032c56d0af2002c0308065071e052c55bc85d122e17221dfc5a700aa44b42d585a1226e087c9a783bf07761e2c3c69107223629ec892913d155f1edc3298ae694f711b424845a780aa44b42d585a1226e169c2bc8053222212a426a84d3262644f489291070ca619d42b690ed13ff073431d4675801e018403285c90916235448a45ab843e014c8888055225a44f42d5913713fe024404984d302da449401a812d050643b433a856d156e1edc202911a93ff16ac89b8055225a44f44ff816d03120634876911b0faa1edc55b856d224a11b424749ff843e01548968037025a12dc876867513f21e3424891250ada2adc55787b70ca6446c1dc910693f3087c02991112bfe446c3db8ab713fe15b41ce9125220e1974248467580aa44b402991110cea1d543c592db0f1259cc89291070ada194c55745ab80aa44b40299111227a087c0c784d702da1774096878b25b61f243c490ed224a446c1e59107073a194c4fc421f80a6444402a912d1e8e3d1410f818f0b42135c0b680372c1a19dc25b421f80a6444410f82a30faa446c53d9136843f3d147a38055225a014c8888abd2206062c10f911b0b5605b401a960d133b19dc14145ab80a644440c58055225a3d1c7a285a504720a0cb3b8404843f2af4881818b00a6444402a912d1e8e3d144ce932b0b56583410f8168a65705b499586772c19267655e91030316267253dca7b22792676029911100aa44b47a38f45133a0a0c01a82390b4a05b24ced13700a6444402a912d00b23d1c7a286772cee)))) (q (q (ReplayFast.packedGroup 6 0x430c2be92452b8e444c07a86232379571e0fc9682ab8b03c407d80f32b8e46f4889885303c603a446d84fd0a3a12742be9244933b490408180ff2e7246f24c1c0f106720cec9219151005e57144ce816302ce5c6426a84a7248203a44c155c58ada5d2491e499daea6454408e814901e20ce4923833b24861344ba980290042217448b899d247a134c04a818d246a1edc2e8499d8676490c8a88037133a46f4a5e80f52482444c26a851b0965267619c80f103165c6426a97308673491c19d924309a25d4c8a88215023a00dc8bd8051067248f42b688392b8a15e42c08583248a48fc0f4c99d09aa490408180ff01f246f486191130a4a07a4ad94339a2f6491c19d924309a25d4c8a8811d2e460ce48de95c509a25d44028803f042a1364920976982064efaba8c0372e9d5c8e0288215023a00dc2bc85810b06491491f84d3133a5d4219cc339247e134c8bd8051248e0cec92184d12ea6454410a811d006e5c8c91a81952e3203c4ba8d74f10715c8e91f84d309a2047401b87b72e9e09a219cd17b00a2491c19d924309a25d4c8a88215023a00dc19c815d10c2217c42a814903a2430cafd971ba4821364ba7433986725ce2a22c8e500e90ce601a924722f60cec921975322a2511413f971b01fe03cc92091132eb60ce40ca923b07aa48d2b8dc05109a200fc10a882910be25b2a22d17b00a2491c19d924309a25d4c8a8803f042a0474a1b97692eb60ff4920838f01fe5112b7bc6690cda5d424cec4b30a325b8c920898381f2444a19dd2472e464904267899d237a040c19d923f09ae5d4c8a8803f042a00dcb7b84b309fa5c6c8bd8135031e4684b8c89832226013ca819590ae3700fc10a81032e255bde08185a12e2645ea4c1c107237a040c8a8803f042a5c4c8bd813503b5219e43c820e86775d4c9239151007e0854bbb924109ba0cec8bd818f2e3203c4af088772ded0cee0179151133a46f4bbb924109ba5d4c9238215023a00a4010803520024014b8d80f101f6260c07a809521860564889819910ce218491a889110aa051c1c7839d23da4cd412e82eb0a2e5acc184977906765dcabbcc4dd0aaa18cc39a451fab6650c428f5777933a46f4081971aaee7483c3368276aedf49243e387c32c195c6e02a8215248e1314ba99151007e26749df91bcadef26748de9753042d2676ba9924722a208540148021032e267492084cf2ede45ec0289773247e5c6cb7b8095218603c408495fb22263f94281809901a15c6e26d923d2e3600fc10a95e1108607440de90c323425dd604d9744aee75dbc8bd8051248e267492084cf032e5d4c10a80290042135cb7b8095218603c408495fb22263f9404c861f2e064912bb7c19700520084bb7923f09ae088c04a576fa48e2674920975322a200dcbb7923d2ee3136c247576f80aa04d48d084cf007e08540e890c3013603fc9f49744aea745440be81812ea646f24cec4dd13395d5e800900509ae1684bb697570bb95db63e285a30bb95dae27e85010a06491488981f901d15da60c58195286d5d9e0e891bcaecb16042c192452db648fabb1c49124795d660a3975590b622dc1fb43078f620ffa17ec2fd0d8a0c1aba9c62b24855cc6920971b81fe5ce2ae0c055107152f6081817d023a15b49a3499d832e045cb8c498382ae00a4010803501e202540cc8197246a50dc8de83d504fe03d4b984675abe2128210ac2152eb248d2134c5cd2b82244210ac215247e260c1c7803504d2491c14b91ed05120a4490783b722a20a0c3d386752ec6490cbaa917b00de047401b96ef10c22154b038493247919d601a821504d20a249238291241e0a0c3d787a70cd2260cbaa829723da0edc8a88755247e45ec4ce923d25f21bc433a9761248519d603785830cea15b434d8e8c933b491c01a821504d20a24148920f05061e9c20280371339260e10a8289006a00dc4c19247052e0a448f6920f04c25d7c14194bd08062676048848e9307085401a875504d30a249238291241e0a0c9a88678842b0a2401a8215248e0a5c8f682690f121e2c1304269842a0a2401a92470522483c14187a7052e47b48009005268609a48a88215051200d49238291241e0a0c3d3827f052e47b44c187b1200240141c783b90ac604f48d0899d2eba490a4ced75522f601cc037899d09a648f42b696072a17217448b85d0933b01bc0358289023a00dcb8c84b309fa0374889950b2b21260e10a83fb0512008401a9247052e47b44c18269ae925d7a10ac28904d226748a894f5042a46f24cec289006a400480281912686100cb8d899d241d0856134976324860a240178029004200d401b9001200a0854a1d97532eca483c14187af248e1dc414b838923da123cbaf57658522491aba9c28909525d4a10ad75522f601bc0358289042e21cc43a885f10aa085404884d3080648f41c7960684d35d941ff4215aeaa45ec08e8215248a1604b494215806e12cc27e975522f601bc0358289023a00d4b71911302b208544398fe501aa0c24134827f241d5d963ad8755200240141dc91ed052e491abb1c2892ec30664202575f84ba16ac130575d8f964922baac2892eb248d40c6975507f95d6e014802109b24fb2bacc29d248d5d5e3e4960caeab5d549235731ae62444aa85d50b10995d56baa8139051240048028297053a47b491a818d0772) (q (ReplayFast.packedGroup 6 0x454401f8215023a148c00d849d11ba236c42a882901ea03e48de924102925bdc31a92428a47148c251866d248d187619d813b22f604b48a880070116085408e802f01e6430c0648147059e5732291c13b22f604d48d0809f00aa04b48a8803f000e024c08e803711ba2084234974c867704ec8bd812d22a204d48d08007011e022c0498215005e4004802807100d206040bf9243246a0a8cbab976d054e483c91f960d23da491c33682250f9217742bc81670b3a49141349113013e142c0688851094509a607480e709fa0c24449413b800e023c0499001200a09a42bc813b02ea05e40bd9151246a490c19c85dc827709a400380930af2023c09d92430bba0cec3e19248867709a42bc8007012600dc923852303d20a7c8f6861d04d215e409d92430676491c2918007006e024c0f4829f0cee01b43e391a123da12dc3349235011e17743d882152002401434f894310aa50dc9a196ed22a150de46f887702ae1d6c3ae813f039a08448de47c7800e024c04785dd2002401409e87c7249119de01b80070126491c33b923b89965d3233bc007006e024c13485790a4607a414f91ed008212dc3349247011e04ec92185dd0f62014410a8835124a1a7c30ec64f0ca65d8a291c33b04d215e40038093011e04ec92185dd247e162c922852304d2162c9228579000e024c047813b2486177410a80370f12124430f861b247a46f492081032e15148e30e87ce867709a42bc80070126023c09d92432eba17720f4c4b32e1a12da09ec13d2bb104ee1348579000e024c01b85830b0248fc92284b30a4612dc19d91a1027604bc0f482a3054e19ec1eac7552e220f241ff41f5813252f20f4d23504d216049228583247e00dc00380930af212cc28c9241099a085402881e9067646840979151007e4ef44328859027604f425b8157023a40048028159286e0f5414f8677247647b41e092470ee207d41ce87b71656581c96d923c867709a42c092450b0648fc01b8007012615e4259851924821334b71911309fa07a40288157042a0474ac8884d10c620dc0ac804123da0a9c14f943684d309a48de973d0676490c0bd811d2dee0524429885f2de15bde00380932ea15bc619d924302f604740ad54bd81e602f219dc269237a18d4920833b02ea52f219dc33b297b454413481cd2379427e17586d88f8b11a4ae1454d8a02570a19dc03f00a2085419d854d297a4ef22a6c0ff218609a4bb3433b90ca25b2134c11d2d26217c4398177042105861128270829f010c26393bc800f085408e803702c204b48bd805104d246f40bb800724821f1488980f5029e490c84f8113218600f419d923f0a9a5a4c43293bd097e5b5c91e454d8b16186c922433b84d246f40b080072482053c92181932de21f14889812d22f604740148021006e0cec2bc85dd0a9a12ca19dc0f51865053eb788269237a1f1488980f5000e49040b0812d22f605dc09791a100a2085408e8037029e48fcb6b923d00861324b6c882910ca3f9419d414f84d246f43e2911301ea001c9208161025a45ec0bb8051042a0474b7784c310ca4ef4b6c803d247a430c089814eade309a48de87c5222603d4003924102c204b48bd817700a2085408e84d509ba136491f9243247a5bbcb6c88648f8b001c9208161021a1f140ea90c28f8b0584096917b04d246f40bb80fb0f8a083a84fc0290042064c26e80948f8b053c91e804302c204b48bd8269237a05dc028821510ee21e441b96d9097a490c0c99718829f001c920816109b2053cb8c400784d246f40b0812d22f6085408e8103297a427c86187c5008648f400381072de2490c61985792ec95bc6014802103265cd2003c7c5000e491c0b094bd04d246f4081812f234200d488996f1247e5704281884d11925bdc24f56f18f8a010c91e80372e8d5a0e26b80948f8b08540b0812d22f609a48de94bd0f89570604f9700a97b133c923509f807a1f1608181772e250ceeac8815b09fa15e425943398f8a1f249a14269839a058610a811d005200848a892472ea60cec92184d1067209a40b0818b213e490408b975b012a48f426a856d2b8248fa84fc33902c2062c19d924322a2427c2b6923d297a0154027923f2226134c0849718a97b454408e8339026a46840b0833b24865d4c92384d1042a09a401f93bd10b2051c1c788330fb200d40e890c3013602ec167825d23da0e744af9234a13f0ce40b0818b04d2491c19d924309a25d4c8a88215023a00a4010883902920154027800910b248fc889884502120254269923d2e8a5ce20b0c269248e0cec921975322a246f40b09241213e52f491e509f823a4d1c01f82152ea2134c91f95e1213d57160d380bc82c30ce409a81db22a20ce413492470676490c2689753042a047401780290042044c4ce923d0ada20e402a804f247e444c26a851b012a0584074499d806e5b5a134c3390676490c8a8803704d215b491e899d237a040cb8d499d83165d6cb984983820603d407d92412226571c8614269930648fc0788339248e0cec92184d12ea6454408e80290042267404a818d031648d48de87b7020603d407d82692482444c861857d2b8e49124cec99d130648fc923833b24861344ba99151023a00d426c923d08d25bc446d95c52dee1282ae2c02f22a25d4c19d9243248e134419c81352342260c91f84692b8a) (ReplayFast.packedGroup 6 0x49daa94c7e52a51515e3ee9456a0071b7c80156f782ee5ca20f4c0ff03d10eee0c883baa68f05f49a3560382fe580ab08c6492c2156de32395b6ab530614ad454898f2a5222a1ec7e52879510602e9440a63b138c98e49998f3a2662060c4c70181121e2618486a9c71dfca714c33824e30cab78c177041d57e60bb95f8ab631ab4ad8540b8ab6502aa50c78329414bae37f92eaa69300fc9a4549f86f6527ab34c6fb2cd149162619244a2a305fc8a84bad80b22eb2b76c17f2dd9570607c95c0addf03e4b8056e381f25c0ab6bc4cb2df95b360bd96eead8b03e4b7c56b385165b12b12c1772d39584e0be8148abdf130caf7560782f6581ab00c2912c0157de14a9612a92b1814a4a54938f26524a41dc643107511ae321846aa60f1eac98352bd831e4af2921c51d248557660839720abaf0a9cb8755d183125c92abcc28b2af1573636e9624ab271afcb665585832257daabbc6f12c85034e07980d2aa770a94abb552781f2564a87cc10521f151ce3cc947297ff1b7c5ff4c1b8dbe306a4bbc79912ed25b60ba896c92d71e644b549698f5a25a24b1c2a112c525463f08950928b0aa44a25247820e491a196c10b06590196027806494f7134c53d54eb820e5acaa6fc4db2cf922863d588a0a9771e34a7546c189a652ea2efc6c10bbd4ce60249338a97b1c7c07283469333112c4cc9360a93f0acc2258416a8af1904970939aa0075354b3443898712400a55bc181156d50de1af953aa7db4f3c4c587ea970f1e945c353e5ae9219e29ecc5f70bd510769ec841ca6f34bf440053758d4a1aacac253078c1a228296dc2a927c94b1e152825ca57b168c0b645cb92ca22ac1ef45c78b8e01c42e55279899a0414414448d89ba1772060c0ff09e212349ba80c0a48f0294ad9871f01cd49162be85010939490e0fc9456a48301440bd8836a47f0974a93825ea47b024c04683690e260dca91dc2910ca60936112824ca46b1e2433041f3821a14740f9946ea41f1b0c29651ed8baa16ba8dec6f30e6d121e2be85ce801f010c4698837001e121a8d0c10b293d45ee36686d70a6145461ce814ca26b0c44b6a51138d7a1b3417f50c3913e21e2802c1130191400e1c3803a9ca308c4ae8446d88da5b5a667c6eb09c613d25d6c18b27d92e863d69216970f20549d949838fca537a4bdc38707124e7a48ac1b1035e4e02449c4e109e920e69bc872a8f8f192c324876b0ec216b43e1c4d509690d165d08b870be62eb219ec3450d9a0cf2191c6ff064519de38d871d0e2a318a30ec6410df220c2289c987126a196a1ecc79f0b7a49e21eac2b712f50cee89a92c70a064af2175c11f1ca10aae26384690a025c9a10ac1752bad07a6b8a85012e39052e9de89150b9d04eeba485288037123cba4846f0a4d001e8009005000e024c047813b22f6006c2bc814b24865dbc2ee414b827645ec0969151000e024c01b83d92e9e04ec8bd801b029648fc2be9245067601540969151023a085441c89832e8246f20a5c14b000e0cec09d917b025a454410a811d029220e442e8053122e483c2e882a3246a1edc923414b800e006c2bc813b22f6023c0a59241020603e48de911303c605ba0a5c037000e024c00d857909661874861813b22f612dc3348717067604b48a88137042a0474017803520024014289924702960a9c14f9335246a07a40a486d90f6e1d5442c82eb078a24b4131864f0d3d052e09d917b248e001c19d812d22a2085408e91ed05560a8c91a87b7073a5d540a542ab800e024c01b801b0af204ec8bd812d026e0aac1ea81e88c3b03fc079973a8037491c00d9243027645ec0969151000e024c01b974f0036490c1ec833b027645ec0969151023a2ada291c6f10cc1006e00d923f027645ec0969151000e023c049803720024014bab85a1246a177425984b72e221c5cb06867b25b61e243c5829f247a47b4329839d199d0f660038093006e48ec923401b80361314923401b827645ec0969151000e0f6490782a3246a0a7c8f6839d067604d48d08093042a00dcb76885310b2236c4418523248a187424e801b08d21f1c127461d80aa001c045802f09fa142c889867701d1148e09d917b025a454401f821500aa0cec00383d9241e0a7c8f682a3246a04d48d096ed10b24ef4045802f130646f4291976b0c464902291c13b22f604b48a8803f042a015419d8859277a260c8de81e710a6236c00383d9241e0a8c91a829f23da0e74047808b005e127400d861d222603a42fe816e87b3015419d813b22f604b48a88007011e022c10a811d005e148c889867701d2039c27e83090f8648d41ec92470cda128c46e88e311b62154448890f028e09dc1f5816f0b3a173c92147c78c9e5d8a1ecd2450f860f6491a47c38a46444c01780070116015433b80e7061203a427e8215054e47b4923822511250f6609d917b00aa148c8898677005e001c04580e7026a46843e1812d22a20c2407484fd0676085408e90031ffe491c4c6866d11262ce42518ba5002608ac11683d307b223742f0885510da051c0a481a10f0e4c1a3e1c13b22f6001c047816e8cef0cec09d917b025a454401f821503c646f49df91bd0206490431692488a4704ec8bd8007011600bc291976b0a164904922813b22f6015419d812d22a200fc10a8623237a03d49df4523827645ec02a833b025a))) (q (ReplayFast.packedGroup 6 0x1904bd254e5a71220aca728edab0b3516445d49f9853227e2c2bd34f03b551d621b947492df10d44b7548989365222c2ac3792a0e5862a5ac4e5296944d607b91348cc31eb43b842558cc20952c29c4d90a4d61461c783fe8aef0f9c242877912562404a9b93dd047a1edc1e081410aed5c8e0c49722b09f1c04a2b584d885e612e3b28812b09320aca2f58478e1a4f92bc9c7af2a512266320870504de2262a26c8eb126a18fc373979328994e1e9c39326abe71bd4af958458bea52c29f2d3e525f1610e40f887d0495444e12d9112b08317dc45d583f92ce4e24a9147538fba1d4ac1ec5f5299953662fa94d912c160ee384936eac4358844bf583990561faab26d2fd281956c69c193988ea756c43a98967279e264cb265799a7365e644c855b18d6e56c29f6c207040602b4075496fa7da25ba9d6c713275960de944927f0ada4582b87c7132e1d60d62d885af0ac212d2c19c2a106d160c63f1871d2759577e04695deb05f17c4a64582d8c1a203ac15d64b130960a62de926eb04f1eb4306836eaaff55fcbbf582589b21252c11c1ff100a0802ab6c11f02ea55b2bdcd7b9114158b63cb962cb0431c5433c581f8f2a56649ac495589b61252449c955112560762998528af5b5eb40ad58118f5a1c7430698109247156c491466180960124333425584aa1982c0dc4573005606610581dab02f1eb42d6581588ae4f6ac09c71d3023116440954a18ab65282b23c6ff2c8d603e03c803aaf2b1564bca580da7f254dab1fd3dd090a58fac05c54b275154f6320953ca5ef1bc439b92f70cc15fce2de97a1afe615c2af9c25b2be65e84a9a580980ba50ec2d2813eb00f06b42315805831a253a9e0c121013603ec9e05803835a54c2bedc37b0efe5f6ac00c4d1029550f63d4878b070a50f4a4757ff8efe1f6cb81c5592e055f6e2ac97daaffb207c41f57fb8ca61222bfcc5db0baa05b2a47c385291d5fde2678836afeb121444957f388f64be2b53d6a720c15fc6264814aafdf114c21557ed870a5c92bf5c7a70cf15fa62299728afcf1104b2a57e582fe15cabdac4852f695ecebd98574afc717cc45d57e189c2252abefc70b12955f76280866eafb71e8c98457d98f72159cae657d780b60174340488f84e2223c432577d8df25df211dc26704755f563cb9596afa726143f557d18f5a17fca9c57858ab65e12be7c6eb09c613dabe6c0e50a5119c637c86890f2619c2be5c6f50cc55f26270850e9fd33fa410755c5813603ecae2556daada0562be3c121028d5a06090817d2d015f1601f80430ae95f0e34487930f755f062fd88cd11e55efe22b88a0af7b0dd421757bb8dfa1ca2b81c6412e055ee62f89326af6f14d44495461a8c2196abdac5752aae5ece0a080b703b55ec62ad8574af5f12143c1863f09c61b8449a88eb12964f7439184f481b3036408d57ad904a2192bd5c70d237958beb179556af5315c448288caaf4f1904381894aaf4b1c0c41853598ef24d6220dc5ed0d72106aba8c7792ea15e663bc9798af471214ae657a188f605042ba579f8e3e149a9acc79526b15e764988726883b1074bbb492392465ddab81c79f12cd513e9e5944eac8f1b7434896472e055e6e44d978f063d5e6632087932e7108ee1c3823a857f156c37f82b70fc21b84bbb82bf0e8e1d3c49157978e2a1eac33d57958b7a15cabc9c2ad1295248e3f0891d1246259c9e786b7083d592e3bc964aaf0b13942f642bf89c65e1211dc2bf04755e46024804505f95e3e133867a9c8f1b8436e8e46aa6b1e34a9a578d88a65592bc5c7af280d5e26047808906d15e1e08880c8af0b4d8cbbb5783837e0c12bc0c6ef12955dfe154836888df11bc27554cf887a533a9d7c6fd275d529e13794a6aaff022cabf577d8d121ca2bbdc2c50855172e32087a104de172abb6c783090a5db4bbbc55b2eed5de649a88eb28995dde27185ecaee71b7434895cd12621ca2bb7c83d125d5db6b19865aaed711bc249576785521012bb2c7830dba1a442ad848509c6195cb1985ecaec71bfc394575d8f4e19ea12ac25500755d6e237848e81df114c077575780ea23f429f57558f125494ba9d7490cc95d463ca85bd0f795d3e0c98154ae9b0174257803aae8f4d8c2f6574192722562b9ec71904fa19ea76dc55b0bd93b5e02c8057040d3b36ba492f89d9304641b94e859db63a142f98ecc9d033b5c76485f31d015cee19f93c5068d4e4e9c98282a94f1e4c37c86890ce2529c3dd57398fbe156c4b25735880a0f1ab98c10b06e50f663bc83d8ae5318140728204a7531c7c9d45725858a114c21754ada84615742fa94ad132158a63798738a67f1d54b1440ef858a4cfa057d47f01de02bc2165723825a05aab90d65d02de06241e254698bfe51a2b8ec6b326dd5c6e3c8879d1a6553de372877d0cb1094e27194f729a108ee129823aac3b06b4ad0c38529210c9eb0e8f23069a0d3c4ca95a11136014c0278326ab433c8c4ca89352b9a264c499961d0d221e44ad087b9030e5b6445a932cab431a44ad08f22ac3b1bec36e8f230d225872b8ac8170f4a2032b88c68526195c3e15e86f30db15c0e3c286912df152062719480ac935924394557baaf63c8aa61d4c326dd413e2a8904ea79b1e8413793cd2df95c06b0c93c92a815bf6341930c9d3b1a4474e56f987d61e5c3dd52778c16) (q (ReplayFast.packedGroup 6 0xdecc4c8dfb0dbe1de4450844730fa2fac2b384af14e1159e2ab85b90ace595c6e797b71b792a5e128826d0ef21e5c1bd87e10bfe380ca838dfb1f6a2614a888dfd1142111cc3e97d517d610d4538cae7195109b6136896f90325902136c7790f2e156c3f0837b152e3ed44c2897f2a46259c48c86b51db6067c0ce87e106f61de43cb95071f6a2614a8885ff04da2d6c5ae88a1088e61f4bea8b05086a231e5738b2484db1de43cb87e106f6541c7da897f06fa2614a888967126622b448089871292086cc08896f04da12bc2b993491f7618a47d8426db02217fc35686430d4e1de4be287970fc20deca838579083e170c2e2826d260e532422397d52fc210d400e881f11b2231c43988530c5a17ec10881471f5a15d429a848884db1e5c1bd8c4f14e2112440f826d07da1edcc58496f86f63824628844912de61f46578ae717e13ed63f3945f0dbe370a729c3eb183d2a5e2ff87970ef2156c2bc841f06f61f8453f8a831c362d8c10d981118aa112415b86ff1b8e138c37089232c7a067c0ce86410c86191400e88211c2a231c43a94c904223ed2257c79707d610d4ac387bc84a3107c1288e050ab61de420f879706f61f84c5d9507152e1a9c35a87e7130a25fc48089192f8a3b6c0cf819d0c8a190c3208a8b1c1e2d9470b881f0de2086c38687af280e627c43984af095208442478fbb27ca198c316878d2cea61ec7284a978ef21e5c2ad87e106f6107c4b3898528be3722413c4f50a6618ea128c41f1c0a156c2bc8779083e1e5c3d8837b0fc262eca838e53130a25fca91890112ce24641be97c50d6a3b6c0cf819d04a2209c0e9864315162074c4048278c864144318862d1f4640fc1088873119a207c2fd8a970a6a2bea128c643083e1de47298985115a1e5c3d8837b086a10dc20697e1104e2214128881d1c1e32d45fb825b1fad3ed67da862d0bf614d47d6542186f65082729c7e728be1b7c72958bb883e388ac5bc4112c79621e70797a91b91566631f9599295d59062ff9640aad7047cab553af8dc24ebac06c63b0f5a16bc26a9834af9b0d7c22e475386be0d0220fc44b0f2e107c9b786a5310e3c8c3a9837b31761de4be698b7318610d4c528beb189637fc65482bd0de60d7c6de82ff2c4e517c11e980d1bf55f362258797083e4dbc383988727364f5479185f11c06386c70a8c551bb217d42a597cd16c562eec668de931862f9abe6cdf709625f32b11d62331756336c6687750eee1dec7068ae719656336225879706f637a46dc96211bbd63161af91bcb0f70d7cc62441f883e1dd44c8882b08961e5c1bd97392c4262946dc5739a8be36f2976c82b29a1107e20f8e030f2e0dec3f08df71bd215742fa877930f5107e701837b0f2e112c4c988ad2fc226449768a7f1bd21de4bcc97391c2a2d8c35b86430c8a180410d841f033e067440f887304223ed42fb898d1bb13d1e37987131e8d632e388852ab1931bec39358c78e0e5e02c62c70d0e6d566e4b9897110564b64acd50c3a1860832a96c7112a5917260bd85c8afc3014c02883e4ae3b1bacbf056218dd654aca2f96210bc225fc96c93012e395ecebd984f8b18710dcc5b58c18fc21c2415b894aadf31decb7c57ad922e221a136c79707be0f843de826d02f65eb2c5fc7e105661b8c4a554af8eee52baa3cd47910015936c5985f72c9962f6ad2978709d214b2c5dc7770dce1962c51c71f314562e624b896a8ea71d4c2188de9316f1e5c3ba9374abb70894aed824eb14703941a0475388621de4c51844b0f2e0dec3a9855b1c0562d62fc8decb1671c1c2fb8800b1471e5c9ba54c38e0e17e4400537586f6112c9ba87e93146530a178c2bd06810b9617282f10db15c76b8e841eb1631ca439392790f7119f6386867caf5318fc24297a887ab1c241ea581d892e607439558af83365ca2c56c1ab01be0812c55c1a902ce080a1bec64506fa20f2b2ac2c12ca95fce3bc97f2b15320aca72840f0fd5629e1608368afb324cc3bc863f2fb1530e9ba94c2b14b156cb1058a392fe1acc9809360afb35f644b358a18e325912c4fc70d2c89627641694d0b11f00a4c47589b90e60842c3ac6f30e6922e645c8416ac4361d435386ad2c421f9ac4cc6df0fb61de43f39507130e261449a89332fb1625e38a87ab2f1d625645383a2af431e34bd057958ef25e52c49d52331231b7c3f3588f80f60552c46c2a92679541e31f950729a111e62558478b117016402b81feb11316f44845887889e60eabd0c5bd0ef25e82c42c2df2aad52262729488b107190c32282139f6220941095523930a25fc4b389192a4562064128fbb042721e4108c21100d2084a986c6412619607e1e687baa61b1a24c0f495392a2254c98654d3a9a625ca801c6fb200561fe15b9866ad135a2420f57d98ef21a44bec587d856610dca3a93c9082d5e062709780b0f74f544c989670d5a60faa3dc77928f561e61378670b0ef10444a558758fb625944b38991130a566ac39c6890cdd61c63c893b6b0df4bf4a11586d8df6508ac1fc7df0ff2264cc1f8990b03f1de42ac981eafe71564bf957a1907a23fcbd0586b91f222d2c34c967123a179ac33c70b09c220c2befc4e52fbd61963668302b0c71bc497c5861930a24042b9559bab361f9ac2fd4eb04090fc63bc85c507e21ef2c2ec68512ed616e3798302af4b) (ReplayFast.packedGroup 6 0x5fbe38394acaf4b183c9e156df8f364edaaf5c5f328b5548e40d9428a9a71e443fc548186ee1e1c4b253e18ffe4bd44c8532f8f5a205c2ea93b930190ca61508237065209fa785c7790dbe534c9ac4a878f4a204a462c28b27c122ae431888d2bd5209e04c80ce8f7f05bc0b487a92c1917b692c91550ada49422afc44129e511461c6842e856b167c2944255a7ba1214b17423f8b7215b4413412b84de385a077ce231c0a17b4bf98d7916ca09540958c5701de32d41bb932f0f620ffc6e484fd0eea2a2c54387970be217cc6fc821b047e2fdc220857727b61d943b7838d088e0ad40ab83e1309222aa15ac21b035a08042d895d90bae090e0aa81da847f138437587750fb610e49788987130a23ac9bb88a71266406c7cf83a507461efc0ec821102fa090c7858877017220da095c0ef196a0ddc9978dc90dd609543ba87db2fe635e43cb83092dbe10c422087e917ee261445388ad0746090c11f8b65035a114cb92838b071a04ac2f8821b0406055c1f083e308a223146f5888d0ab654f4139412baff637e437587e912fe261c27087db15122a2c54394812a4604ac3a6855f2f62025c15a97812f4a1bf470b8e1d2e9a627abd8c82510e20682b6fd7f31af22d94a79c2c5035a5fba2f6cdeb01de32d41bb8dc90eea1f6c3cb855b2a46517a077cdc904aa5fcc6bc843f2dbe17b40778b648bdb0e1421f84e10dd61dd43ed8c570aee2fdc9bb863f0c821d347078e170f1a53cc5468a89281a17b42f9819b2f2637e2b6fcdc90eea261ca2f5537a5e210e41249895130915deaa69807292109566ed87752fe635e43cb8dc928be261c4c2897f126a4f2c48089331232095470e9537087e15dc1f38deb2f46383c3c694f102825e546fc988718ae381416297770336523a2bbce1d0eea15daa9bc7750f2e4cbc2bbc7bd2f86385ca9b97b084ab1dd46e4945f130a24cc6ed87db2fe635e43cb82550aee4cbc65a87bd06ee54dc6fc898d1c2e54f4702868f8ab637aa2bbc77528be26144998987126a1bac6ed857707ce1ef4268868f1bf254de2de8dea8d1f376c3ba945f130a24cc3758987126a15dc1f395370e4223ac5458a870f62263470b8e0529261a3c2718e0f0de24be4b6f847b080a333c27c817301fe21faa9bc78d1c1e37ac34298988aef10fc49989011bd654dc3c68e0f0d0a15dcc4cce172ea25ec64c68df8aa6f37ac1c2843f07860f1411e81412a6e383c37892f908f65ec470242558eea3724a2f89851266261c49a8ddb2fe635e43cb96f90f721eec65a85b907ce10fc1c28deb26b24f746fc8e0f0bfa152c3c683c513fe1bc43ba8dc928be25fc48c89851266261c49a8e0504aa1b5ca47819b2eee37aa12acdc9087e2a347028ddb0a960e1438886171bd6149c296935927ba5ddc6fc8e0f033612ac3c694db2c3e038412a5887b0f2263470b58818aba17cca06587ba9ee4fe4a6847bf8eea60b43df84cf0996333ac16c4c9099a333ac10c35f06014fa69f496c0aff717cca8b57f3883e084c6f557d581ca376abd0c4e312955d4e21a8cb4abb70a2caed53ad8fca4eb2a9bc7832a6d5bae26597faa9871e6ca61555d8f065572aebc7ad30594f763c193dc9c8f1b7c7234235846a575a297c3e70a5d58d63c49634a9471ddca514269852209a2b20c0412dd5588e34296232925561e9f6810b040d52de30395e68d77544435d446f816211ba9f2c02f01d54cbe1f58cb4a103156ca9187e90d4e1aa44b3891d25b940be320963c9f631eacc104a9790164cbc407425181222a5a109c2130ab2156c1288dec8d6b3944ba944af9032386a109c779042640bc25787970fc20deca8382510d6a2614a2f87e71b761b6c3538dbf2f42328235ac779042640bc25787970fc20deca8386b504a22404486893312ce5444be285710f7a1ee426583ef07da4f94ac38fb1212a18ac3138fbb2ed242227d8c6290c5a18c484097691f614f966f78ca71be22b9ca5b8be8a05f1de4109837b0f2e094435a85bd27ca19043f095070f6237bc6f894b717d22b9c1ff8ca707d610d4bea84471142185c81754b786f661f45ab84470c0e22829f2c7e112ce2614a2f8dbaa61b20646f94213ac82084c35a87790f2e1ec41bd87e1261a0ffc65983eb0f7a25cc4b28819205d4c3635a8213261a09446fb964104261de43cb837b0fc2371cbd48e0d0de25e82986c70f0c7e19047068e150de21e343d593e484271de435a96410fc20dec3cb8e1b296e4c3470a8a8314fe371c7018b630436181ca6488a10426116462a56418b7a52de1288df68d6b107c1288fb50d694c1ea5b84f88d6b09443bc841f0f2e0dec3f08df91b9216f4c438e230d6a1bc420f82511bf216f43bc84af28be4c1c65a558780aa01442c95307930a1e3448097f29f6b156c2ac8ebe84271b84271855b06f61f8422482b7057e1bfc0cf819d2c7a190c322862904251ad620f8e05083e1e5c3bc82511bf215645b287e106f616f43d8821b1c4620742578fb5130a25fc480896712325e5435a8fbb26923b6a7ebc0850092011c041840507813eb60729302912713844494a9781121552538d3c9284109b637c872684a309444b7826c8acf5344b2d971084db2a5c2ab825104da37fc3bc87970bfe380c7da8987130a23ac9e589330ace37f437c86890cde1ee424b85b9302d159e128826d0f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e44a2694cd19fd513667d825385ae107cbef8d69302e5f7ca2683d90eba36e46ef825326e6066c9d09725188d605e6f497dfa89a0b5c3c883d90eb61d54bef8dc71c065284c2293870b7237dc38087070c0216b470a84b11bb15f7e16b83d90ee61e44a6686e5083e54ac223844f1ada559462557dd883e34aab2dc6e926ed5136a268b62ab97066ca6e544d96aa0b5c3c894cd16b14dd625585269c531bec3848c6c91f7572c13b478ba742341a16bce290f160b5c71046a1886e4dd216bc78b1bce0b5c4c3878b2cb652ac6e242d78f163714b2d82d707b21e2c35088fb126a557411e848511d61b943ed863f1bae2fcc38384e10de65c7427c944d055a02dcc108c5291f70f64b2d889b0dca1f6c16b878b0eb21c442a58bf30de646f41a4835f18a6513426f88fb0c0a2d82a26c7090c7e5f7ca2648fb8e124cdc2968d7501961134abe46a1acb624d41ec955d27ba0a5c24288eb0dca1f6c16b87210c7e1e2cbee971b302e23ac4a584f509f21c0426780ff0d4223ec2a1581789c63802befc43d318235d2beec8eb09c2627cc63571b8d72627aaa5d2dd105e552ab17c3490685224e2428892ac430adcbef4e298ee61e2c1ec82d72cb61d5440c9447276617c4700896f2c4239aca2d8e28ac431b94c2c8de6aa8751dc45d537d9032181c9d9536189c658f2982c55b090a15d293ad27523f13bb630285289dcf17dc9d248bf8fba1c1c270894b117e2654aa184169d971214b17955c9d5b220c45a4d5b8fba0dec982936085af0b5c6ad4bb78d062eda27dc53d09f603f43954d5b8f1638026a8c6dd090a4df4a554d1b8f3a341a45ec79b30790b5e3c58de70f16341cb2d8773071e1e2c1ec8d512fba0b5c3ae88bd089e2d846ba8c531b8a520cb9248bd9aa2596c3b9878b2006386216bc7dd0c7e22f416b8eb11dda35842ad86fb0f3a112c1bd8967132620042fa898d1d950b5e16b8e18917b18fcc5486e505ae1f747568d5b1dce156c3ce844b06f61c044b388a3261222f448e89932d1220042f1987685af0b5c699971b08960decb108e3485af1beca68897f25b2508c16b98171a3562a63ee863f1d623bb46b08ee90ab61e741bd8683107a24bc9ee8e54b02f112c80157ddacb60f643728d510f164e2c6eb57b58f3a5932bd6c6fb0ffd5bf6157834b064535466a8878b16c1596e3c58e1ea96b577ca44c1190aa94df69be97b685af2614480898711d624d42ad86e50fb61214bd7955d27ba555c2ba8571044e1a5434982d70302092cbd685cea5db4f749fc87e89aa31e2c6a88e2084db1a0c1364d518eaa181cc0983d90f16379c70c8e1f0fb6314c6a88dd72cca35d415b8e0129a2261cbd78dc49aa30f6436e878b1c3e181c3aa8d511c261c541b78d75056e38043ed863f2fbe3a9e4c394d09aa30f643c58e1f25da24ecb7e8d069a2b5f743934c4d8ab65ed21ecc78b0f1a0f647054bfd8f3a4dd21ecc3d90f1a37821eccbfd12fe4b64a4483d90f1a35446264bfd97fa3a9ca55878d1a292ff675394ab0f1a2ff4ad081ad16dd2ff63b9878d1d4e52aca8e8bfca9131e3475394891bf652d40cd944f1b7d52d63ae972516b5520e0cd944e93f362bca2743d9b19a0f64a5a878d0e2a1d544fc9482a96b633430186070bfe17c41ec87150f1a1d546fd8b7d296a2e62a72c6df2c2952263c69482a89f5ddc586d3552955232e15b8c7a87b3232c1ec878d161a25fc96c8d51a74234021ecc3d931992d2e3c998a5273662a44c843d991963a9c3c687730eb6381c3c9870516961c3c38d8e091ba21a241ec8def0bfe3544c0b85b93161354636f84972cb619ba5a5c7930ee61d6c3aa8dfb1aa220645a58e090b7216f436f86891bde1f9c2ff85ad289e261a6a8c80b288e17c42ff8dd1291237ba5a5c819316238224fcc36f16b5232e3c68c4d1696232c3c689f92aca35424fccea70f1a1d5438e880d1032381c4fc8e089697232c3c68b4b290762ec6b74b4b88aa383a465c8cb088e1e34703939b132220ac586cea729561e346df48cbb19e232c586878d1bf52c363c88ea70f1a1dccc528b0d042662a44c8939b1a952c36753878d0ee6520c5d78b4b273a533c3768b0ca9073a9c3c687730eba520c9cd939d13221baca72819b2e4a360aa41d5651ae1232e3c68e07319e1e346fd8ea70f1a1dcc3ae88cb058a520c217843103361fac4bf891931a1232e3c68d6f0f223a9c2ad86410fb61e343b988cb130a25fca9e891908266346bbb8dbe9197156c3ed87e70fd61aa4205840d119620bc76d58cf8f1a3132c66c78d1c1d630e1098d70b177084c68058b18f261b7c3449662afdf1b7c338965bacb61f9a3fcc7070bee1fe29bcc5f526f22582b20c4e52fdd3ade22b8607101d3a9e3c68e0c9a2b360c1098d149aa335441098db098cf1bf437f8c669d3b3a7c75686851d49287674e8ea693f31b7c3b987e72cb61e4c37c86890cde125c338878d0dbe19043ed87730eb61d543f395ad130e26144bf8935129224cc39387bb26b21ee408284c10b7217144fc83cf2fb220f430b855b0b5a3ada4fcc28d00a61e341c7964129ee28744fc58998f126262c4fc2d709f1626638787a50cbd625699396332ab9621e38d8526b093149cc06c4d7096d51663d487d2a7a71bac3a4873f28b2514232fc6f12e5e50a432f873327a61f3ac03c11506e5) (ReplayFast.packedGroup 6 0x2d2e5a58d0496932d246b542d185a23164624896f04a5316612982d112de33f43aa82d704a6179462c9395042635aa168cc5905a2179412982d70eaa316c6388d3b272a084c6cf4c5b84a6179416b83d928d217fc64094c918fa1a1450b8c5a98b30b442f2825305ae20649868d0518a25f445a5c2131ae52d261098cfc8caf2d241098b3685a3179412982d705a2315429c97d11bed14e66bb82131a110b4616883d905ae1794bd185e504a60b5c1ec8cf70cae084c6f697d11ad90b4616b83d90d221b742f2863f071e1dcc2ad94d1130e261449a89490cb20b4429c8691120224cc3e086f92fde014c5a5453984a631642f282d70a72084c67c8cfd1a3b26346814c598bfe180c6e6453984a61d5429c953930b914e66278c45131a3122168c9490fb61bf427295ad0e4e252c16882930a724c5c62c469780a6231232bcc49188625bcbd18c508907120c34b865692a3362cc408d968bcb17941ec8de90dca1f6c68e863f1ad2377c4a88c472c423a9a4a8c75512a2094a2f2cddf1a3a35a46f4825305ae0f643b987551b96511c40c85e512a3355c5aa45e5988e1b943ed863f1bca33ec37f879729a20dec15b8987130a25fc4a58967260217944a84d87a792479a6abc607302531ce3ca849b0e0631ca694c81929913476129981b16a931fe31f965a98f31bcca1b4c778fc261fa62cc29305a2089c1254b4b8dca1ca4393810529ee0a4c32b84830082285cbab47c18b8a5f943e04a17b13e4f72129c2d704a603be0778d0a93bb18043ad87550bae05942d8496b82160cc4c194939842633da27ccdb909f20b5c67b878d8426359227cc4f91b8d14fe34886ff069656b227cc2531b920f646dc8dbd0a7e22842f894d112fe246427c85e88a7f115c5a844f9833654c2205c68512d50f6e9ad93a8864f1134c3b4253864e094c5ac43b58b7a0e02129c327165a0b5cc1082530bea17dc2ad83270f221f741ec877316c62d4c5ab94d1131a541c4c2897f16ba24cc96c86851b250c9e19382d707b6107c67f4327864e0b5c49c83db083e094c2fb8cf905ae1e44c1083d90ee61f742ad9507083e26341da8413289e33da1dac41f1696340a193c253064e0ed420585f71b99102e1938ded076b094c2fa85f91b9d0c9e16b893907b6107cc10825307b20c9c2de85f51a260e0624294ab297e538a193c2530be20c9c1c0872109fa0b5c49c83d90dca0f6c20f98210f1a1dcc2a593a909be5dac6888d351436285c24294ab0ab6513c4c38985033624d4475890104364f7466797b30ae258fc34c95a9076a47121c0c2d7127260841ec83811b765e8c6f9438189fa0b5c49c83db3042094c3c883d9071e1dcc2de85f5070237fcabd94ae87031f743c883810ab2102c8f38987130a25fc49a8949120224cc96c853f2ea258fc71e43818ab2541a193c2d712720f6cc1082530f221f741ec838f0ee613e42de85f50ab20e041938c770df652bcacc897312e220ac96c91e708164dba193c41f0f221c2415b844d26de0c9c4c8882b295638f21c0c2d73042094c2ac85bd12720f6437283db083e17c43c887dd0c7e0e3c3b987110a962774384844d26de26544c9889b31822434499896709be5d441c085270a5a125c06585932afa05e4afe88b12659277612989db8bea312a27cc2d712720f6cc1083d90ee613e42268c4889f337b427e86e50ab660f4a6886b10df61c244c3898513b6277449a88eb1202316424293dd199e13e42b886970d3203fc2e2887e9273094c70185f5127237da639c6852c9d24e670182d707b6107c68e82530bee34a4c10855b131a24e46ab43dbae220f6c6398dad2f1a31e2639d71107b6361c12985f718e65e346324c7398e65734b8883db1b0e2634bc68c7e98e75c441ed8d8704a617d463955cdae220f6c6c382530bea5734639d78d18e55736c10855b1272371a6c9c791303e4e6a49cc3d905ae1a14c1082530be21dcc3ad87551271361e16b982104a617d42fb855b0be20f643b9875b0eaa364c6d18d87131a35c43428939a8f6519449785b9127262e42d643dbb042094c16b87910fba0f643b995cd3016156c2fb85f52a0e0f6cc2ecd711ace26346b543db85ae0f64a6889851266261c9e589350dca608412985f10f221dcc3ad87550d0a4e74a3d896b30ba1ee424b83db0b7216b4688580b9ada5736bc6971118960f6437298210ee653444c3898511d62404ae6944f0336086c21f8c4cab9b602c621453f8dca1e4437d86912f4657343948727295e3c8ca7b87bb09060a4c08285c5079a14fcc3583f2b0170b5c1ec982129a225fc96c8919130a24cc4c389490f221dcc3ee855b2a0e094c2fb86e50be21d74b92819b1db6513c26f86b126de602c34887290f760d241e6936d19f1602e6e1980b1b6d5e8ebd1989fa7f252aab88d7113042094cc4f85f519fe4e844c8882b295636f2c4fc2d72e22608412983d9313e62a42fb94d1130e24d467c8cfd131a340ca3d8cf6b15333fcc4fc2d72e220f64384844f30795c461298e030bee17d46ec8df71a120b5c1ec93a1132a4f2cb88989d931a3852c3bc44f19c960f63c8983cb08b4b649d0583db13a4dbac10cde93042311c1ec989d274233eac10c2d73042107c67d58219ad25e345aa5817971617d45c457df8e22149aa62c29529ed513648c94c484a7094c68482d704a6)) (q (ReplayFast.packedGroup 6 0x2796324864d2cf5231625a90668ea7419c3298fcc82573c5478d856d1df5030e74d80c310365dca061c12b01863a6c3b086c70d7e1d6439a87cd2ece0644b4386470c923aac751412b9d361b1c35f812b0c4e1cca095c1990d8e1afc3e5812a84af3fe4336907c81873a6c36386bf213a030c3e5819902575d9c3198736818741bc84982570186024409583b3145504ae12b80c301220ff4849906f1d361d4c09583b7145504ae324864d05063fdc36886bf05fe0d7c0954753a09a095c06180910eda191c326825f1faa4c845fb82df03aa3c7a12bc6d10d7e0a9c1548fd52026095c82682ff05b22fda12bd06f2126075c51540c3a0de424c26480431d36192432682831fee014c06182cf0ea6095c4f283fd07660e3c1d88f651faa06042b688c5157603c404a42578c9219341418ff70ea6095c4f2c1911455095e12b83fc8ea71b1c368864900ae1d4c4f242578d7e1b44b6186c7012a0d9c8de825705fd030e57a819107660ff4023864d0c8e097c0618a8d0129030e8268fd502a2603c061984295eb424c8378a2b9d663d924f2ca2b15ea09bc4f253578ec21d649ab83fe9d373a6ca8a838f076e5b448378f65213a20743e587b1212613240c0856d2a160532b68d6d11c393a6e70e96d1315e41348378fd51d361b4435f881d0f96424cc5881d53089610ec218f1eb16341343b68759079255d47b2856d199962be74d8e1d038e075c40e87b10f965b4483790931f2e5abc7b24ec985523b22b42d6851e9162a684e90710ca63f62b4ad6951f713a6e323909d20e23a6c7ec577381de3882095c12b18ad4bb63c192eca0235dcc80857d18da21db4be8412b8256342ac4fc18d2e32525ac3fcd790892342ac3bc6470c9a596ac35ce2330bb5d4c6bc58459e3e0c14c21c2df17ed60ce788903709e24102249c6470c96124a976c6e525d95a1eb438f66b01f19343258081301d40ae7b1902b073a3f4ac10c92b130a4bc2c0fc2a12721095e02486d10d7e0c0c12b81130129602e324864b0b4212dabf2cfbf0ca63faa48ac915085d3ace2b68dea9d573aac3428eb2afb354bc22257d1922a10b2b4ad6951f315ece36886bf06020d7c1b29390af530104bc7c295277d5dce7a8856d200d405e7ec901705b63c82818cfd920620e747b35765837a10b2b68c6470c925b44707573598ae0d2c5fb57118c8e383ab68c6831c2d5b2e39290169d37194c7074e939d2639942f98e9aac9f1d843ac964f0f9d5a0e323864d05da596e152825eacb33ee4b658f9cac9f18a43e953e99f523c547c680fb02fa4fa2b24c1352da158fe2d08526ac3f1b143668734ab9b17fc40755ad89c613946db55a9822a5dfa9f3c4dd27cd567e36f938aab33312c1a58beaaafb495c90382db21c5483e35e920e94ab2954540944f149155ee37a923487670ecc1fe54f78aba567aa69c6eb0eea1a24b2c945ea98f44cc28592baa5871dd4c58513ba59a4b0c281913aa9371c1ca6954718e2a1eacbeb45158e221b0c28a8732a8af135c26e8526a86f135c2d385a1006e12caa09d0c1219e0a8c13f53d980b201742db53b386ee0facb255395a8e203429b2d75d0dea394491a535b94aa296404a532d80ba5a0a98bc7832f511ace0f696e4864b4fbc5a3431d864a1acc18e4c738e0a31ca986c70105661bbca2b52efa7364e0c4bb52eb89aa12da5a3c79f168d4b9e3cc8800a38b156ca634ea789d203842984e3d86964eba6d6c10b06e1367e31f86e51242479a6c9c74d0e821d1c3a793088ff761144bf4745a9564fe4aae473f8ff61cfc3a292ee8e7f4dbc39f87fa9903112cb344c7d8dbe1fa2639c449284209bca09831e98e3094c728827f05460f0a62dc38b059210ba62cc25307920f1415394f4968f1c0c9b249598aba17d43cd92e692af13949ec4897814e00ea3c6c2530092011c1e346b5835a523a2f2c2532c3e0544ad592fa8acf094c0428049008e020cb9a453f9682084c59644f99662084c5a2447f968e084c59a43d9b186340a1e8c7ab0e2a3ec435a867a85af1b7c3f389870573226cbc7895684a71d543b983d904a60b5c15c85e509f21e542ac85bd0a7e1f7c2b386e529a2541c4c3898512fe24d4480890d1266246424185710ae61ef43dc94af2fc611fc091817f0d0a0f442f88b5f0b2320649d943d18b1e164424f83d12be205622b3c4f916c514fe5ac84f984a6181c1ec82d70bca0ae427c82530eaa4df429f845716961a44785453f85ae0ae43ca85e50b7a094c1ec877311420dfca4d94d089f31d5416b82530bca14fc30382b90b7a0f643b984f90a721c541b7453facca14e227cce1518e63762168c2131acd0ae615c85e505ae14e415c8c5904a625bc2f282d707b22d2cbd1878d07b20b5c2f282b918b2094c4b78b4b2f4633da15cc25318b225bc16882d707b20ae427c8d050ace384438a982716bd13e615c877307b20b5c2f286e529a2261c49a848305a20e3c34886ff2f4614fcad694f7069e225c27c8dc0912f0104bf798b10b8a1a5a1bfc6910d0a384215cc25318b225bc16885e505ae0f641c787731c362a0c6848a7f0dba1a4437f87971c061f7c2ad8c5b2ee61ca4b24847f12ba25641f6892b2fb2225c1be865906fe0f3c1e6831f25d60ae4c214c5b9c360c24a2195a10336179416b83d92eca371a62ccb5704a6606c2f28b4905ad) (q (ReplayFast.packedGroup 6 0x65499041cb81a63dcc430811f0ec21db43b386490eb2072c835968f28820d5eb6690668397034c7b9886112da00a430d906c81bb3dcc324864b097a41bc2629067096e15e44b640d3909606341ab90590396037480380d307ea3c544588f3703ee0ccc073802f02d10fd6425835720b2072c06e9007100a12f4154818d07fa3fac029888b007e191c326953b1f960894145827320de19b483384d709aa41ac834818107ea20ca458c84b039622760798826900b034c154818d00b2627c04a81e503ee01147d48f371e2a5d6441340d38c92192c046810b0232044479b90691e2a034c27e8503118903761ab9059031a3fac029803f0d8e1b44324864b06920a34402834103ee05bc0b4802f1162227404680dd0212043425a8fa920d2419c0be9698913b06341ab90590da21b1c1a48805068207dc0b78169005e22c47f5828d00a600fc45a8fa902fa227245ac18d06ae416436886c7069220141a081f702d200bc074816f11623fac1468053007e1d842fe88b520d64fd40c0851b1066133483448b58bfa1b1c36786352c7d22c63b080f1020a040407490691f52147428d863527e920161ab9059100a03c407e810101ee3c547d48f37014a079407348059fd60a341ab9059031a014c01f8805319e20cc0be81811f5241ac0f2950a900b0d5c82c8feb00a600fc402889db19e20ca402c6d102fa06047d4906b03ca5b9422d948f07fd072e1ab9059031a3fac029803f0612072c803828d06223cdc0fb8169005e039c0788109021a3ea40be96bb1065072e184835720b20aa44af838f039622744029070913b0aa4ac48feb007e1d84363880b170e633c515837120de41ac07881810041072e1848463039607b47d48f8d2eb25a021abc18d1fd6111c1ab830921860c3c79b90070216227406182a90612111cbbf83fd299e0c9a44ec2a92ece45341b843579fd622744589007051a22d4834810506ae2bd6392906e916b41c47f588b1200e0a34029803f20de633457a8833020222d257ac17d116b18e47d448b1888e063436382a91162030cb8a8404916341c41548447031a3fac029888b007e1924c67906f07fa28ac148906b030220cc07883f520d21cc476483711162533c833866d04ee112c6b848b18da2192432584d52e3212d4a5e816887eb1db4323864d0eb2040c07f8fa91e2a54ec98d439981fe20ca0afc29120dd00a62bc86490c9616042c5906b301a419a010c053052220ca002c0050612057c1eb83d330863dcc82c80210052062c0e5845b02de118cbe8844112de0daa0afd8af02bd072e0f281e320b2430c79b415f916a41bc7e58225051e0f9c3b086490c961d64670809303961f4c1cc83f51162217c44482750cda419c25b980b0af2057c7b941cb9f960f9c3b686470c921d646aa8d4f15ea5b441b28bd9049232440e583c299c322d47e58225022a0014184828f06d20b3c1cc83f51d5a092a57acfcb07ce1db43ac8f5b078e0e7464848b5800a0c2414780530c8e1934152953b19c23c541c783f5116a41c401e811506e21cc483496bb01fe4ef2002d071000a060c0c38fa90c6e41aa002d06f15ea191c3248d011a061a1434180050e62341257acaf51f6e011c14780530d9e1b44323864d07ae0f4c7b9905900b204b4a4e9381308607dc0f680b51f523cdc7c6953b03065d64b6a96bd2a05001683483e70eda191c326875931620e3c002810301fe3ea478a953b039e0f0a57ad07120de5aec3198af49f6f0f9cc5d98b907ae3dccc678fb6aeb303d407d8f371e2a07dc19980a501e2039a7dbd7591f520f9cc5d98b907a641647ad8fcb073a1db43ac83c702fe3edc14780530c8e192460f8cab195a0ccc79b80f5277a22d41fb868520dd633e83798cd897a2bd426298c3b016419abacc3e7317662e47ad8fcb073a05fc1479843023a62bcbac58bb8eda1d64b4183c519c162e67ad817f051e3f2c112839d04e2222445883f2b1630a3c6708fcb044a09c444488b131623ea41cc98b91eb605fc1f958b999c262c40e68fa8b16341a408181831f960894b5e828f00a609c444496bb10510e661c78ce11f960e741cc58afa0de1edc835863720e10016147805307ea22c445a888904e20014c22d6bb2779610e1eb83d31ee641640c581e502d10e661cc8f5b039640dac07c1cf206d5da60e88f14ae6b05f40a35711b0ee0b3c05d41ab83564e02861c6490c9a0c2418d82871fd51a1e0c1810121860d4a1accbed0d061a1c1ac4f2f81ea040479756d18d0a1a0c70c4f519ede04b47a8564f80ae016c1a35581a05a0f4c7fb542f8c921934150828281875dcc061964e877b1b44363942f0ed61db4324864d0c964c4c1de8341067e117c06f81f703e25602097c0470c9a192c056812f007559f615988b8aa1717540b754df88be46f60fb813e9d3760b455e4e6f9eda3df43368f748187030c73787610eb2537cb3e87cd0123024404984049cdf279474d940f01861d843b5864729be59f453d8091012612f426c840510365b447fb8fd5212641ec8438053008246f4a8585ad213215f42808e6eaa1718947dc81852ed146f636386cf0c2e149a759c60129393aae048809307f93a8eb9a8e1c84af095c84e4e9b847a030c23d97111c46144e372877d0a26534257ac4cb09a241aa55dcfcb2dc23faa1d9c191076528ae0cc87cb0809) (ReplayFast.packedGroup 6 0x401c0149069000a037402c80a7204205fc01f839d2dda051c7c6800b002e59244198045262a3c5416d824a83bf0164053902102fe0504c5d8fcb073a5bb40a38f8d023a22d4b244005814e40840bf80f1020a03e407f8103200e3cdc78a8fa9000a02940f18feb0662039a0dcc029039606e20e7c2a106624e420dcc03f005241a406e80a7204205fc9de80531fd6029c810864703720f2c7e5839d13e106e60a0876d0c921d6498983c681bb12f426684c1318641aa014c0a7204205fc0a0876d0c921d640148f8d024203741c783c7028e62ec42990071fca06e479b9313226a3faa0dcc10d00523e3409080a7204205fc06e838f028e216c45b81410eda1d641e398bb078a1e340dc86d10c92580c9898feb1c9a0f5c82c8f7303ee073c7d498432ade00bc0738639291e51a41de41cf80523e3409080a7204203741c781410eda1d641e3817f028e215443a98bb06ad03760148f8d0242029c810817f01ba051c42a8875039e3ea40ef8357a00e0d4e080820c83bf029c0a098bb00523e34090902102fe03740a3885b116e216444181b90c920fdca17907120de2aec39886912d41073e31c90708387026c07e80ba81bb00a47c680a7204206e40bf8141007e1d843b5876d0ece191c324864d0c961d641ce839b1f9640dc02498bb04c24c6413183cb05f2401c049906f059e3fac78a80fd00a656bc42188372bc263348339697287d00a601481bd1f5100a6053902102fe050406e810101f603d48038f151e6e62ec02281c300ae07ccb248f4b20da3dcc014956a81bb029c810817f01ba08320dcc29d20dd0496167836a81bb029c8108ef50c7a21dc43c889f015a3f2c092838f01b904960539021028262ec803829902fe00fc32386490c9a192c13183cb04c241bc1678feb012657841a99067062212d428d8f3681bb029c81081410c7a3bd40568fcb3176401c14c8877116621d442a817f007e051c0a683f707e6002c08f812502461e5c3bc88371ee625942e198cd12e61ee2056c877116621d498a885502fe00fc14a839d22a2051c1fb83f30016005c09281230f2e1de441b824b049e20f4374892f0905029e05380ad1f5205f406e803f20de401c14d810111161b4432386bf0c9207140e38f1506060fd41ac8bee82d7071c81b415f813202ea069c301088902b60de80dc814f037406988550c8e19340568f15008a029ca9d81c31f9640dc1cf81b91f5205f40a3811d023e4e0402c8f72815b057c06987d902d602b479b8099039e02ea056c16b06ae057c06e80d310aa015c40280ad03be3ea40be8147023a047c9c08f73116b020c0f5816883bf1d843b68759032a18d431c931f0f9a253a0b5c35702be046406e80d310aa1d843b5806901f603cc0a38fa91e6e047408f819503be07cc0568f7301d205ac31a851b0b5922c619996fa86af0e3ca8a8fcb073e40dc0e380dc839f0b3c0e740dd86ae03747d480d31f1a04840af8855028e060431a906a86af03747d4838f2a2a3f2c1cf81d3206d03767c680dd1e2a057c06987d92d820b3c1fa9007039f0aa408c83730e6241c206ecf8d0242222c0698855039e3ea40be8147071e54547e580dd06ae0a5c83740dd82be192432584bd00da41bcc6684c501ba419c43284b5109e13f428d95911e6d222e029888a839f22c480381cf301e04840698855028e0e3c1cf95151f95073e0ca815f022601140699315030205d48358f7309ba4cc45d68feb054e3f2c0e7903705b25aca458c15f008a04840698855055222c40a3818102ea41ac7b984dd175922c632686472a763f2c1cf980e86af057c7c6812101a621547d4817d028e0e3ca8a8fcb073e40dc1ab9007055225143989356911727947f54357807e3ea40be96dc82bf050401f876b0eda193432590692d7627947f5805303960d5c803828d02be3ea40be888b20b222c418483111e6e015c45a88c5008a041c052803b237a039a462c8b502be27947f58357200e0a3402996bb007e3c541fa93e8916b0d5c80389e51fd600fc02981cb051a057c7d4817d20d25aec445905911620c4479b830915ea20dc47b81f128fe13f42a148b1a0d22bd4b5d947c91170a34029830f15ea51f20afc357200e034c0e587d92ed20fd4ad7815e87eb191c32682cf05b656ac7e5435781a64c544f28feb03961f641fa8f3711163c5404c88b11f5202ec167987706ae3f2a458c3f51e6e222c78a809901a627947f581cb00a65aec3ec803f02fa5c447e5828b277d222e1fa8f37055227947f581cb00a65aec01f86470c9a54ec0888fcb0516222c17981c306d23e34184809f039e3ea40be8837109a033a445c64d0c8e54ec7e580d310aa40dc1cf81c503a23e347d481212e690fd606981cb10aa015c4028fcb07ea3ea40be888b008a02949c0811d03b240dc1cf8146911700fc4f28feb039620147e5828b2d76014c1fa8fa902fa20dc43b93451e29201602b82a901a61f64323864d0092545412f953b071e0b3c78a95cf2b5e05d47c696491ee50fd6069931513ca3fac7e581d11e2a0d5e0e9903705be5aca0e5d06901fe040c78a81d11f51034e4f280d282bf06f47c640d390c2050401f8feb00a6034c7b9817502be037441981cb20d203fc1fa8f148397034c7b9811f0396218426e84d506ae41aa1fac76d0c8e19340828103200e3ea4154953b039e)))) (q (q (ReplayFast.packedGroup 6 0x160c760866d1e5a2e644b181ab03fd09de07a8f27000a1e347a186530c8e192413b8f3f2d1e160c760866d285e3cb213bc0f51e4e0014329878d00d603c43238649285e3cb4b6b866d11c62b8444892db2b763cc20d2c06900da2192092c7610ed600a40b08519024a189c2d8412581ea1e3400080051e861934323953b1e56194c26a816130163cfc7a18005024a15b40b1c1d51e49049632386490a9618b474f94331439028e28d81608003071402b8045014a4e043c681cf0c9a191ca9d80f10ec21db43248001278a03ac19989750146058431995c7024a604c7df8fcd1f92030c3368d710896340a0b0c6490c961f0a092c0050146194c05280f1000203ac3c693c500ae01149c081cf0ec2191c32480dd2b8e059cc098029018604947b18f4d02c23d72092c0a5278a1d8407880eb3026030c002865300ae01149c0811d039e191c3248125073e07648248fe320760586733866d1da10496034806b0c8e051c429885910d6220cb70824f1f063fd40098e670345028e3c680a501e2000407583330612257c02b8045270204740e7864d0c8e54ec034806b1efa3fdc7ea906501ba3d9484e873102c6051c42988591112220c0b095792b020b3c764400192be015c02280a5270204743c681cf0c9a191ca9d805f00d201b403580f1000a010c3b086c70c7a13f428e851b13e2049483d8f7d1fee3e5c7ea8ef708d203744b982251eca204c83280c30fea1fdc84e873102c6051c429885911b621ac40f8883093a028c05080012dc216142fa894b0caa069420988a282c73d9432686472a763f541cf9673128a4132092c64d0f1a191ca9d80a512be13f428e851b01e204940e780050ec21b1c368876d0c923e0c7c08f691f1e5b5c11289730cda238c409842f1f1635c444880c3089a5802092c64d0f1a191ca9d80a500ae01149c0811d12be13f428e851b13e21db43b081cf00d603c4002847b0d8e1b44324863312e6204c21781250186039c18481632fca194c3a996d71f9219b44718d711122112c13b41638a36147402b8045014a4e043b0876b0c8e2e8c2fa8b990b5a058c9f3835b2b4925ce0fb833301cd18ce3b5876d12e50496072864d0f1a191ca9d80a500ae01149c0811d12be13f428e851b13e21db43b081cf041601a436386d11026080c21780c301ba18cc7ae8fed1f9a41f43988125110621640a396ed073e408c4a2903a824b0014092923a8c67015c02280a5270204743c681cf0c9a191ca9d805f00d201b4002846914563d347fc87311576214c46d849d0afa18cc7f94abb839e1934323953b1f7e015c02280a5270204740a396ed073e3f7c4a28fe29457001423486490cda5b5c6b888dd14563f24226844b185928ae00280430c8e192411286531042067c76849f18eda1e340e7805f000a010c36886470c923fd47e98f951ef641e484c822508d2194c33696d7175e3b4446e81f7104210bc0cf8dae92bf029402b804527021dac3b6815712e52196432815a911f223c0ac486590ca238424e478d8202040c3b5876d1e5e1e348058057014a01149c0895f02ae07144b9c1d5027d257e02b8045014a4e047a88f6f05f23e144af970710aa21d4108495f80ae011405293811ea20504002847b0c4e4042462c0fb2e0e556cb9f48b782424d1a45ac4c1277922ce26293bc9163191c3268fdd2a76503a44fc10b1161225e01e93be91171c841b9485b8ec2191c32487591d163a24b488e8f0d061f3440d8e8c900b191c32486910d122b8206ec05901b91e3608080fb1e111ba60c281771ef1189602a80531fd912f60c1902889270a249c8940e8907040cb6743f7a1265b4c83d43f58c9233541fa96d10d2233721fac64919be33521f9c44b01850ef60ba956a835706a40d54005892600121acc5590ae90d5e84e96cb21150d56312908a852b0a54842850320f10c4e99583130afa16047ba4313a0ee162c7bc42f980b204d41ab42958a0e142c83a41dfab7202ea005c85f313500160028f5b039a3ea4005818520d618a4838400b800a3d6c0e68fa903aa3c540e08f8d03ae002c81b41cb81f630ca0dcc7610ed605ae02c805d0b6504be02b951e801703ec005969a81bb04b49c040a780ae04ba014c6490c964baa00bc7d92b5d002e16782df05ba3f2cc3b9006800b0014053902102820a6414a900731763f2a002c029014e40840bf80051ee6047c00b8f1501ba051c0e5800a81bb029c81086470c9a0e3c1ce839b1f9640dc17c8262802f00147b9811f00a200a483480a7204205fc0a0803f1dea1b1c32386bf0c9a03fc0058147071e0e741cd8fcb31760f2c13190071fd641bcb5d8737059e0f5c39293231a9a0d546ae84ed06260c2c6cf400b80a2029c810817f007e611442c4005805241a4053902102fe00fc02c80dd03722164002800b1e6e013c419931503be3f2c1ce96ed028e3e3408e801704960d5c78a82df02d50d5e326864b008a225a0efc02920d2001406e80a7204205fc0058f37037221640a0876d0eb2077c1c783c5028e04840e38f8c83bf029c0a098bb200e013c810817f007e191c32683cb04c63fac83782cf2ced002e0149069000a06e442c80dd00b2029c810817f007e191c32681df200e002c7e580492c923e340908147071e0e6c1e58263206e3fac83782cf05f2008478a87d90385002e0dc885903be) (q (ReplayFast.packedGroup 6 0x592c1d2856d203d25163c88a15156627d455a867b07d60ddcc3882670f7a17c41f185b902ae16042d88aa8912329e4024804b04a6159c3328aad143e084c51c48879502209c3768a790eea221a432ca81104e1bb453c877529aa2a0441386ed14f21dd443288878fd210c47eb8a81104e4bc44f7486589062a0453c88270f221f744c2888710ca299a443c9851266261c9e58483150229e49cd87750f221eec4bb83d314112196320804900961a2433186650de2094c5128ab513fa10e49d9485b8de2198a413c9c1283229d415e8483150229e43ba80450092012c37d86df104e0c04b618349086231f44c389490e521a443318a66904f14bc5408a790dea299cbd18a488feb1e746ad478d8ace28b23a9c3eb14111cc693384f124d919d62fa95168ccf138ca564567870a159a32ac7070e7918f631f8ffa8c670b748f8461b8dbe1fb22e4c4f103e916ce30986291015120e2418a89134e1e946ab45ad8f1253a22c2c18322b11526072917b2979120e2418a788a63126c9ae4483890614bc51682131411120e241852f810e020c042808126b5120e5408a890a5e071cab082c50e3a1154c26842f0eba1104241452f95121154162842b033614ba241c8190efe17c42418603149e6164530452f94aa2982241c04900961b6c3338c1a882710f44a643f38dda59f21aac09901e6077c41342f98f06519213bc2bd06e507ce24292e8834b1b7c9ce41a380b6015c36b86cb068d06264d785f7136902fe07e82db2476221c44088d910865bac00a80be825f0434097416383660e34b92412f89aa146c2aa40a7abee028eade96ec80db1b9cb18405f80be4aa428192a280bf142c28392a0803b000400e805f03a23daa02fc01d03aa00740e2801d000201a4002847b0ed61db4323864d027e00a402f8f491e52047c07b8f9d2a7650bc7cc96951f3607647d2839f028e56f4b70405f83a20072014c0450c9a192c097401d803a00a431380ff00023ebc31b908a8053007407f80010ec21dac01485b30b6217f40b083551f5d00a600080290c5e18b47de40298052007407980ff00021b1c3678faf1eee3cf4841821b0c324214293806d01e2058ca378f908053007407980ff000201b400286490c9600a425d8faf1eee3cf484190870a4a42142c0821b02c63e440538f5f0ada216a00ec0011e02007478b805f1e3203e477c821b0145017e31a805e8147028c0008f0100da062431b8f208313001423d8f1d1dfa1d843b58f1b0b62160478f81631dfe029c095885a82c716040028647024e17245cc848516d5028e00086191e01017e01484d52d1d007677e801d00be162c77d811f000a11a40008f0108f606942808f190c6a04acaea405f80023c0430c8f1c803b00040e68f00800301b400280fb01ea1e3400096b91df2073c78f8f0501463c5c234866d003a3bf402f8eff024e058c25095f12d25058e0518f170b16160c78e861b1e35017e00280a31e2e11a405381f31df63c742c5867512d9007607d80010f1a5ae478f80f51df2073c78280a31e2e19b402f80572c92007202fc0050c8e1924024816315bd007600080fb0f1a03d477c81cf1e0a5ae478f80a31e2e19b402b80050ec21dac368876d0c8e192477f801d008e062402f8f11085a35c42068f13066607dcae892430b5a4f9c1528baf02c7194c781405f800203ec3c680f51df2073c78296b91e3e028c78b866d000a191c32496831e06194c703401d81f6000477f878d01ea3be40e78f052d723c7c0518f170cda03c400287610d8e1b443b686470c926064b418f030ca600744b98f13085e35c45d781f910260fcc6a5401d800203ec3c680f51df2073c7828f03044a0014b5c8f1f0ca63bec09080a31e2e19b4234805f00da010c3238649012e00744128baf11ca21c40fc96d70942068c2f98f1c80031e3408186470c9a0114a9d8001090607647e880a5208207147c8816301ba3d7c1cf934882c700042418057008a02943199380824b16040ad40018f1a50bc07a800102c6049479c80050f1a3d0c32686472a763cac329806d00d61d8432487591e5a19b413b82f91dbe1a7c3e689430e624c5476482cf24750be6154864d0c8e54ec3b687590f623d1439889452b1d09de79f8f430ec2191c32487590fa63cc43db8ede82c703d400081251e7200143c68f430c9a191ca9d8f2b0ca60114078864909ba058c793942f1e5a19b457092db1e620f5c6a5416389ba058c00280f50002049479c84690f1a3d0c32686472a763cac329804500da03c43b0864900b2063c96d80951e620a84796866d1cf207fc2aa861b0b22238c7a080c30bf212820ffc22500da01ac4488885124a09d4b7083eb0d3d058e00081250d8e1b3c298861b008a0004326878d0c8e54ec07a8f2b024a07fc02c84fd1e7200147a1865300da03c43b687591e7e058c13b8f2d0542279404a8f31031214bc7924277800a11a432996d711ba4c5446896e109160e3c2b6934f1e49058e02280010c9a1e34323953b01ea3cac09281ff05f213f479c80051e86194c368876d0c9215240b189e5128a3cb479a842d2dae19b446e8d71262a5b84219923a82c703d40008f3f000a1e347a1864d0c8e54ec79586530eda1d64798852f02c507fe27e80f51e7200143c68f430ca6082c3b0876b0c8e19243268f2704ee01fc26e8f3f0b66) (ReplayFast.packedGroup 6 0x59d4baa40838de248d2025c01f00b24fda024c0f90a060352023c5a10b4e00dc25b40458efe51dc76d4023808613c426394a8803f021c00f83b513a628b40238023010602142024023809614bc1da8023010a09fc18680451512274c504837b089201241f393cd13cd012618683b513a6007c023ca091502012c0238049078210c46c39420808b0c34540804b0efa021c29783b5151229d48a68b87008a292440a845b0be21bcc4b489c114b6298421b9516861b021c5164281a8424f2496f404b803e094c024804b0cca299a043c78d003d02064c387ec80ef205c75b4045902a01da00fc01f1491009689e929f063648ca00fc7ef149e209c186885b003e14d453a401f8102216c1da8085004a0db404387ef0aaa007c07589ef008a0c641a5897505b60a0485243198dde0abc040885b076a0214012836d0e16138404387ef0aaa27bc0238049201a454c8f7900907420e7c200978112b6261c39587e915ed0c36012885b138a0c344e34281876a011c0228023009242bc85d90c7073a0c44a094025929a27bc42d850f15ee1e0418c8865088e0a0401285ff158657ac56940258102021c42d87ef0aaa253400f83b501d60114012804b114212d402f84f1214e14048514281888e25343f7885b076a008c0128085010e141c281831b1372181c4508281096a489a432c50f10b62bdc37589ef2e0228ec04083b510b602141b888648633216c28789ef0102021c3f78555003e0ed40758083008e02144ba831921d60e741fe91188633143c42d8af70dd627bc3c087db0102021c3f785551372269c18a8319139a619c4bf87e6939b216c1da8081010a0dc480449a790b62bdc375894d13de5c04c0a8a3a92eb216c57b86eb13de1e043ed870b0102021c3f78555129a007c1da80eb00923f3c88289b928be261c4bf971d18ee0c6451d845723fd143e540830d8dc227bc3ed87810fce14d4370870b09c20204043885b0fde15544a6801f076a03ac0118085130e25fc47889490e560c342878f3b092e619c7d8830b05024432186c5350dc20ed40118085061a0c44c33827f1fdd1fbe2978a89134e2a041da860f0fde27c438d89ef0dbe27344f0844714f21e944ba89d30dbe27dc51649e1876a2a1c4f08a2713ee28f24e6c9ef0f021f6c1da804900960dbcc1387550f1e1eac3d28ac715ae2bbc4f08a270aba1994320837704de2594572893b27091fbe54083b513a627c450289cd06920d2c36f89ef0ef6011402489c105fa1fbc21886f50fd2299c4c2869112665be45044a0593e227bc1da8a8113a628b450489fd8dbe27de224970093e3216c53a49cd90b629d454089ef139a27c441387a50dbe111cb808a2d2cca269a4fac82b2c2927c654089ef076a29e44e98781076a008c042827f14120faca5389e7af2e29ba4e6c9ef10b60ed4024804b139a1d543d2866514ea274c5048a792c8e299a4e6c60913de2a043c087db10b65bd42f88a7514b62984504855d06ee1e8cc4949778ef6529a4bac71b076a183c1b789cd2e022812443c7a5102e511a42dc9ef0a5e2a240428083110e101c42d8a788fdf011402487ee90b7216c53389e7076a008c042897512ee29ba4bac3b513a6008c0428669050225d24f3c3b513a6008c04287ab050229bc4baca0907d625d242dc0490096216a4bbc27f280d221e540852f1512012ca258a671492205403b86f3010602040428087110e4d6a4bac26f23c925ce92490cb05be47d24afc2b718e525362978a88928b09bc5a3405f80be44848918501223d159e12992fa8a5f14bc54044ef8ace3c8a171c4390dd618fc124982125d24bc44c38673129613bc171473f8e1a5faa31ec4370e7d14be31e852e91231dfc2fb95428c7b18f4504488789062702413c3b513a518f631e879d0efe0ed44e98a6113de113c413486588825e42413c37731491e36129941e8c7b18f4129879d0efe0ed4023804913a628b4227983b25f6264421898388c7b0dec225879d0efe629453045ad86ee18f22b5c77f0dd651dc9934567905a6242241c4850ea5104e2ad964c876b0ed42b58567082650642978483141229d45168a81190220b4a558a488acf0ed42b5852f0906270450485ad1502159c350c79d0d4116b63bf8a808ad70ed4024804b13de16b42b58a670f1219922b5ca811382092431f852f090610e48f38987130a25fc49a88a725d228241d3c7870fba1e741bb883d0ad60e9a2d6c9ef076a16b4533878d149116b6024804b0b591e36a0c8a75150218fc297878709061f746a894ab142e293c4c2868314de26345048a5b0f3a55123a9d2f127f24ba22b3d2151459100e3d387cc876b14bc2018a81104e120c53c87530ace28141599475130e283c49a863f0fba0ed4a3d98c7143228844c68a108acf1d4c20188271502159c4f382490e8a283a3a9c48314f2107c3c68a8114f2120c3c884030c7e1f7441389ef0cc74bc421c83eb06ee60aa201c82709062a0453c87750f221f74041804b010a221c4c289331122100c3318aad143e27dc1f58439129a1ef2331c891110e25fc96c8985126622b44328483150229e43ba80490096199433187550eb61af4378894513de221c4c2893309062a0453c87750f22257c3a987bc92bf2a044138439010a020c4488403110e26142418a790eea1e443ee804b1412253645383eb06ee))) (q (ReplayFast.packedGroup 6 0x3f367e68fcf05360a3490c4fcf9f9a483414892369f9b0a3c14e829924213f2eaf287ee9f6f060cbd44fad831e306a7d4c29d2fed3b2e2c196cd2be2128a589c2a104fd0b2e165803a87df2cbc2278b1287c30fbc1f0817b0f790066320868912e1004e188801280234fac2b6801100323b2a068c50b01a13e6687284f1255d3e3e88b850324a53e3689d85070a0244b2544d0a90a06437a007c4c7001d25ce4b9944915113e166b88f8184de28927bec55d290e62027bdc5d5271d2eb6301971e902b20545d6463d856618f24ccc2b3086e2662068c0f301a13de62609726846708cc12e4f77830206140c391449eeb2d5c5b285f516b13dce28195c110a2127a7b7c03f2d513da60c28fda9ebf047cb494f5b8fb661527a9c7192eb93d462fa9326850708e41414c9386f20dec6494f438f3a1e643cd8d389e7f042c04a4f319e6242bc08190aa9e6303fc07d914699b711347984a7b94f6614c24a4c638dfe1bf437c8c628c671e0c3c38cda85b3435431982d905be4322319c63321792f7e2fb8b7897a32f442258bde9e7b0b7c79dc65317d93b7e2c08ede9e6f468c8d8872523652f2e1cf8bca9e63112c6134f2fa3a642e4ada91029e5b1b1435e964e87bf1e741ef4c9799ce0ddc64b4cf5993a0ddc6774c9f99ea0ddc64f4337866e50c436c4bfd8f0210d45fe4f2ba3f2497c1ce915e9e530e1c12f4f2785324efa2bdc08907f910a63ca893d126654f4337857b0f7106ce1c681b308513c761f587970f793c6624294632ab93c5e3ef97468a571d74ab442198a561ce2104c205041208640b64f15afae2bc277ec7010df6546a77cc09b03413bde15482a705f93bd601e80fd27793b7e0bd85cf27e6038a768c6b10d5a61a2193c3271846112c61a4ecbae8a13c4af64ec99b860d2c6214ec18c8e1e243b848abaa8e5282447c29d2989004e14688ab109a033c0088013111d3ab62ce81e72e450496093812481ab141c06a4e9f8406568c1004751854a0f0a20cc75108313a5e3d3873f092e1f342dc858e9d171c0497343958c7e0e7c1ca976f0cb53a260c396e89ccf138cb33945e83bf5ccc04c81de8a9f153cb4540a981520322726c2a1280d36be21e95a105820e14a9a86f504b65e0a6cfc34b2ec529fe3ef97a0948f29fc5238a5e9b0f1ea42ea9522948f291c50c8a529abb482c901866d23d531ce3bf8c73297e62426adc4d90aa9353e15383fc9a9700f402184e30dc24c1c6394ce18aa60d9c39d4cdf8de6337640d940899af524499b838d15653356223954099234d0cba74c7787ce1f52540c44f150131ce2ad97c494331dfc2ad97c5120623ac01e80430dd6555a477c3151431220eb59839f11062164011450d851a0f5c1cd960283571e7c24d87030be613942ae88ef0a19007e00f81aa81bb007c06e4c67803e5f4260dc01f26592eb600f98989747007ca964b99803e5e4a57bc01f30112bd600f943c95df007cba64ae5803e413a56fc01f175925ee00f897a8713007c1c44ad7803e4b6a569c01f1ea52b1e00f92769587007ca944abb803e50e255ac01f27e11d7e00f875e9567007c9cf4aad803e4e02554c01f266100ee00f803a812b007c04a4a558e122952540c26f15012a2686b82db23f92a1e05984ea92e35be44f089708cc31f8c330438b803e1da41c6838b058254b2540cb472706530a1a1d4f90fa90876388854b0c0216dc9d480e50dae0d0c1a393ff06c20d8c2539311043a05941034a79aa3a2f8a53ac01f09ba4f42537c7db210122d602a88b494cf1f7c8e2465f8cbe3942171c7db05c51a5e020869694c31b9cbfa4a5b8d565c6a2f2c0350bc929563cd9378949f17fc9974a498fbe588251ec7812a6d28ee3bf985894731dfcaa14a098efa28222dbc60b0b6d28b6365867a94571e0c98242558dce0952513c6e71d9528963ba97ee94431b9cbb6402382ea008a50fc1212d7d03a608680e8816b13a405a404789ae011a03bc7a500ed286607a96d48ac31eb4ae644798ac211e250ac6fb18cd284612994f09307094c4c143c384a60f0a1e4c25307910f1612983c4941f094ca514269898a09a2504c7db2a0d28163bf98a493e3094cb9049ef8fb65c724f3c6f1308d27863bd962c93a71f7cbd749cd99ae00124e3c6e12f6d02f67f496e28047047c0a3400f89e2003c42180bd0012005401148b5820622d2287c4f10a1d03460ba811f0b160344b5849c596c627065a0843716091fee3fd945e922b007c36889148a571af4361852a937346342819190934f017402b91db21fe140c8eb4981a64e58cc9ee4975886e2d8a4a6d7f316c1197e00f871326261e9c7a396752672094c32f48b7844a029a1e3c253078d21962ce94fa8b5306340b4816f0b52583242dc0051e2613c482e484f85ba070a413c58b1865127607a88b6815b05fc07d80ad2689034642788e101a2005424e47ef88d212fc245451b807a03fc41a40e98a3603a23dfc0fb0206438a340c0e50e3e114ca5245b7803e1c7c3d784b10d023eb4753827d273e50ec0b385b68f1b1dd43bf8e968ccb1dd43c089808a5f17e45cb450f81f65cfa1dac4c7099e4a921d0c8ad0f2e0facc4b83de86db094c59242e18dc60abc1a582e0863306343df825307f90c360f69498858f0104ab140e382f6056a05ac2c701c602d2043c01f25b61f3a042c7192eba) (q (ReplayFast.packedGroup 6 0x42b483c83b5162a07dc8608b271f1a2d1481dc17d030645725a2c3b5041e21ec439887510f23f943ec918520e213c416390be964f40ec8a54b159c9608048428f3f05124efc419919f002e42e24a3c6290c264f0c069862b0f1225543e4946d2992251c0ed862720b2454c8af8f37162a45a40be81210a13026cb4e820f059e21cc2848444962b3cdc8a990a12d3a5714167853509e2404c5bf8b7d0d06493a4a3c62901a618ac3e4807703b6189c222915322be3cdc167969d02fa42848b440d38c2618a4a3586bd29924f0c87c9521088e51b43d287210c56076c523862701a646d41b5916f216e53ec8b3844101e23fb48dc9333128e3e348629169259e05f483e90da928f2d9c58a8b27168a43245c240d38c56189c82c86290c26532452385db03b651ac35e93c321f251b43d291bb2372454c8af8f3701a653ec4a382cf202645541fe94f902fa0a248429074928f5a74b12817d2285034ea3586cd0d7a01dc4a380d2a37718a43d287cea37350ac4aa51b58bb651b43d291b5021645ba8dad46b0d8e1e943f1960f040145be2ec916ea363464c91683d724d9407e8a9915f1f9a00f480f51afa2a63fb48ad91ad82fa41d28d3c9ad137e26d4a2789b0a27f419c89f519d9c065284706517b81ea03ec85450e187ae463a857cbc721c232ca83ad0af277e436c83a501f9fda419c8bd901f277d46468e5917107ae46ea8c2d1ad254e57048925181a0264efc0be91548a1310242845011a0224972537c77f14dd2c7637c86ff163945fe1cf920aa2f705dc0c19182a023484c3369252a00f40448034013a4ae48b49369193226603dc0bc8012a2f30bbcbe55173851e486a8b7c08700fa0dc2404c8090db1459e19993b4a2bf432c874872521c5456e8aa916d0e4a45a28accb770a6a2da28abc10b010d454e99491c0875b0eb4a60450d823e14328a8cc95194a320c1098cb0976f2d845db868916b93ca60f6954e85973ca41e241b3ace206cc1654f299e520f0229cc5391bd1401634483d8976f2edc5b0413f8eda1dac09f43d987b2378a5dbcb5516ae3c2c5b14bb197622edc802514592aa4514adb514f9e965a7a8a3c71d06e243fa85dc71b28ae42ea7f6c0511fd9436e85790db277d451626d975aa26b024c89a514180fe01ec2ee408d811a02242ee513f9f9a421441b50a3808600f48515135811e1772867d5df2ab2177243ec18f1fad0bd643e90ce85cf0bd41735123854a3cfa890cb5d0d062d6a141c2a10505447e35f86d10609446617482f70db1445698995dca20b1b0ca7f50ff8d7a619287ec457040d40de34886891c81392e81b8e4aa1f3135c25c4ee38c7e190477147778dba1ddcb2994aea01340245f950eb8a6a3712872c43917c543865e3843317e9427e641843917990bee17d909ea1bb31141a58be49bdf381c6f78dd1035637ea86dc4cb098a4a82850c17d0306428286ac17d0306455a863d26b240a0e748b350c5a3b643f428591d4a187430c8a350c180aa014c027910aa16f0bb41b550ad807e010c01e90aca14b5d7cae990a4a0b3416485b5075a57212fc9554fed80aa3fb2725d075227e05e48a2486790ce392c70550bb896e621a858d0c702ee060c8bc87252301428e85190c490fb42c485d887d21c141660809058a16f416408280fd216d404e588834b16093f0629484d721813c2600282fd1e1240048098f3d1f812ede5d8853519f2376465189fd1acd2ec66218dc719ee35944fe8ca0975f2edc5d88689175d0ed626083b4976f1a445db50c98dc25c02863c177030645fa09fc13f1559219e34896a2829f040c0288177029e219a7f5c107014a3facad950c3a372471c8ce88b7236908e611c803aa1831c6c85ec52d216b14a427384b6a167040c26793bea15f040c107887710f220dc45a83b4a10b014484250aba34e4a048c288272509429e080810324a940460809010a00f401c808503782fa40da803c105200d428e86e872521b541a68519068a14b19343b850a3898e133c92750a1a29e1c948ad509980a64c8a43ec18321b642cc860923b024e0f5cafe887ca10b01540299172a103016c1508094a0fb0a5c14891e8a0f703fc07991328b0b3ddc2c2507981fe040c85c501f8206407a83ac17f02fa05d48b7415fa1c6057c8995071a1d25b1c959506fad8e02ec04c91249e7f015c79f506dae2e0322835c05b012941a692a84cb2499419e83392cf098a4aea833c4cf09824b1282ec2a505520f0282cd05901f6040c8635059a16a03fc8df504f95664c0a824d049209e03fc07c90a0a09f42dc07990fca09303ec08180f5214940ee01f80652076440c8f191dd2396213407c817f1f5140ee8cf910323ba57048ec5037830605dc8a0502988b2081a811c25f078d408602b81070129407e07a9132a023549c87c91148227136408942238442088c04a500d9e862002805d1172382455424e91a29fb761ec5ad411382263f6a804c34b18a5270e4eb834b1385401e07b90fc9d933b245f1853517c93b26390834b1d92401629a8c449ff7017426980949feb0a0c98983c89fdf46bcb4091669fdb013c8774febb02603aa7f1ca730d1229f27edd717200922ce02a88b29faf04d40b6417183da05c27eac32718ad3f4e37a940094470f5c5114fd18896113461543af84a60ebc3b8465d8cba12527e7c2ef2f0d) (ReplayFast.packedGroup 6 0x45d21b8c39d24110d76bce8658835740dc0d5435b9d0a0d6c2fb85f51cd50d6e73a85f91d750bee32586490d9e1b1cc2442f386ba0d6c04a4259820603d489742399ca20a1c1c383c2837736fc3418dc0821b0964abd40af80ba5c342568238800f18a43098007278618ac05781c10326177426d94c927721d5438d94570d864be4274821f091a3f04046971f2cf204340738baf06660bca086c0af03aa18a43098007278618ac0c985dd09b6087c2468721226a06ec851905902190bce8f1925d25aa466c8d992c50202209a0d5ccd91c89001e3148613015e001c0c9848d0e4253240d581bb08e243e42dc83b88377579c86741ab815e075400386130c5202bc0c9862b2992123487c91350bba136c8519059176e04368a994c92bce0a14b3c9085080a42c47e6907481a7137406940078c2618a439080af021a001c0d581bf05e506ae3148613021a001c057872128d61b1c3f181d70d9a1af4a36836b060a06ac19c9584835751ac3d281d703821b342b387ce800f02bc0ea810d0c2618a4a3586cd0d7a02bc0eb8303015e184c31481d7038251ac36387e30f4a1b34a369013000e523c54b400799225d3c3ae8007085a2712086c6130c5251ac36686bd28da02bc0c987212cf204341b595df0382075c0ea81cd060a448c100410d815e070431486132cf251ac36387e30f4a07340eb81d521fe548422b946d299243e42dc862720b2454c79b810d067256148af821110ea1f644b995ae821b454c3e78253176206ac85790aa815f18a430994c905f602bcb8f94fb03ee0432057c6290c260bec2d5872106e2433c3148613015e0bec0dd85090c4e16aca75900706e23ca479b915b22a6291cc289680948f18a430982fb0b5602bca7594c921f2063c0dd816d006a0a1c8608a4686e318a430980af05f61e940c7816d0fc604dc09c8ec10b56189ca6490f90b7253ac1b84a47806e5dc4313915b200e454c7e6803f235916aeaf394fa8a13519ca7d887d30bd0dc64a383711b6d0bcea36811106d60bcc2d542fb948e0bec28443b9928e0ee2523c6270c52184c9e180af0f4a3faca6490f905f64f0c5a989479f1a531c89d45ab8f4a51b4a35916f0d9a159e3ae842d152d148607c8105222d0bee31486132bce02bca6487e30e4206ec2b3805729d60294ad281c52f4a4ee438d81d9302a04fc89a8627219e1d543b282852ec2456c8a991450b560f14725803f128e148417d886722a245fc94749479f9a421483a8867214d159e0dd8566802746c400945678c2602bc0e2820083770744057c1bb015e1426314861329922eda238d16728ce4ed219bc33725fd0ee65c28b8325862dfa1dac0fd01fe495a0ddc6290c265324af380af226a0a1439090cf04365d841da81db10fa189c725915f20b2454c1078877037600f472586290c26532487c913e876b18a430995e7015e1c84867821b0c4e457c8ad905922a6071c0be8f37024207c6b40838f0a1106eeb8f81f11f8104363138fc081a704342aa40d188ae3adc40887652a9102be3d280d304a6184c314946b0d8e1f8c593894703762a5c3668385085a04f42b3898307f21af41da80af247e00e42b240af928e184c314946b0d7a1f8c3d286c701a60ed4a008253164e06ec54b86cd070a10b40cd946d278602bc2b3823d168a532487c87210606577ca4480d086e337646e88dcb07023732068c0d11f1a45645b38b7b14422df20ddc6270fc61e94309862928d61af436380d3128e0ed410d94010e4251b41b8836b2a424f0c59383f9071e41648a9915f22b605f4b408f370376046c55a820f005621d412f89732b9d0ed626d847112aa0ee491a43718c2618a4a9084570f4a51ac36380d304a62d14a6493c321f22c9ca36894729f242141fc81990d7a1b343f1872106060c148a3825b2bbe522479f83b901e204544aa82010aae291c0cd837101a3419c8c990e322d24aec96680d122650dc66318e470a6a0dc495984f121d10dc61b883b520ea1a2c34a8e789c8f391c6b28dbf188636f431f82b72b5a3c5a6b5c61d1ae12d163f1818f2c1d2c9e06981d308861c84314861328da0dac1c781c70c4e41648a98f372d02456a4a3c6290f4a034c12987ce85eb438491441e18a023de20ddc1f128fd034e39086130c525484a36946b0d7a1b3406982f503c206ec7949559291a392c1b594c9278643e43d291b9059e227c313904903360dc410b88750fb2251a58ac4e30089251e0af8f8d22b22d9c5bd944f1709078639086290c264f0c313952101a60bd444f8f2928d61af4a3687a508ae0784aac836b209252341678e4b23720dc410b88750fb2251a0d5cd711ace35ac0d58d6c928f2ec40af4371a3ba3cbc8f041bb822a0dc41b581bb2bc50bd617a86130c5254840698f29033651ac36686bd29924f0c87c946d0f4a071c18191b9215a251ca3f8fed0c4e41648a9811b2026469c8348ab5051246024a3c7a52a4251ac35e91b928da53240f885db0c4e416485691af05120ff4142901e876b05f40bb914285eb06f4069c6130c5253249e190f928da548406987890f92255431589470bb2176c0ed872106d6110485b845b0e420dac1679489215a532498783b521860bd40fb904921822c5483e90d520e92c568638fee85eb430c8568e4b0402421417a8f3f01f60a2483a43b5a61e1c841b582cf2912)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41de5928b6107d62cb20dac4bf099241da0d9c1b3036a00ea8d7c7912c761ef2459c291116535663cb8d58a35b346cbb9516fa2de32828d3c44f188d104ebb9913f22d2104c8a350319c3e32cc1f58d0887eb427481883f4a33f1b14a0a4287a6a60a1a8b9c29d22e5466ebd58286a18b16c48cb876f1585346e3c88d1a9e771e443ce90c485b34a2c8fd927d05b23cea6acc7931ab140268048e18a32f1d543ad85b0a323243c7eb518d8a0e56428a4cdcb1b7237ac6ef938d1bd13bf677e939b0f3256c2729cc231ca6314a862c7991aa9324e649913e9eef3aac2bd855480070144439887710be000c41b4c93a2d217dcbb9458599264312142c5851eee4522045c287050a00c404580eaa30b359c6eb97f319f145268e4817f030645228c0c14b30021324955517f994632d42fb8ca8a2ef342467f8cf90e86342a8bac1851cd93ae675c8bf6987f0a8c9a84c2f987e31b41098c2ea2e335d41f58ce4a2df37141f58cf6957b133455e51699d76375a7ebc4cd0b9d15ee045857a998f3f5cc2045318f3e14c2646ccc71ae2084c6464839869620e28b3d1231c4525de4bb8c4a9e3b1dec78e515fab3237fa8acc6f10e65263e4c793d3276d455e13390a686bb1b741ae45ef8aba17ba8a5c55d0ab637728a3cca51bce0fac67d51459b9e14d46de4b27964e310a75ccbcd089e2f0a739c34b188d39a673985f70bea39a2739ce730bf23ae28a1d1430bee17d46e65143b16a373a4bbd13f195237fc67f8e0112ee37f2593cdc9089e33da257c4af1a12385470f8bf518aa1a2459347058c821c1453f513f995233fc1f58e00a277066c7334ebf8f4616b2637cebf18de4e8469a4d158dfa1a2468a512fad5a5aac153804a8e93113c15784e50fbe44bc3a4874d25c262ca897c4e50fbe5034b26891f0e8e4dda891cc55089e342288cc775312143ee37d82c2969337745a48df499d733fc6ef82131c0125461a58c48864b365c6c58c3919d60c944a850e18f3e126c2f998811efa247c2de93cb188225146794fd7905e265ca4d4c019802107c5e747778d221dda449c63f11250b0e3cd85f528f109f6161827c8fa3094c3e84207840e3f5c102427b84f65d7286dce2f0426344249cc9391b7129eebb58a7aa1ab1dd43dc50cf8efe1a823e8c97d0fa119c63bf87751b3119be3c985498df21a24338866f04ce125c2a450c99226173a863c79b0f3e385a861c44b19fd22fe6c988be8a7314e470f50c19b3230e467590bf8eea1fea85bc79130750c961378324a16311ec7e950afafba3a3a12dc25b2af539763bf878119492a1e3be8e5c883711cc54343a186ee0e8220cc41908352c9ec3c9741164d10a6be183cf085142aeba08726a14f1c5cbae50a38eca1f42850c4e526c66202846d289230e1604946508998ee172a83ed1e727c61fa27adc7811eb51f4e3d387890fa541e616298a693171c4c1af96288d934f3c4c5861a8a4f1b243698526a0eb00e4b9650718d861b2c39950698d921b4c29645158a2a632a704d17b01e6440a173c2e70e5e0cac1b4437f90ce38241bf8e18a06f0a9c12e501f8eda61dc1e44f179e2e37a2803cb0516c610e45924fef8eb21d843e94fed89b25d6a7f5c32716c93f5636286cd0e6d051e0c081469f1b3f3c1778031258d02a60889119015133d65928b63086a2d025f0cbe119e9283e3488a0e9ef3049cb66447f971211fc5ce4f739e861ff2662c77f0efa1e046624d9f8dda367a13ec27d0681046e063811a84f30b0c13c4f2f8f22586c3dd45ef8df661bc2f74f2997ce2fb42428be29e2f2f9c21b8d68979310544b3497d87f625f25e0c7090ccd1cf6383877d0e792d3e5048e0e967f2f045a78b3f04262e525a5cb4b1c31253670c8d0507d632ba246cb2d129a2d0216dc39d05b62f2215ac2b509193c3636386bf0e652d2e5a58de4929f06644a74f03a31e466c33691769dff137439d427984f20d02462c4f111893aee67c83eb19453ade6f28e09090a370a3ffd54b25ea1ac44c887fe9d0b015c02e852888470e342118ba29ceb138c9864e6b86c20d8c04a4e4786ca0d9c04a4da78896341264ed1e70dca29244c3497d87f202523a1c7430fd625fc48c92d912f92f861bd837919152dbe6c08be11b4e120c64e4a398ad62d9c5b786e5147139168f3882d1d15367e3728bec916f3c3477f8efb1e0622dc78243ad854a0eb2056d0e3211242348ee916924da02b49034cd980ae455a64fc75d04a65f62649c5070a0243ea19ac6df26f6186a195c32b066a1b6241cc6df1072186a0b3c05902ce07dc55d4c9189823dca626c32730fe3f525dbc09f01792ec623484bf09412e16559979e96ff452c8e59171236e46441ce956c89131a542444b7d824e5a4a1c5c76d0715003e07f800e817b040c05e465982fa196211cd4f90471034630380d08b0b05f42c24b459926327a2a7c7110a9d035607c80d4824b06140924b278dc6367a32fc05b0cbd14be2fb852e8bcb10fc2f2424d8516093257bc81b2de524563b6891488f3139c23c4a478dce3132424c6ff2f351f0601a8af68d9f1de43e044fb8dc213ea32cc0fb109116ae37c94d28b2f14a4246852d00ba25ea2b3c7ed0efe6182284c60d276112b626d801a86e345ac1b89270891b14a42cb84718d9e1b1c29643b98c1614a2001c0032d250e1e8c691970cda) (ReplayFast.packedGroup 6 0xdaca9c8444834f06ec7b08005116e0ec400081a703691ba61ab8029027e071cb418f611f4200144f2940f07fe0e3c37482179f5e085c78046e98002143c0298f4d2d023e0a007d68300521b1c3b686bf001e0f1c39983f4801f5a0c7b0800e893b3c142788ff086af071c09f8029000a1b1c32386bf0c921cdc75b837f2cb2424c7b2856d000a05348438f651e3e23147cb414d8052191c3248a1d029904fe0ec81d5038a04fc17fc76d0c8e1934a9d83c918ce0d5cad295a7093904fe0ec81d5038a319c3b6813f2b4a12741a095a702f60f1209fc029000a1b1c368876d0c8e1afc32480c505fe04fc3ac83c52d3e1cdc75b837f0dd241341cd8f648eb300a40c682a7080912760028fa5208a3d5c7c48f350ada1272287c005008600049df43578eda191c326953b079200a400280c5027e60148a7400f93ca001423d9687001d095e12b8356860300a4002847b0c8e1924c198301209a06ae0d58e42829b00a432386491d39003e002908b1e42053400743f3800a010c3b38fbc86af00a436386bf0e720d5cb468e18862710dc1f942db86260372014c0290c5e00a4315850e84c70f1413195a70eda0f14ac9800508f640047ab8fc71e2260cc16d901c8a1f00a43188029039a07447b34301800a3f1c329904c837706ec14e82911fbd06ee816828f1fed00a6014862903750beec5d850e83771d843ac87cf05f600a40dd87cb2d6e075488f88b085f700a431380290f960bec323864d03761db442d83c92a761d643b085d90c260c0242dc2fb10b600a2458c0050c8e414c84e8f211e7a3f6242dc19929192026ad3905285f700a431482fa8b6700143238f2885f700a431382fa84af05ec12b42fb86ae1d8436386bf0e7200a42ea86130b660bec7b680c28ecf05349df41bb837600a43b087590c521f3a374d0271ffa1c94816430199b20c02312c9e315e6257c514450f8eda0f1c00286472d3e450c8154301800a422c84d8f452b6a3c8212bc6d10d7e0c04002847b0c8e20220ddc0290c4e00a43e586c70d7e1ccc0dd800508f61d8432386490c961d642ea85d90c2616ccc0682fb0186426c734835713ca336412b8947315239e2243cf39039e18921d8cfaf042f3e2c00741bb800a11ec3b0876b0ece191c3ac82a70762429205fc0bf1f2906d600295af2d8e3e420bdc00508f61afc32682a7247d059e0008faf020a3e7206ec0050c8e2a445558485157d02fe00290912d5e3d8a014c0290ec21d6431687cc816b06d400240299fde00a40e086e900525adc10b911f0f621b443b686490c9a10b40dd881b102e185c061829507f20544b3d80bf02f602d205fc6d10eda10b488f80050c8e016406e9679293a2aec0b398ad2e620c9c78490651e263f2442d80bf1fcd02d6a0780c30ec21dac324864b003a16c47ae850f0626017425d8abb155a13f405a95a31ed60c9c42d42958da21db4216934f2b4e05ec14a41bb842e00a4b5b86490c9a18ecb3d81bb02f63d740a6801d1f420fee002804310664efc3ec8faf1efe5dd47804295800a11ec7d298331e2257147c4421783aa00a20ddceb32cf105367ec828b1ff100a63748fa1000a010c23d87610ed61d9c32386490c9a1d647b080291e623f74a1988170186053411e82a7214a0e3c1fd967b1e36014c0ed861715a616c40dd821700ba007c22f826b277e1d5c1488fda84d7001423d90632d4e605a10bc76b0ec216c402987b1000a010c32483131be2563473797f1052209acab68f6483771dac3b085b1035a319c02b805d1d0a0a541898a9a829b50cc40b80c30dd206ec7d08f311ec21ec43b683c9223e076c30b95a71f4206b4633804d00b601747428189281e121c848412b90aa001423d95cf025605320ddcfa10f62001482290411e2200447ab4029838a50cc40b881b000a1ba47d087b10da21db42168f4100520f240dd8fb31e925abc7bf41bb9ec2001402186470c92000410b969f1d6e279443b9575116220dc0dd8a57090a29a21a0c76d07921b4435f82ff2b4d00a6363876b0da21db432386490c9a54ecb3d8f5906820cfca6f80289f2728bc4f9843515093d0600290451eae5abc7c4450f9f420014021850e8dd3075c7c9417b8dd205ea25ecf41097a3eca7c9cf931fdd405e7d0800500864efa7eecfa10f6200147d98faf1fba3d2279cc055009e3ce2287d7f10a1e3eca7d0c005098e13248414f59818611741938f589f27001423d96bb1ec21ec402181d91f425a0c79889e5281e3c6c0298f931f663e2c9a64f619ec25b22798c7b1000a00047988fb31f5e3f760088f009f430764002847b2d761ec402186490c9a4164b3d8fdd1e36014c7c98fb31e923e2c7d04f938c921934b3d8f1b00a600140218f61277d3c6e3d880051e0a3fcc7f880111e99143e002804310665fc43ec90831f26143c78d4fa183024d327b3c005212e13243d88005212e422c7b380111e413e2e002847b2d093d663d8800520c23d64b578f8a9e83061c0c28fa0852b0a542978f409edb39a484d4f6ba81e3d747b6417b9f6605ec7b54f6d803a001423d96bb00865d5c841958b23013d7602980511ed9121e002804300ea245c9a6856d1ec6121c7ae4a6b94d629f43428a72901362a480b8bec85a3581caf295ee850f0b446eb42378d8a08dc14344258fca10944044261a1fe0bf4882936904c1)) (q (ReplayFast.packedGroup 6 0x17dc31d854b16ed1db61768d708ed72e0c2f98b9c8ecf2d74596826f16211d8667f826f18951d6615686628ea729845f6452f9a4e39846c890cf181110962978b7a8003000421240a9800202a2173c00105cd0ebe00083ae88470004211432b80020caa19bc001066d1d260008cd68633000418c45a9800216a2172c00105c9198600086608e6b00045d146e980024eb236cc0010f811b4600098308d8f0004b8746bf8002260a28bc0010a2d04f6000813c8a3f000428f43bb80020eea19cc00106711abe000966e8b4b00042d2469980025832348c00125fd165600085948d0f000499b466380021b6232bc0010ee119363d487d08c972d449c68b528c931bb43758c028c8f17d45ef463d8f26345230dc5f7198d17be32b8ba889771a441e88d6e879f24cc36f877f0df25df451292c32f861a24a9e828d00a6170c39383cf097516ce6e68dd31baa33e41768dd68b632e245c88b8f16660bb45c64585850e33e228acde719f60bb46f144dd8a1e4bf426e450f9bd261046ec44dd9bb234243ce87f887bf09bc63b83de897b379c6eb8d1b296512ee0828e88893b20b4bd644939bf639146fe448796ee2c245998b170e0e1bb43a443a79ce2330c6908c070c7e09241d3875288e311a425044618efe5352214d6df1bd90fee2f8945c87ef261cc4843f5af82150a1f9c6c50d9a1cca1f0c71b114261349b386d7310d0ec638998c4875b312c2278cfe872b1d94a1441b980021bcc99b8a2d037200e401884ea87172c8458d945d16310d6e21a92ec86af36fc9c68dd08683387c68497f31aed0c36193830c86532c9c625938d188906ceb3881b2861b4e6cc1d8c4e839f073c5aa4301973e17d45d542ff9d1640343848c7485b74b0c2be82da852b1dd4c4889851266261c4a486df258628942d5977d2f86014c146853d05290bee27186df0fb662447339505130d0bb63ba9891130a24cc3ed86f90d1210a451242db8f2609ea14ac187157909f630d897f25b24edcb6f879d1a22263c69a427b8df261ca135d79516ad098e5b88b6b2f2a2da212bc7af2e7a2bbcc50423792a22fa210bcf23273659a46aa41df969a112c59d41cf96c216f45ab41bb8eba428a006c4c7001906e6589919a836b17c42c241ab8bea17ba0d3c5150a5106467428b8482f70ca411b4167816e3822079c0f303bd0586379838a82a31e446ac414d8e3209f209fc71904f504ae17683ac81bb1e0c52340c38baa58d2060c79707c102fe3c28394816b1f6c33140afb07e1abc76840a785321a1a014c765015d007e2618eca803b17cc7be40118dda18f2007c7831e31003627880ff2e8a23042a240018002017402c80290ec21dac00693d922820b6a006c0290002017402c86470c2e184c30a8f0d0372003406e83f7100a2734574400d837200a402e80590c8e19245628ae315da5b441fb40058232137456b4001800a000400881190d8e18b43b086151016189c01486bf001a1544a04988d0f8e5a340074005800218b435f801d0c4e1854008800528121f1c36387611016030c31780a703b6007c17d8c670186069c63c84611fd609aa053c001003a189c008862f038a0bfa00ec0112d06000431686c7000a189c30a86bf28121f1c0b0855102321d84405862f0052071c00e968d06b602fa00ec487016a3d8415489e5009600741f940118d8e000431686bf0e6a18b4006400f86b6426a002c6270c5a04aa000c00f0d8e00043148029000a191c35f86490e6642748458f21139a13c40d5400f83aa000431486c70d7e076400786470c9a54ec3b683c90e6600a44a783f4801f000431486bf0d8e57d4006c0290c92191c1bf909c80031db4000863103a607340e8822118ce003400783c52b262022007c0292ecd003636886bf0606095a000c00f001a07040eb813f1f42001400884bd014e0b3cac981511576073c0dd80011f5e3c047cd80ff09e24262000c13f001a075c0e0800f0022029c25e8fa10001029e3b6987707860a52000c001000a564c0a88abb039e06ec1fd8053093a292a008c02903225d9a007c00d03ae04fc36886bf0606059c0e08fa100521b1c32386490c9a1cdc007823d2d6e097c25e828907f60dfc534987b1505003e35f86c70e6e1b4418180290c8e192478483010b660dfc16e8f1e801b04fc0068c67001e001423d876d00220f14c5d95932b4e3d2c82298331eae15b465b4011827e003463381db003e003c7b08fa1000a053430b817b034e0b3cac98c79014e0e3cc0f91a11f5e3ecc7808f491f163ee482496b500223dbc34c80c0834f00a480f83fe814f0004167959318f20e3c8d080a72e5505ee7b08029000a11ec3b086c70ed61924325881d10260c3444f801d0b6211c425d8fab2e5605ec80f92d682f70b3cac9838f014d053636386bf0e6604ae002847b2d0e053484e40a78256029c77d80991e49029e3ec812b01763bea007c6d10d7e0c0c3b686470c9a098c36886bf06061b1c39b817b06820c02006c3572d06071c7b0813f000a1db4324864d001e185c37483c7034e0034222891512c606ec0da80a7042d06d601480050c8e014c7fb8fdf1f7e2abc7f940a780023d8480b400d9ec23e8400282cf06be5ecc45b8493001a143c1d8400d80a600347ef8fbf1e9a029c7c141a7ad061db41e3864900521d84363864d103a204c4b181a7059e) (q (ReplayFast.packedGroup 6 0x6ec5ff8e270af63aac2aa863b1ef617c4a7e962b0bcd159e0d682bf07f7370c3bf83f198a21fec68242bf9a6238cc6368e290cce1fec746878115ea332210bc085042e0afc1f897732b3e0fec3bf989112fe4b6440491ad230a513c9b8860501ca066c223820487f7159c1fd43f1881206b4a7997ed2fd2075c0ec83ff050a0b4cbb9959f22d10b4e8ae91a521a24f048e542bf842e0c24a1380850f620afc1f885c70efe62444bf92d905a61a4667b8c811ac90b4e3bf9891130e252447588bd0df61b7c271898f289e17c431d85332f9e333cc64872b0136120414d80fd2ca20b4c4a5909522ea3eea2e3cdb92b3e1bec4c786670be218ec67d8d691b96377422594950a8e1ea480187d11cb90fc60428217057e509c6f58dc929ce17c431d85330efe62444c388eb199e121423d89850ab60c246858d791c1e0dec1f8951113ca385a1f8c6df04a60fc46ed86fd0a6a0d542f994031bf10d562ad856b263a144421b835487e31814a4a8a2d0c750afe0d6826b94965c9210bd427010a09ac15f9773064e567c1f8877f117a6244801897f25b23c8c10b8d27131a34f21f8c89f07e2159e67d841f1bcd0afebb982bf0efe213c3bf989112fe4b644c3894911d631cc37d81ad0dbe263c2b385f11e4618ec223853327b654c41018ccf31921cac75c83ff269e120434d834b23be0a144ea96dc857f36e467d89830eea379a135c6df284e02143d8869108ba0afc19386fb25364744135877f117a24e4c4885f1130e18ec4a485330e56632408084d122e909ae193845d25360614acf86fb0f6236e41358667292a171c95f8913249621dc1a942bf9bd6372468586df057e315c6bc8a1513ee32d250aca150efe1b7c6ed8c4d1af214d41bd82b70626224c5fb8ae71c1d0afe3bf845d0dbe1814a4a863b0a8e315c6268d7906f60adc4fb82bf117232d40cd84310fa219344be820312431d94b3c83c48d231ec4a138085035a1a443bf89210ace213e67b8b272005159e3bf9891130e2524475897f130a31cc37d855b08121b7c271898f1cce0a3c2f8863b0a661cacbe78ccf319203f404d8481090a0a6c34f8941128624a443587d903424d0442781c3024201d41698567030a3eec53f49219b9229a40428691284e248462b94e70be218eca5a942729ce285436f8ddb196a14d42f98df9146615dc548c75d2805248650a84e3035a1b7c35a95a1055a0dac75194ab202a2482541d75d1c2d29a604286910c0a525431d8a2d0c0a18ec2999495257e1b7ca138c570dfe32d4519857714971d74523c7650f9928ce2718ea317ee0abc97888c5130e075c4758a7f199e403c2b68f4e945b151c50ec97d0fa91a466f591490c0a525431d85471b721bec333869119f639744c1c7fb188d1a463268ddc8b87190485043fb9b3628cc6cc8d7d07f61bec33382950aaf365c2db8d7087f7366cacf8d8a87e343046cd426b942a1b7c7328d8b1a3e317c66d8c8120060adc4ca874114fd02165ac808516c5094625894cb27ea14a436180890d2102165af808504a209ac3d688170c5a1f7c5aa855b0efe31ccc48898512fe24cc5b08b51165a26a410987971682155c1ff9077164a1eec4f083f10d3640948598f9e84d72d7c40b8b550efe62444c2890112662d841358b2d16ae084cba8814116820f9c83b82ed887e2842128c08516be09442e183fb16aa20243bf847f28b617c4a648b6107b20bb459643fb87f62d4436f944f29ce52ac0cd85f1130e5584a64863b11d6252458e85332f9e1cac39380b70692404c5d782c12fcd16c66fa85ab1be10fee5b48b890b622e441fd94c88a2b14546ee45c38b862d545a887a50d9e2a5a2e1c8870dbe2d542e18b6b16ce22562f98a3a8b87170c44a88870f872d743b38b5316ae2d1c9f797e284a317fc3d69455299218ec12884d5a7ea13543e19405306925466bf8d7b21c235c2367c5f129cd170ec1794e6864b0c946b845ad932220ac29e9890810b02145ac453d8efe377a11fc377211102165b2808516c62d445aa8b5f295625fc96c8b4119022cb2042cb6316ca08fca13881d16aa2d445af94ab12fe539c4c2944f03364e3437584e30efe156c14794ab12fe4b644c2877f29ba2d4c7ba8085131a2ce2147d2d90c821e649cd861d12ce111c15697bc810b1e74b3493a1164a111c58885ad2ace4b945ad808516b908b6a2f8985126624044c3894912fe1bac3448a25258654f4be185ab0c3a5df4367822d051e170c29e830b2915155e21f8556847f08fc5b2895116c5258e4b1932692a32d445aa8951117a52ac2f889870c7623ac2998ccf090a260c24648398dfe20e24f2cfd30109273638493e092c720bc4cb97ac847f2d445b2896316c617c431d85330bea138c37589cd16aa513ca55819b130e537447583ff20ee5f3c8e5926f01f630cc11f9183293a45724e6c6eb0a6617d42718b552956261c47584f5090a260e5ad80c316ad258e5b18b6512a3539c6f4898f171d253ea4194dc8aaf094c1c286bf1586155c89d49398df64f8248ac44f28f123169788439130e3ffc4a548c18a964ff245bc1cb219522c638082c2901320246b2489f9afa38d4bf98d0e90b730045ee482d984a204e614898d18591e2e629878b1c41202649c8dc4900b436c71b47cb990a084c65d47c796862cbc1098b708f83180c31d47718be2) (ReplayFast.packedGroup 6 0x318c27186df0fbe0f842ad877f07ca0fc415b970104f2224c24080c31a0112061bd8313117210c413e8bef195a444c70343f18efe156c27187df1846313c1bd86410f42248cc5b930887cb205c61a8ce51ae208fc64a825328050f866e58d6919f6311c6f1837b056e09bc3d097a7115e0f921eac3d510121b7c40b88872992318c6dd87df1aca310c6e08db7056e170a1eac6df0fbe138c1ea83e114320fc43d587151142111ca55944f1692261c4c2897f115a12040cf819d094e1bfc15b883110921d1c3a7834d069e12a4bf08a0a895319143219883103e16ec2df8828894f308c1098c52890352ac4c287150f561dfc61a8d7519ca0b5c208d7a307422f6c6b78ae722a10fc6271877f0ab61b7c3ef8b4907e210448028f0a8823314c6838e130dfe0adc1bd87a3205d0fc66ba876d19c90f866ee855d09c61b7c3ef8a531ad2295c67d8515188e379c1bd87a30f561c5437f8449056e1dd4c488e672c7a261c0cf819d0c861914c4188eb10922084c1685c1069a0d3c41943d5902e1e94443863b0f9a1f541298f76866b0dec147c2b704fb190435d42798fbe374c67c86410f420dec9b0423b8dbe181c0d6807708ae6054c0d80d1040a080c45095a50cca18b49a7989103b6261c21893cb129209e411d98270c121af436686f7085e1d742cd8ecd10ce0cd4764872684f333dc6218dc130f2371211dc665312225fc48c898708ae228436f8515047616cc29a97e30b6108ee271845711421f7c38d966507c261343aa82ad0d8a274c30e92f91c0d036606c8e0301b2386c13e80d9068203646e383d50ab6021406c827d051e388c3ab83211aee09e42db80e50c0a1ea437086fb0eae342470a879d06f619041f8862d190239d49d48eed132a264c5fa84e9092e4f2c5338ac7273208ec65943f19a120dec2718f7b07e214cc6598a6711d213d424280c31c190fc67bd94950aa90f5606c8de8851f09f406c834101b2371c06c827d1c4637a42ad8757051e0c8668497b51bb10a3e06c827d010a388c6f482790eae43ec3d8845d1aee0a3c3168c551a1243ec37084e30f3a0dec64083d5132a264c0ce819f318222b43a086430c8a417c7d3905b2fc2352c40f818523210a3e3d486010f62474494d8f7b292a06142a392bf2c6e492c9498101090239b213cc75704f109f606c8e0301b2386c04281ad01b2388c13e97e909b909f606c8dc7010a0364a138e231bd206b413e8c550ab6459c6848963274217dc4ca89931bb24f2c1478e1f30f26272147caf519661e1cab3989c84fb459c13cd0fb1bed036606c8dff01b2021413c8e050a7a62444bf92d91ada320467f42799c0a377c6de877f0df606b4a55898712fe23c496c82170c0209e422997252e5208142cd80cb092e373c8a297c884f30eb48018cfe842f1bec0d6821729e6114cb948431228609f210bc3ad18de1e6c9b7411b8be2181445d8e2c81b3021410b8617051e171c04282170c2e18b414780d906421dfcc48897f25b220741f883fb19ca1a441f883fb2b3e33e4a27819b07e20fec3bf989112fe4b644c386fb0dbe1c7c07293a92e523a7c776920f0dae13a4223974926e2069400887470f1e29fc20884a90b6e05942538ac717aa0bccc518279023641aa254c7b10efe62444c28901130e25244758c73117a156c37d8a1b280234dc24292ed14561a5427d8571030260021fdc77f312225fc96c959f20063204223869113f2359a1f8c77f312225fc98092d91232261c45e855b2b3e1b7c193893920064dc40d287470e963394b4485e3318220b2190ccfb0df635a44cc844b17ce400c3be8e5d15ce378209dc5b71a5d036604282170c2e18b41479427103a37246f5855b0efe52ac6bc8d0b130e26144bf837b2a2223ac4a489191c2e0c8409d8ddb0a6a35449d789c72fc65f3c707834908f637e405b95252eaa1f4c7a98fd301b212a44be9674827703942db920f1bf204ec3d19401169d0c866bc8d0b06f652ac4c386df18ae313415b89f730fa274c65a8bf704b7096c707428f835a20741478e1d057e0feca79855f2fd210c45ff88911ba90afe0d68e33057e4e34bf48e5e851f20740d694270642567c1f8855b0efe22f4c488985051e53cc22981632e4a5fb4bf4843118b60ca6c569427194645dc6e695670b362bbc6e9428f8efe22f42ad81ad312225fc4c2959f0dbe509c1948cf919fa33dc271828f1a390ca6c48897f25b2400c9d084470652312462d82050f52038456343f1ab3e06b41f897e91b950fc637d81ad188e33ec6dc87fb0cce397457a8ddc864320740d68dc909c637ac2ad877f2956342c4c2832108a6058cb9297e9315a0dd46ed95112bd6385c12b8df8864352ac4c3894911362614685877f035a315c37f83f1088e4f6ca9882051d462fdc65a80cb275e0abcab383211bb6455c70b43f198ae52ac4c3894911d61b7c1648cb507e2376c6a88e3d138e383c8588bf687e31dfc68594ab130a559c70b87a718ae1c5c4c682d71bf22fdc75f93651c1d0b2662b8d0b035a1ad41c2843f2b420ab436682c918e23a8c44c8a82842f085c1f885c79c3a379468285678f3a35cc1bd844b140915562a3864c87e3085c0428409035a38742aa8e192a120fc4a7997ed2fd210c40eb81d907fe1d0c1428ebb05a50fc61f88dc28aab06b42b394f32e4a157cbf697e90862)))) (q (q (ReplayFast.packedGroup 6 0x12046de8beb1896373c6fd84e1090631fc654899515ea530c6f643d59036512c1ea84d90aa60f92240c3ad090e38c46968c0f1cb631ac3ce84e10ff61d04971417b845a04fc0d6881b02f60f86525949082f708b409f881b11820f8424085330c2a154c2a884d507ca118c2ad84af07ca118c2ad81ad0dd614548a1817b263a15ac22380b70862600c295d857040514563d4864d0a2a17dc8bf8be50906374228ac6eb0ab64c742b580b70862615c862417ba28615542b58403127e10c43ae817b085913560d6846488c7118c3268de11b722f9c6e58c47194a1c1c171448187c208b409f881b1182509c31d8f7b07aa17c4231877f2b5a120496e94f3105e10c4a804481835a56b496e891f105e262424084471d72600c9788ca3183e31fc65544818ab614542aa856b0806590c218852a88c737744ac9641150d0f86116813f035a206c46094271bd60f842a9855107ca118c232c45329e65c9464f8a4688c714cc32483ee87ef1dfc2ad8bed181a121453085f311d223ac60b892b1202261c326955d0aea2f2c3f843ef9b922fdc62b8ddb1c1e0abc385889287c3206c31d85f1094e0f568ac873b0d9a48f43ea86b50af60f9209fc13f16b10e566c08cef0ff630f209fc13f045a206c2ef839507aa18ec2a585530aa2117c1f783e107ca14f45aa89c114710f862a885530a96206c1f083450c9a12a4201893f232e1f540c6973687df1b1ca1893de87c30f841f2d44b0106123c3ea803912fa40da1eac22d072a1c4c09f881b0be218544c5915907c22d543bf89c10ad60f521f0c6491bd6372417dc2fb0ad50f565978b070d422d0a1cac13f045a206c23283950c76152c7f583d507de1dc494e43d59036119431d854b0aa20f547f5929d09520d121eac5df08061cfc49f87d5054609fc18c8039232e12ca1cac5f10c2a3fac1ca83d507c22d521eac6f30be237ac66e86111b92361c40d86f309c64c9c2b5891f08621ccca0186cd04a65de4ba98db0872b185440d83e51fd617c41ca83d507c30f842f884e32a950f562f883d50bfa151a1cac5f108c62e521a6c5f108c50c166de8beb1952120c6fd413f96b208b440d834d0c7615442a9854b060a0e54c1283f7080604fc3ae87731e8e1f54a97933d0096111c8cb848109aa191c96844d5868a129e2538dc8890337acc0b848112b238ba1fbc4a907ee111c26a8f430a8e156cb2688bd16f115567a1855b2c9a374c6e688b10a29151ec0b83f11b7113566f5834508c512a63d498352cfe1352231d4e71b910e56378944b2eb61ba2182c81b08c612a42bb8395060912a640d863b0a962d9425483ef87de14f62fb8b5287df118ca7383ef253912be59385148953206c3b883d4869b0d345ac43e5880624fc129873b07ca1f5219ac335090f1bb43758bfa866b54ac9ce833488235e24a46434d8c2a08b440d834d0822100c49f875d0e760cbca974411845a206c1a685f1082212a46e484af0c22121c22387fe8a2b33dcbda8db6895f17c42fe834e89531b3c20844a78ad61bac17dd327123e23ac5fb82fb1c1d1046116881b069a17c42088611090e111c6dc84811bd5121e548952e89031bac9c593730ec6347a208c22d103617c42fe83f7088e36e41f88dea87ef292ca9743f1a6e63dca1a6c615045a206c1a684032c8624fc129873b0faa1bcc1f2d7892e6d0d3623185f1045a206c1a686111b0e0c141ea94e71b920fbc1f0c9cd18850c1637982c1088215dcab881bb046a071418243d5890e37aa1a6c5f10bfa0d34a738b75069f3d0ca66434d869a36e20b0c1610aed0d3658b8deb1782377219ac79d1a850bee242988531290b8e15782e2845b021406c80c18182380c060822d296e11646ab88170eca54bc147cceb1ad908b60608607045a33ac14797bf1ad90b5e74a8da91c32084c6a2428f92ee33acc0d8d6c845b181c40b888700ee53243ed8dbd1bfe377c6b68c4b1b9e37f4375877f056e1384bd383f68183030411694b708b2355c40b87652a5e14e2116c0c10c0e08b411d87ab0e2a0dbc29c423b8a7206b4c0a84af01a108b670d8607102e51ac37b94c9110e01dc3ef8de91b8e35dc6848c551bb256b470a855b0dc20adc1bd8641214209f46fb87732805030630380c1302252dc22c8d57102e22843b2952f16962d244048515289e539c0cd85f32e5216ca060c0c1045a54245a5860708ae6054c0d88a117fe1f9c4c287df1a0a37947088caf0ab6559a116c607102e221c03b94c928d6389c37b80c39b861bac3ef8d731a0a37946288e1106f6156c3bf828e8183181c11d80c11b72156c3bf88090dbe205c44394c918c61f7c67b8d6518863704ad683348183181c1ea80c309c61eb42bc86df0fbe03042ad877f143209e437f822d0e2a228422394ab289e0b5c4c388eb05f60adcb80819f033a212453f89d322a20d341a786430c8a0f841098a0b3106207cc1685c510510f867058ae717e50beea5589851142111c6ba841119c908b637f877f0dbe0bec15b822d06f6084c13e8e12845b1dfc6838d03141608b217dcd751f0a339213cc4a71869030636f8de71ad2295c67d8c4714a61dd41bd86ff08920adc14a989105f6378c4c38985033e067438a88eb109229fc4568933069a0d3cc4180c11d35030e3038817110e532431d94b5149e14cc0ab88172a42111ca3594c9110e) (q (ReplayFast.packedGroup 6 0x121c1d687130f225d4409d8d1317a6322cb2584830d6e4bdc6a0413b82ae0dd4389844707c637b4133859b02ca0cfc2528e6a816b02d42af973912fe4b6485b8c4a816b1e4424387e712fe4b6485b936f0d5a1c1c09d80b518d6046c72d413b9856046c69040b5835a02d408d8c4a816b301c63080b52fda330a08dc1ad2fd10326022822d051e04fc064848d0236111c19393df01ca20249c6918482371dd4a7b81df113e517c4bf92d9027605ec08d41df8eea53dc3c886f3296628141ba81df2fe60de416c854b0e220bec502874f1012138c375945f273a261cc60881285b3156c4048c8728be513c2218987130a066c475890101ba57cc69141df8f2252cc3ba94f703be33a46768ce70dd6517c9ce897f1ae24b642db90b71841077e37981df0a961c4416c82fb86be1cda16cc791140a0b6461b8c970e122b9cc1e8d8285b31dd43fd827883bf1e44a5991848193379c06481df169a0d3459d40c98192111c19393df01ca12f2064cde701920d3468340c98ab61dfc0648cf31b0a22f43fd86eb18824e74197413f845a011409f848c8323158c0c8413f851e0b6409f8de729ee1dd417d897f25b204ec2238c4d043a377209dd39b216e0bfcbf990af0276309a17fc55718710b6614782d929ee0bfc19a8447189a0874b9494831b750cd62a5877f05f625fc96c89190ab6535c2f894f70f224e6c50290b726de1d3c1ba86a50d623b6c0cd8e9f069e5fcc7ad881301ca4ea477686d3066a323469c82530b490d3e85b939b1ae209e419ac5b716910bfe30d918485b31dfc16c82ff0a96181407293a909be22f417d897f12324b6476d819b040a111c9cd832f066a0d363ce834386f6281219acd550b6e34f2197cd710b6e368217fc809271a14ba16cc77f064e0b6417d897f25b260ec9d0874b17b20c4c67942fbaa3a517c42d42d9978a31043508c30819303246c8413f823605ec699844b027d05ee20f8d0f271a347a09fcc111cc238d43768437056617dc45f411b9afa4e346c540c9af6a33ca022c2d91bd608b4022881b1e8e05ec626822d027e01140bd845d05b2032440d88c105f618ec29985530aa24fb408d82ff0862617432687d112fa248217fc2ff1b1238b462e8e491b26327217fc6eb0fe2261c4758ccf090a36c463d8e7d1b26292217dc6f31036509c2f886150c02590c17d8ae70886372477186f309c61bac993891f0e661b3437b97791296232c6d842fb968a6174537856b218e38e216cc22d008a206c7a380c9045a04fc0bd881b11820c9c16c8db90dd60cbc9c683d485b305ec116813f008a117406486f31036230417f863b0aa615449f682d90fa225f4221864d12410b6640d88c108ba18ec2a993ed064e0becc12934f05b217dc6b38dd10dca45fcb808c4485ff206c30a9643069d0bee40d88c1285204343d387d519c20ff41a7818d27d90326702822d027e01140bd881b05f6094c57384031e8e377c3bf8dfb07de206c22e8395068633fc1bd8dbd1bfa03242428761304a487a17dc17b045a04fc0228ddf0efe206c4608be1019218542a985511e8e0fbc22e839527da046c17d86eb0dca38ea17dcc4b2e0232a216cd299252215b48b1411b821a012c3ea40c987de1bcc40d863b1ef6262cb2185f105fe264c67f88ad18960f7c6fe4045808a37ac0228335045a0d34389817b103604fc06482d9023618ea16cc81b074d046e40d85f10c2a456425340c98efe192440d88c1178e11145a287e9130e25fc4758919023618ec29985530aa20f9416c8447315a0324295819b2eee5e1471642d98efe192416c8d890626300a16cc77f09c60bec27a83f7090a0c4c6d84045866a05ec09f822d008a36e416c832f1ad2112c67d432f9036094c20188c10a7a18ec2a985510c9a450c1f842d9827e05ec1a68335008a0b645e885151ad10b662228bc7008a36e437584e3045a206c46084af07c218ec29985530aa20f9424a8cc50fd219d44c388eb09ee02dc20c8403127e1f5432f9737065e277472c82d888331bac5e38cc50fd225fc98089190cea35a420c819b03b64d3c3eb8e5907e10f8640d86150a7a24fc197873a808b08b440d88c1008a094c201834f0c760e9e2a98551143901163bf8bc7088a01142b5874307c101163bf881b0be217dc31d83e10aa6154427186eb0fe20f940228987130a25fc0cd88eb12024c0406e8bed1b1a527c6914335845a0d34389817b027e3814116881b1182377c1d3825308060fbc231863b0aa6154432683351b9e11942fc8d9c88c70fbc2f8833487df430c6b643358efe0cd21d3cddf0efe121c116881b11822f845e387e9130e26144bf88eb114e0fbc31d85330aa615441f28b6f074e430c189875317f50fbe40d861522b211945b7434d82f604fc116845d0902118c6f5822d027e05ec22e848108c6192440d88c1284e0d3431d85330aa615441f283ee823717c42b5811a88c7206c460832709aa36e42578253080614f431d85530aa20f94231453d8be218041f8451599f6397435044d5864e206c46084d504a6100c1a7863b0aa615443268554869f17c4300834e89ab0c9c257cbc7088a49ea240ce051bbe1dfc1ca84658efe33fc3508bea87c32fe46bd86a11a190f566c58c5f1a3e27dc65f417b845a206c09f81ad07c205ec116813f035a206c46094271c0a0f5423281ad075a) (ReplayFast.packedGroup 6 0x185429c87ab012100d600080b5045a011409d881912de00d430a8551170e12e40498e991d22398c75485f31995024e0b28092806b000405a822d008a20644b7863b0c0e2e4c01a80938a7241fc21f8239167a2e7c5dc8bbf164616f411d40358be2094c3d2881517562dcc4558bb2800302d41168045027620644b780010f5653249be8615006a2d52048c0a90d7d00d6a6485f104a6100c9eb8035070a116c4c5828f101227042b540358f56094c4f393d7264a02a422d898b1f6211d42b284b3006a04cc0498091204502a63d5825313ce1c3c83f81b904d5000605a822d008a04ec40c896f000214cc30a8551170e16449d184b90eca02a40c88b8b02f603220c8c4571bbe2d240c885f31b9506466f3945d101102a6054823f032202e4169423f851e10fc4f8823f172e2ea42de9194815352dc22b828f0152115c5a484570be61612054c28f0152110c131828f0152156c3bf95ad10124b7448f891d11d6240466795f3090a382c2de8dee815302a4131d4e7100a2542054d5ad101209e496e856b123e02a49e58287128a09461ec8e12800308b402288190c76181c0008b5481932e445b4945d17110006116804512de206409d80b50c76181c0648001050902a605494e7179d02a621b8ce4800317c43878b531176247448082d320fe094440386bf08ee0a0483f8251100e1afc21f85f10e1e1f8c13586f10e72000405481db0282539c13142d3a9ce1f1a142c5f1047d0a06379868684d70e1421f85e50aca00e439d97892cb65d9c1e14251887e533ca9895330382467cabf8a10847f17bc5d48ba516da2e5c59b907f087e16f41c58239047709bc91740c9808a08b440c80b504a61e943e640b5845a011440c896f016a032411d87ab29924df430a8de92aee53242f887ab0e1e08fc5b98b9f177e52c45d9423f9a9238fc76c8ebd1da61e8cc44423b90322d8c0b2d4b70475032605a822d008a1e949be8b62816b08b402280b5019104ee40c854b0f8103260b280c902762d520bdcb770be62e220b2c0c90276199440c896f047e532431d85912746152c2a9878f02ca05ec5978b352ff62cc20bdc19102f5059638787e30322094405c816484a3116c2188bc70de60d7c3638337222a0bc211fc5f129ce2d420c8d07f0f850596537856b06f6325a09dc665103225bc303937d296e2304a6493a30f1e111c22b813b02ca343c6958d1f02f65fea0b2c13b064a19941bd8165261215747478c69050238ba0b2d14b02c904ee332855b027605ec0c8930906f21f2c64397fb191106464a88ced19d217cc2b5417ba2a210d4672413b8ab619940b2813b02f61fc44c393cb2b2e35c464d8c1d128a32620bdc7cb12a1059633291510fb60ddc21a8c3522e2172c6b8413b8ab61f6c1bb930912a235c43f89567130903266ef80c9227e0ffc40c896f172e60a45d440c99032181c9d18457051d02e63b5847f0be613e205ac22d008a20644b787a5110e2e1c40a937d0c2a33145aa8b51016a1b3c5c340b599fe453422387a50e1e02d483f80b903721f54208873a81731f6c5cb8b29174a2c6c2ac823e816b111c22d8be113162f1c5b797db0626304a022c0451c4601146f4804516c601146848045045a02e4064813b016a152c3028341070a059209fcab326ea00ea05ac2530ab61e741a081ad2c3a10fc35a838530065fb415684472c9a31946058e2b016a1bbc2718ad1309e2e6473f413b819202e402283410276046c26e413b89ba32cc891855b0f3a1e1c1bb80af0bea387c6fb97993139032611680450172206c46080c9035a09ac891855b064103262ad8757064102e60228e02816b1e743848914808b0114bb98045284e032405a80b902762d545b08b2d0ab6535c2f8861b0efe111c5a98f75027e05ec5a8952f06ee52ac3b789852cae54f45ae413b81722d5405c80b501921f94022822d0efe156c09d94f70c36535c2f88285166a2cc4597854b0e221bac9ce8b390f5e12c4b2b82512e7a0642142c791140a0ddc0bdcb51129e2c9209fcb510ff62c4209dcb3b0f3a28145b88377289e572c59540b9816a032402280b9027604fc08d9148827f469c67d413b827653dc3c88447300619940d68c5b27b6156c30d94cd0be20814ad2852b0862557c4c38985027e058c08d83292e4904fea6687f70ab6509c75c86ed027e05ea0efc6f10eb105eea138c2322ee33dc67e82af09c626344a586411a0504fe2278c49183e31144c69567189d04ee6f38447300619949ed81ad1a3653342f882052b4a14ac21887eb12fe4b643c5811b097902e606481ad016a011409d879129ee1dd4acd813f02f6114ca79855f02365fb421881d907fe104c3a190cd24c6470c3dd8c051c4a02e42688f6882f733ec3ba8c470ff636e209fc7750f2206b4502837529225c9409f8c23216e2644415951d28be2f3a09fc1ad0f2228141ba94910eea53dc1bb813f216e1fec4c8882b14f104fe0d697250eea04fa0b2c1ad2e4a524421f86b50dae3f542a7977f0ea20da209fcc431892307c3758253087e4e745cc8c4e8277346c6f3877f035a28141ba97251a0e37143fd8c52816b2d64116804501921e347008409284e06b405a8447075a4f6cab2952f2ef6316c162816307fe44fcb9c843103ae07644c38985050a0b4c33986170c5a62b4101803b1bbe24cc45683750eba))) (q (ReplayFast.packedGroup 6 0x32cc72e8ca50fb627b465882d9114232a4656855b3122261c4c28949079d00060008cb510320b8a000ccb3043627cc00d8cb100020bb2178c8bd194e156c3c887db0dd652ac7338155130a2404499898d0ae61ef46568121053a4e74a9e83cd2c050006659821b13e618a400042ed8f221fcc6598e5d194a086c65094ab130a2404654855b299a45fc46085b90ae25bccb4f42e38c0e05ac9d182d988ae4542164c6ff0d1242acc3c426784ce09bc9cb8ee882d71e949be40458592206ca01875b0f5217540b5896f00890b262ea881b28061f5416c825305910b662ea881b0faa065439d85510a96154c3118aa9127e086c25442d38dd633143f442c9832a523215fc5d528b10a1e04f81a082b3049c1ee8158850b013c07d8896850344441eb90f484ff30bc70c42798d322102135d455000e00d2131c5d5000d096e4f4895f13f508fe24c868d2b0508ee283865884730164979421783ae0f1a0f9d4072cea148a0dcca0f1e4506ae40b86072a4106460cd81aa82f709e462341558eea598a098cd6d086e2faa086c64b16b103b6838945681930efc061d0712fbd02e6388852c816301dc00080c3000e2d7c30994c9226a5d84046862729f61c3c2c8873b0eca02e49dd836901621bcca4886871f82070420d82ed20ee251c938918324d2162c5bc40b9a9921cec9d18b5508b617bc3e3898b066627147e080b90ad5030e03b8001226a5d8430980c30192075c0e0819329b65374098815481930bb483b8f7524e1030e5aa847f167e22f42f740b181da039c01980b1217501de00d822d0bb6175430980c300ee001c064817b1bd6006c11685d5018601dc00380c90c26176c0bd8df9003608b42dc85d5018601dc00380c90c52184c2ec85db02f6189c0c88d0b0f463ed43bf81ad0dbe10243ed8dc909c60434bfc9679023a0e340b1857718ae2fdc751836b0dfe0abc8a9915b1e6e08449a4887306ee2314435963d03b2068404d8f06821b372427187a3035a1f6c1018201088e114c0658c570dfe06e46ed80db012a07cc65a8377262e383c0868bf71d464bc4157898711360c8a0f9c1ad0406114c22386df0fb60b220dcc5f30a6a14420c8c0071c0905ee37d817b0322098c3ce877f299a22f48018447089e081c8a180e5189106462d6821682f71bec11c877f312225fc96c821730da33f2064c01b045a175403b800716ca03240abcb59117a2d5a03bc0c3003608b40ab807702f63a5415f8eae82f7006c11685d51be6006c11680c302ae01dc70e88bd1bfd055e2ea86130c5216e46828191110e53240dc40c3803608b42ea86130c5205ec0ab87a5110e355ca64946b000e1bdc6ff8e270185055e0bd801b045a175430981f3047608fc6f585d5047e381436f85db0bb216e43ed877f1f6a096c5218d891b4a290427187a32bd66244a2783811b2a26144bf819b1b623a7c480890d06fa055cbfc85710b26047423e84972f6254940508d6a84b709ac6fc8c4d06f61dfc18987db0f465f6c6e48bf72ea64c5c12d426b8dbe0c241358447040e37e46e480e51bb61bf42f9853506a909ae6fc837b0efe0c4c3ed87a32fb637245fb84312ea64c5c17982bd2c4e383a11fc6fb047e377c131cdb90cce377211fc77f047e400c1fd83ee847f1dfc801844b089e30f445e8c3a8477342c2ea86fb04721dfcc48897f25b233f43cd88bd07de4dc211ccd0f1a5a199c69541f38baa16e470e81f31bca159c6ff41f39abe33c46988d3b1a3235143bf85f50cea5284a058435086e353423d8c8f29762f5a0bdc01b045a175430986290b7205ec44394c9000e34140dccec5174e2e6c5c0801d176905ee00d822d0baa06445b280c90efe05ec801844b168106465de8de5174e22f45cd417b966e22f459a40c9b02e2da44c78b8a81530264006401b803624fc39f87a71036000430986270baa17642ed96430e761bcc7268e6b12d609fc90790748127066ca77401b806a184c5c385db0bb2175431385b91036006c0bd8e6b1c8e02a40d681911b3e032438898bd20e25024bef86c5096e011c35a8037040633140aa844703b610c43f48987130a24d40f981b91b3e33143f4897f25b224647a184930126554440041f38472383c6f58dc917ee07cc65a4239920233143ed8093060a156c2b885f52d3e33f4ab38df0819306b42ed85d50192111cac382072ff20cb42284191a896020c8ac97710d9a00e435a92c6819306b42ed85d51b3e064410097f92cf200bc2f29787198a03220c8cd9f035a0cb4a75810b0d6a03ac662802f02aa03260ed84310fd226140648191037302446f541918926155404940c9998a1f6c8a1917f1d023a4c6858fb52acd02a60548711217a042c073907100666034bef40a9970e021e5a98b11165a2d745ab8a8116c9007624d801c803700d43098b870bb617642ea8627103605ec7358e4708ba41c4054871115ee006cbef852d317a12dc023810b1e7e00cc01b82a501ce0644bbf8e9f010e07040e3933f0191064622e82530f92055422280c9978e313493a8f2b21a632e2054c45d0bb61754064845d1fd64a74054834482f700d4313813390361cea054c0a908490326103958702164f94bfc40a98c8e0d12048c0911c09024e6f08ca51bc636e45f38c470e020b8a048c56b1b9100d6116804512de206409d80b504a6000401a94c90806) (q (ReplayFast.packedGroup 6 0x43b4146910702be353c016807f092243b402c90f5071e008c42c892d00b6444414691070502446c1d481750226440c218805d225a01f4032864f2a6a44f4148866d098a3bd434e800b0e42601a0afc05921ea016c88890a9051a441c089910300f200ac03e828b071e094c0af82cf05ba097c005986306e50a2e02c90f500b64444146910705164c620afc05d225a449425f805921ea05d485482810046214c42c885d11b6211446a891702be18d489b85830ada0b442e684712c461fba146c2df11050a2e892805921ea05d408f811322060174896864f051615b4315913685173f2c0a4411380b64444015807d0642044c883825d051a42a48bd988f21da0a2c178829122790bc602e912d224a12fc167805921ea05dc03293232bf213c42b682f322650a361908113220e01f4015825d00b64444177800b051a0404192805921ea05dc02e912d00ca00fc145970922490a2e016807f091d044e02c90f502ee0174896805b222201ec03e804105160c8c892832703aa43b444182f1059e216408988b522650c9e02d91110642016487a90a905be220cc4790ec8647016c888828b0082016487a817700ba44b403284bf064642a48bd82df1066220c3ec90ed2d82070487b432386460c960ea90ec8647016c888805921ea01ec03c807d00fe0c9a190c05b2222016487a807b00f201f403f832121da0c8c8bd810100160c94883832791060b3c8364325804e3f3a191c38f00b243d419090ed0046216401f817700ba44b402d9111116644f2190c38f00b243d40bb828122360174896805b222200b403f83b7220e0c840ea90a905be1a5c25f848f22490c860ea917a8503016c02c828114190bce313913685cf1cb417342f1873e008a176c3b72ce90b8e0299484850f04b4a4b4261ac1656420f8cc5b189905061eb81772b29031e1d68e04818b16641dd408589fa450c70285f31bf1002e00591c10c5e18ac0de821b03a207340e99259219645541da81812346048492490cb010a215cbe38a1f071e0e7c91c8cf523ea0a9cb028260810b210c43795af12ea3be2005c1f1010a468c105800b22fa4fec02c818f006902160f882f102825a7486582e3222e56cc27e924703aa455414380c7018a039c09081d92492082c005917d00b23d1c04286130c4e495c256810324a25a041079347098e0e3c1cd839f10e621ec91c91f511b611f41538fad156a494caff9011093d0b8e0f882f102825a7486581d522aa0a1c06381d92492082c005917d00b203d4b40839b073e48e48fa818d054e0254b2e85d300690a1e8658b0916162c3c58395a52956539c88b8987002a23acbe7414183e2002c8be82ed059e0a1c0f882f102825a02143c0fb01ea432cad2911682830484167820f10e621ac0a090cb03b25694924911708660a1a0a0c20f10e621ac090838f02820b3c0cd820b016e026c19181da83e3002c8be82e303d6468c179915502fa048419081d9219603ec0f8432383421024222432185e64554005917d05c607dc92581eb2346082c02c924903b6103410895a5269221d4167838f07360e7c461843b247247d403b912e85e7002c8be82e303ee492c0f591a30416016480c90150282075c0ea812d269e4924a8690cb081a084407d809b1ada35dc6b48d6510e621d42ad94ab0efe01dc43587d9130a35d40d095af120204a44b9857312ce56143da923885c7082c005917d00b2445c17191a306460bcc190925685e70754865800b22fa4d3c0eb809f064a184c92d80bd0a0e060c07982f324710c96299820b001645f402c873b04590c8e88b82e3234603d41059155201605f410788731fca564419192570a0e3e3c92d97490c2617b2191c00b22fa0164190c62700690b8e07a800b22fa07bc0e281c1038e06b492d90cb22aa492404c865902fa08ec106850b24ae21d492986270fb25d2405d85ed059e3c5a00ac17d176d002e191801524ae189c92c861524b616048e082e322aa002c7af42e38382075445b91a2802b00540ea90cb002a0c8c8e0810302ee083c439887510be1f64190974524a25d24929832524b6209c17143258382184c8d18f7924b10c8604d82e38382468a00ac3232382040c0bb9019202a455408f82e32196083c9a3887310ea21e47f2885f0fb2215446888f92d265a9401185590f460ddca408787107a228c4ad88ff05fe445c02b80350b7215c426384f1029e5d14b63887b0a8a005437184892f750bfe0fa889d2e66026427684f326ee02ea171d155023e0c8c8e081032032405417f92590c26496c17196f12d0221cc61988272dce4d1c7f285870b1a494c1bb878709ae20f447f8571029e0a241f492390332408419042ff8646470429985b90c760b8c2dc9155023e040cb78887318664d1c7f285790b0617b417f9252864718bc0de91a3024e1864315925b24b2160407188610fb221b40e69155064607448654323824e0ed404d95af03420ef421981d324910c868c6911685ff5b6c36091170a4213f4ac842fb8a321b02179c3b712e50986924838f073e098481b91f485e305dc0be917d05db52748aa42e3838a468a0afd07b02be41ec83742d9937243ca0d7d07b264503661c681af2921006e5928001803632d40008cb31cba329410d89f300ee03646588ca9194216e430d82f11945006e659821b13e601dc3038001195e) (ReplayFast.packedGroup 6 0x97c0018013029e2c0c39080a9255a2bac24289c900f201f4abe836908b226c2054c05700ca01742818a8901524a9a0a7c9ab00ba053c39f804d000606bc22c8a51032229cc506826f13ad06be0098a8c8323015c032805d00b648a4281922c829f004c5468003029e25a44d5414f8006013403e94710e761c3c3f187db00f2009c01684eb029e2b2454d8dbb15821dd427086eb28be261cbd382ad0cc61bcc1b484591365053e02b805d029e2a3c4a386071359053e013802d09d6015c02e814f153a251c3038324829f1c3ca3887e328ba516ca298aa315e21d043be891f0e0627bc0ef8ae8819b183c1928a5c809b000c02b805d034d004e19380131d0a013430289be809b111c388804d088e5554526937314c9013656c8a9326e64f1c3fe878f1e29004e193800300ae0194223805b00b229449d289951322004c0a780cd009a06442819193245a0f5c514419180ba016c02c82f51451013641589350006111c0c887070fba017402d805920ce19f45368ae10c7e1b94447804d2326288c916404d80ae019402e805b009a016407c850309fe463c91482f5080205e418b88fa83231dd49e587dd0006015c032805d00b6013402c823f28e63c0c0bc81af1336064417792bb01f213fc7d4883510862134442824d05aa41f2126c00300ae019402e92bb01f2016c914873b0c8200ac167824d1aba54ec17f90de85ab017402d802b00fa367c12f8bed2f4e0b546ae42ef8a0619b491641918322560a0d7c6850816064628192ce829f111c9d2899312661c1c53e805d00b6053c3ba8f2f0cfa29aa0a7c05d00b62baca49867d15e5004e54280032aee29cc193801314f903361938a7c80271bc4001801300f2017402d807d0e761b54838832b06d1004e22393a5132624cc4ca83270006015c032807b00ba01f40098ae7080e0334936850324d1033622393a5132624cc3db81908027000c4c5823f0eea1e6432093cb0e0e015c03280590f76560c86a92ef07ce51cc0c3850323260f5c4e7814f059e000c02b806500b6013402c80cd062e004c34b89ef240e06bc17790e2864f01740018057034e0c9c5528045064e017439f8ec7152a111c3838adb28f22ae2193c05d0e7e111c193899110564e2403d8079005a01f403f94d1091e512c5678a9f30822ac2193d3c7274a2a82192c9bd135a51744da42d9a2124884281922284b32b7451b844d13bd06d602d80570e260d1a0c8ca0d1e3a27ca0a7d6f91419000e30b800280bf51c45394003832251c4539805700ba14a40c88a511032205c16c80030652016c02e832f244e0a4402f821b13761a244de405f80ba4adc016805700fe475c0a7848f00bd000e0c88819102e015c02e852914a20b64001850b0a0e0c9c0da8259066906d602e85790be616040da92b48007064440c805700ba14a452882d9064a140400185790be6160489481b5800e2b52001c05b00ae0174294819114a2206440b83250a02442c8958291099e0b6419a82390c6e06d408181770006083a19acac50d122b22192c05d00b6015c193910d0cda449a16cc05d00b6015c02c838705b2142c28090f085b3017402b80592316141c87741918322297412cc629047106465328191064a2a342f984e500ae016445e937f132226c49c4821b2cd608020c8c32509ca015c02c8b030bee2ae42ad825915960cd440d89bf15f2086c0c8820084b3015c02e80590bee0b642728579047247b431b8afd134e526c12c8c3312350cd65658ab900f6017402b807f15fa17742de833a865f016c02b866d221e140c915432980ba015c96091390a064b2a193c05d00ae4ae42859130864b015c02e83238a522942190c36b1d46002a09dc60f003204ec40c971e8277006422c860f0b22200c09d42f38e42006209dd4550032183c5c382f3043604ea179c54b011a44d439d83690de6502216eca710fd5006600c82dd110e2d2a060c21b01810b2612983890cad0066443801884d70acc21b86c9082d006600c860f043609ac02c805728e229cc5428a7d1d0a40a436f85330592275a135c21b04d618a4179401980321f846848a071a0e1b7c3ba832130221824611844719fe5c0467d855b3122261c4c28949079e3472190ca0d000e0bca178d00902ab0dac0054019910e0c8400c82dd0c1e35d41788d710f56604c6728797145e094c25d86df043605542dc803485e30b7467287970dbe1f6c307871b1f0230d422c82f086430b746bb401985ba35dc16e8887003235c416e860f1142111c67280011aea1e041d0898528be359200cc2dd110e0c84c088d6d19ca35d464a87750fb60fac00c94a70ab630e2190c007145e0bce10d822c85e3152449e895d01ca0bc4bbe82ad2c5d0bc632086f90d12152449d893d0802257426f83da85bb606c30784572e3e06b4b36821b016b18a405a42d1994e33f41f58df4842f085c1e1428d8f0e5c0a145c00119e90a062ad84e3297103460d680d084f3382c65583eb1a01083614c829d0e5106ce072860b08a6058cb3881b30956413a0b3c2790b4653ea0afc6eb1629044e09a94ec818b04b40b692bd01890196032911d03a6044c8548065223a0a0488d805921ea01ec03e910302ce05dc106887507fa0ecc42a838f004643b2089c06503b24472032c113220607440899103039a42a4140911b00b6444402c90f500f6))))) (q (q (q (ReplayFast.packedGroup 6 0x994122824d10621bdc12c8eef04b6206c900425b899a3bc42de83f484b329ec743424daeee0acc0d0424592325ddc27187df04b108fe07f803d11f221142a180bb0a0a1404418846b05622092113c64f0c7e1f7c65e8a031402333427186e70c66156c11f822704aa4f7417c806d01fe24bc49b85b9099a246448297771456092c04d81212f8e214c42c886b11f221149de80bb05120b3c1228265049a150c12cc50503420acc418424d859e0a2439083510312601c8f94227997a333411389872956338a113cccd0dce1214271893511d6557427a9557052e03fc267824d013a296cae48226849b333424286e711d6555c27184f501fe24d4aae823f0c9e18cc5008a030c7e29fc4e985050a8621fc47a8ce30fb2092c47f89011232261476d87e905be56ba125c55b090a28ac0c08570847f3334993882f131253446714227844e296c12542398e420dac005822d9ce62f9a115c819034d088e30c8613006908763c194610ae108662f485eb09c636e20fac4470741005e00b891083bf33ec6b497f31bcd06d638685510e6506ce670805b30e906be0c78078834f18c4314818883475b74859872a8007000c16440b5800602d20c8c003036504fe001813e8313000c1164035800600d203bc00300ed058600181608163000c0584005800600120b2c0032189053e001897c819b000c21140a9800639aa04ac0031c8d01fe001822280fb000c3a4407b8006087203cc00314e90196001873480bf000c572405d800625ea02dc00315ad01660018ab480af000c3af404d80062aca01dc003007500b6001809480571dd436f87e7130a24cc4c389492796190437c8689144a4b0c3c9977d2f8600ac1068727030e137c93c894b11120c2c115827080571be4344827b2cbe1c9a012c6dd04d9000e0128a5d000618044d540278e0e4f82001c00300ba016431385ae804b016c0138025000618bc02b805904022a144d888bd1369009e01385f1033600944d581ad145e2994016882f132e00aa016c96112ae29743058a5080574f545064027837a26ac76b819b088e0094001805d00b2299431385af14ba1e6ca6c4025951a0094001805700b2188431c8027205226aa013c025004e206400180590c72205ca3880571356608c0cd8a7314ee28bc50689d71fc6254a013c0250006015c02c86210c7243f44d54025951a009406889aa804b00940138a8514ee28bc50689f313fa275ca5b89aa804f094c53b8a2f141a29641098a7d0f4a098c3e64025a8e21f8c001807b00f2009c016807d0a961c3c4b789ab01a205ac9be8607296e10149d184eb004a00ac1a482e705ca4cfc02f8f9300ca1e04532804d14b901964f5825b1395017e51f8f930c4900ae012870f30e90096001854b004e00b44d584eb26fa1d9403e807b02d61014a5b80d112de1c3ca3887e300560b3433186f104be085c0b286650049016e30a8002809b2934bfd8a50804b299452e8a4d14a23e4cbfd40138dce0a02001c013000629dc5468a8500ba015c5268a65131e4e342f883228007000c0099471009a009403280c10152017c2ff89bd00fe26dc344805a80cb009403280a98152181c4dd40a980be0092032c05d00ae001c2ff8946804b0134032802514622a8c54c82131425016e02e805b00b24b1496985831e05013653b804d000e03044d5407f958a26cc00380c080bf017402b8946809b017402c85ff23d900960129471141a013402f80d100ca267c4d7814f04de26da026c4571355009653b807f088e0134a3880a900b6015c7f180248153111c3d2880d01521c6ca3889b7135e268413781908153017c9ed81a71386002a03fc447009a017c068899e80bf068c79686d0809b29dc02689d713562a1451782b70dfe1b7c00c84472bae2974532805f0c8229443ed90a080cb180c742404d888e1f8c03c805b00ae01f419e81a31e5a1c7413b86628027000c02e8057002602a45428065149a01fc5d0914d274601340c485f1019a284c4ec84491461013690b87650e765534026407f80ba015c5288711319608640d1807f1356069e03c807d27b60da203fc05700ba2944c6581a304b201fc52289d10e12268c1dc8667146901fe02b805d14a2632c0d1807f089a275a03fc05700ba069c55340658152004c390800300ba00b402b807f00ca4a5c94a84c103be45940da81af091e4a4a0efc1df071e004c001929700ba4a54260805700ca03e402c918901521c84011885911f2150a0efc01300064a5c054988f22ca017494a84c100ae019407c872103be23dc2a141df80b246240ba803f00b64894171929e836b03e42a088f311ea3f943ec959103ea46ac0df90d8835f13c40ea90d88313068cc658a50829f017402d805705b102a600980031356017402b89470c0e015c032805d0152086cc4581ad145e2a342258a0c81534a5c2819294809b01e403e9079036a0da2009c00300ba015c00985f10a52251c02685f1170e2a9c0228a9b0bea2a72026c05700ba17c42948947154a2a64026896f04722a9c2f8805700b218ac5478a9d0312520c100404d80ba015c4a3852915322a8c03d802d00fe2a6c2ee85bd0c762a3c24792c903a23e62009c04d14a2000c0c88013029e2c0ca3880a913162bcc4f1826f145102a60018013029e2c0c3879159152a01ec03c807f00fa41b401684910056) (ReplayFast.packedGroup 6 0x12e02080bd203602fcb3c8f550096410c0d7887d05120a947c380a31f8902fe02080bd2036136405f804b208502fe08c818f035e420414482a520963f840738fc4817b0aa40b940578b7200d2025c5b902f1010602b803500ae3e8c025901b207e136c825818f020601843228643053a133c0208fc5054a00b479f81111e663c3c027803d2bf6026405f881f023a05b2020c29d008202fc43e96791f0e3d54051c0a302cd015e025901b0c8218fc05e904309b6015c06e904b22e60a947f08fc501ce53ecb3c81e503c63d548198f33073a0c6caed40e78082190431f8071017e07fc47140bd822a062c025901b207e01843228641099a02f4840802d1fc20a24152805320963f140a58041128224a449280751112146c07c82731e1e3ccc18480a503c6039a05ec4cd0316190c32084d3209640e40a5894111b6128492285792e86411a025d03f1de6190c320818d055202f40258ffb09b640e40bc8fa300ce10147c383191922078c7994179841600d205ed03f00c2045408581111f463ccc78780bd208613340bc8284817b02640c680611de6190c32080bd208e5c142ce8f8702da324401b9039301a58441df417980e60444787810b1e66026408a8fa301e2063481f81791eaa08ec823948d1de60e3c12985a903de5a047c341799de6190c32096790af24d3c12983ab0b4a40e425088512ddd05ce26c811900950516264814482cf191431f839d049d052e320863f0f6e0a74268869e828b190c31f856d0915050e081820e8227208404d81d11e1d03761508056817f168481c805500c201c426294448177040c080903f1ffe0a8403c40718c8619042bc85a12072131425040698522412a030c0611f4605dc7b8817d1eaa060c80d8185208605cc77980c480c301840338f7102ea06dc7aa406783ba044a030c06900e2190c7c380612036061c0bf817920863d547b88ead293a59e482381e30af2168479990390a160982030c1cd1eaa05d47b8818120863bcc03082530436059a030cf87039a3d540ba8f710302410c090806700c201bc0b986450c86050c787810f01ba2504444881f013e3ccc0f180bb017e3f8206ed04b00e201bc320863f01b9050e7c381cd1eaa412c090806700c201c403786450c86190431f809b1042250c06ec3070d3d02fe322864104e60c24073802f108102ee0f181090546582460d956f2cf630fcb22409d8df61bf46ed406d8baa0622031c1271dbd004e6f597730026388a00bc21b0069004e03680131b92089c2ad80172eee066ca4887650eba1e142428063013a15c42dc857508821f34289839f0c6202fa04ec4410582121437384e30ab61e1431f87df120623fc480893511d65de448c89852aba555c35e86f32eee08f405b819b05fa5244972960506ea1d9441e934b0cf6027434187a11abd0276a558eea8027004c6bc4017890a1e14327891f123a20bc49a8901131255742ba839f05a5004e03182270f0a005c328801312fe0274b0b8e56813b004c4bf88ff11ce018c00b8653044e091c328804106f201b416787850c9e138c11f8deb0ab6555c515824b0ae213d407f839f09a22c0441987d92b5e02ec04e841c802737ac113806300da005c6e484e31232194c120865100820de416787850c9e18fc3ef855b264e5ddc41e819d033e03742c4857f1076004c2b88903120223ac4c29557047e03fcad78b012ff90376113806300da005c6e489192eee067c0ce83790f0a18fc3ef855b107a4c9c27186530482194402082cf0c9e03740098571099e240c48088eb130a555c11f80ff2b5e2c0442188c9104620ec280866b09450376113806306f2005c32886531b92246499387850c7e1f7c2ad883d09c6193c3d980dd09ea23ac4c3823f1c45037603184d1044e005c123804106f210243c280dd028a092c0c38907115261ac1d240dd8b9e243c46685fb0a6e14d40a58afb159a011457f40179b92050c06e86b90d56089c1bc806d059e018c3c28deb0c7e1f7c2ad8485144255745139895107a087449b857f0f6623b448284f5049603fc00b8fd681bb1a3c11383790f0a18fc3ef814301ba20f20a1c227125e050caae8dea847f10d416941439cae10d498540dd9b92018c31f87df09c61b9c4188deb090a55745139895001e24dc268857f11da13d407f87230a0a0fd2036c06d1b9102fe37387e902be261c4c2819b11d6240406e406d9bd6089c5fb84831c45018e6e48deb044e1e14271806d00c6156c17c89810fbe095407f84cd27ba24bc48c9777126e2414515824b1c46121436e84832f464bb4ad780bf108615fc86440639bd6372411393dd126e2414515814304aa24bc48c9777013612142ad8785049624ac4c2898105f2138c03684cd01fe00f4373863f0fbe018c12692f1160208fc43f8871048909369ee8937120a28ac0a18255125e2464bbb809b0ab61e1412582f909c601b426680ff007a56bc421883f106e21ac580835b0341018e11393dd126e2414515814304aa24bc48c9777013612142ad898105f2138c3c2806d099a03fc01e86e70c7e1f7c031823f10e20934ad78843108e23f42a185050a020684418846b0576208a126c7df0c7e156c27184850dce09544c082270f0a01b49ee892f126e0be4266890512325ddc04d8a2b0286018c11f8871048e0a2449589850be203fc32782cf25e2)) (q (ReplayFast.packedGroup 6 0x4bc94183090016029c930800b02025c2c0bb817d230e0a1c8b04061ab4a1bcc09792830092002c052933523fa0a4c08395b31ab6034c030927e8097569415e80490016041c82b851f0a2e012c93f928f1e8e0a6c09780d325060186944821b239a04040c2970a80973d1c6ad4049ab4a0b3c052810720ae3f3c17482f723fa145ca75830906be0cc49478d5b025e487493f9283044a48ecadf96008087498414e928e808306f48d44009830200fc2668398800b0124821804100123dc40258f55023e001481a80e310d25d2402184c3207101062bc8041000a40d40048f710b02160c82382fb2071013e3d387af0bb9010681f804f1f46040c002903500123dc403086430082411c107887311b6078405f40418082184c821404f800a40d4020904309b640fc0048f7100a201843228643032e06f47c3812703a23c3c01e80ff013620840278f33021200b414480cf1065013e0048f71024e019a020c04f00823e8a033c0f9000a40d40048f7100a2018432286431042019c43084fd0a06056c81c85790d81019e32286432729010e002903500123dc44728042809f40fc08184cd000a40d40048f7100c2083c43988db008702fc32186410b061282002c049208600140a28f550043073401a400580e2013c7d188cf10be00247b88067208601ac7aa81930042040408180bb00d23ffc81f8fe11f0e00140a0901a8043010c46c80091ee20144030807500423ffc14d904a804300247b8805100c2236402180750512019c821806b1eaa064c4688079207e0264799904b00420a5c7f08fc50662394204cc067208601ac7aa819311a6210c46788db0086026481c80a30222172478740998c86190404f406b809e3e8c033904311a221d40358098813f140c24f406b809e3e8c46c885d11ae22140048f7100d6040407d81031ffe3c3c81f80050046406c1c781671f1a3f1204cc0092de23dc2033c04f1f46236442e80091ee2019c7aa811f0ada584a034c0fb037e3c3a033c043119e23640278fa300ce07047c3406790be00247b8805100c219143218b7d024e04942c1881f208e40e404b809f01363ccc7878525020e56cc07581fd206605647f083311ffe412c080829b00e9013e467804300ce01a4821856d009e3d52034c07111a6210c46c88cf008600247b8805100c219143218635207e02f407881150212043c03a8fff1e663c3c034829905265b1404c8fe120363f14167881f05da047c7aa40bd8c6a40fc0cb8071119e236c02180091ee2028c81c82ab0c3e411a051c8d911ae00247b8805100c2190431f84d718360a2403a81051ffe420402d82a520963f8480d81ff1f8901c6265904a80cf236442e80091ee2019c10a8f5480cf233c021804f80123dc402886450c8607240db8f0f1f0e026c093881e801300247aa804b839a012a004c04b00ce3e1c004903500861914321812100e2078c799804f013e207c46781450c56410a038c04b00ce3e1c0908009206a0184320956f0af201c446e8bb120721684821856d2bd20512038c04b00ce3e1c0908009206a010c322864311a2051482185a120720154089404b806a0126314905080130024020c63120a100260208fff00c23e8c004887906a50026004804b207e190c470804929f621942bc85a1208e153481c404991c20024a4e8f551f4600fc025903f00823ffc03086430c82410c2669749207202f4250901b0af25972004c0411ffe012c81f810500c2002403381eb03da07bc7d18f332066411c18a8fe901a900260208fff009640fc08280611f0e002482381e703f207ec7d18f3320663fa447740099f0e02fc025903f0012410c26680411ffe041432185010afa098479981e3006900260208fff009640fc0828ef3031e01c47d180491f0e00247aa812d2cf24d3c2d392bd0b3203141d7903920363f1402a84c11f6d0126025903f00823ffc3219705026a1acc43e81eb208e169c81985791e6640e418a854d10a20122004c03f00e23e8c26d818f00823ffc025903f020a01840518009013e026c7998f0f20420a249df80cf898202fa051c12100e23e8c01f804b207e01843228643028621cc40f8055017d01c6025903f00823ffc32286430c82019c0f281e703c63e1c81990471e66324418a804f013e40e406a85a7109604740968821007e3d52025c0411ffe1364025904301ba3e8c56f806705123e1c07381e503c640cc799831501ee027c067884d1192220444680a31fc20a8c14f901b1f8a412c0b380712cf23d52073c99d108103760208fff0202012c821818f00c2083c43988db01ba26740b640dd80e2412a05fd749207102f6080805509863c9a025c5b9009600d2051c6450c8209cc1878311206607dc799404b89b201047ff80610c8a190c0c58adf00ce045c1448f87009655bca76949d0af200bc08e81371eaa00fc051901b1552412c7f084d100a602f479980f7013e4d7a05ec64501d209a481c40a38512412c7aa802f0af2136477986430c8213440a589411286236c98a84a102ce40e47e2865d0db1012e0338f87051201047ff86450c8207940f190331e6603dc18a96d5109a223446f82731fc20a8c80d814b2095010632286410082136408c80bd2036012c7d1818b15be420414482a520963f847e286352086052c4a0894311124c5413a816707a63d5481981e52939) (q (ReplayFast.packedGroup 6 0x573c37d877506ba00243bb40a7903a021c93940a385fa595487f82c130b601cc50883cb0cf60dfa043c01f073645b2039cef72ec253d401a40698582021c3b2842d037a021c3d280691dee5d8401a40698582021c3b2842d00d207045084069a1fe01a404382c10f561e9422b82fd274e3944c2d965500e5021e87f822b101501ce1bf90770ece4862034d84b29c1016ebb083c08027004c724403990361f54010803500b601cc03480a7032a206c1fc805f0e760fcc3d38765043601140de81d3291e4c847fa845f0072021a034c0350436206c3e680690eba06f40e980a319ea007a053c81b006a0654a46862f0e7500e640d871313165cec01c80312cb5016e40d80350a961cec388805b07e641c466f821b044606f40e980b9066610ac4e2801e814b2d645b1856b16a1028e21682c12c3e0b14ad440838c7e1904720405b8e761ccc37995a88073020c153944b1036177cb979159023215447f686af029e0b94119400f8c5601dc3098b870c4e16e440d8045001e00e476e8eb51cae3b3c2ad945129422474772890d15ee55dc74385311dd500e6022881b0b72176c2ec86130c4e18ac03b800f00b6028c05380390e75028e2dc959d0f36028c6ef8db928a22474486858f092e1cfc754801d0186398a051c73b0072371c2dc879b0146030c24b935d12164e249938e02807302540548b8722b2020c36682a500723cfc35a845d040d028e3cd85b912aa028c3d3870d12123832051c4b901460294a508485282239da052c0a51da5029e75e8dbb1d22528476140a5803a39ea02dc00f0c5601dc31385b9103601145cf8b7317262eac3cd9327294224745d9890d15ee55dc839935c801f18ac03b8045014a0c04052862b00ee189c30985d90b72206c0228ad115ee337c02d8ebd1d8636ec7488c150ab618fc3c18485001e1b9c2b8824912060fcc66888eb0d6a555c52d8da31a7e0b7c3fa405b8fba16e42fa959d0f36377c71f8ed318324c5c0078375047a092439d907119a6153c02d8216814b18ac03b8613170e388a051ced51dc25284727409f844618ea04cc79b0aba51344bf87ed0d4a1aa4a5640818436062203cc6270c5e062203ac7a5285101ce40d870f044651aa038c4452b4e007a036cd731b4e387201cc25d286a00e4247944a80d3094c3e64067846e37ca031c409207901863b480cc80ab011403640518436046a027c631016901261298596808319a477e403f8b2a0ad201ec1b1007500de0b4816f0ac604dc330402399fe33e42fb8d0a803f007c027801f03a2435c07f8040803f008c9448037230e00f48b0811f02ea00fc82a8005009201442b7856900aa4a0c261801f10ae218c4899241028e05742e7837712e227841f68297282d007e01e9161006e461c0ba887711ee007c10791cc803f007c020c62f250d007e020861900464a2402a9283098600f401b918722c2047c946850100c6150c00f8689251d0156011803d00920184028c037230e00f4aea91608093008c9448037230e00f48b0811f02ea01442bc908d0b064a0c024814910b2019cb7f96d900aa4a1a033c037230e00f48b0811f02ea01240a4885d122e008c94480730ba2019c8e682eb0f620a241f694f524c1019e0248037230e00f4b7b91608093008c9448037230e160c941803d00c1008e01b9187007a458408f817520aa001431591cd0092019c9a3820f10e621d442f885512da5a9401185590f0e0ddc1f49661114a0e8c14b928e80cf01a403384cf251d01a631591cd009200dc8c3803d22c205d401f9712807b073401e405585f649fa01ec223239a4a3401a8037230e05dc02881c12352075486b803d01f6072c10788270af221dc43c928300aa20dc0c98037230e014482b821f251e0a74163926123fa0ce4ac24055a51e132c267927f08da4a1a027c0492399010e8a18dda806f02049448043239a012402a83bf09ae063c03c8043239a415cb3c887d02da50dc0239161235200dc01781370272013c85396811d82584400183cb0841015602191cd00920204944818f00f201a4941805500e24a1c260967902da01d48b08037041e00fc4398879277e236c47c97710a8649fc234849f0d164a3a024c10300924a1a040c04300ad01e602191cd00f245840be822300e218ec2d09283250e15e40348043239a050c43988db0f8a570c93f84672ee101e603892870446010c31d85a12506130402a85990b4647340819057025a0eec9a781d524c20ebc86b807523fa00f4bc74075831e010c8e69057030605f493080c522c101c63138043006901ae3138034809303ec07a90d700924472034c043006a13f4111928d286e4a0c28080678c4e4a1a021c1cd22c218ac944862f250e13340338579037a46a40908ab7306e086c0e890d70c5e4a1c07f8223251a019c2bc862b2512133409097492506140402188f70a86210cad7892710de07a427684f3013600140d085fb0df62d8cc5f80808087088c946862f250e019c2bc862b25121334ba492830a0201540c0803f0316232442b8913106e5d2cbe385cf0086123c1c787b12d55019e10d956e80c35d24c1b404b8e420622024c1d10092569408380a5009603ac03086f32849018631381888097569402586bd0dea018428e8a7b24fe019c0e891cc80cf012c03080490016029499a91fd0526569437982cf01ca) (ReplayFast.packedGroup 6 0x8ac2b0800701020012033c0b900ce036486e86df112a028a07cc037006903de05882f080a710fc02940f584560342074c22b1759039e11580d10009038e111946680cf02c403340dda13e342206cd44302a903563ed9518806f035410d85ff006d035610d822b28d2116a066c0d50f2a45441bc84350fb615643c380dd01b203543ca915106f210d42ac96191eb625fc35b9301082e033445e977281b3035410985bd0f2a45441bc84350ab215e411580e301b217c43038a6f0bdd038e8a887870ab203543ca843506f21f6c06ec6a712ce5f4a06cd4c906f210d4b0c8f5b12fe1adc32090952602105c00384472746354a06ad15101b20de421a87db01ba351ca9f898512fe0a3448c8d552fc6035469340dd845638043d18379086a1f6c3c38a6f2a7e5f6c16e85f10be626142238811051a19da06cd15101b2358c45e8d4681b32ff4bb940d5845658e2013d031227e009c8b4403f80ba00fa033c36b00cd034e239803a819f182c09f40cd87de3812062c71504561422061c5b519fd00a60148678817f19043808a7e804b1a0c9ee8931004902f65ed834b186902ee3d282d681730dac8af800a816b003c01c403784564ec436687ad0c5608840e981bd085a05943ae8036803b1e7c00e40b184562072057c6310c5200d2054c5851b95019e033800a814f18f41ec40a5887e06dc1c28c58814708b46f240878e9a1d3c057407d8e42098c060407598ae4e6c03a8c4f18461e749b78707188a26344ed8c4880eb4e6c62797ad2aaa1ff49d28c5118a61e6c622941d1891014e1c2802100a6467c21681ad0009014e1c2802100a60fcc216405383820e141e2805300ea0664007840480eb008404f406984461642010c62700d20084508406980ea01a41c28405054e0f240e6806a80eb189c03a8195006901d60a98a1080d3189c01c405385521d4201ec3c507920a9c0a7976080570a94ab9400596c600145ad802b16c201a43428b5d007a2d940298b57131a043201ec00516b600ac5b080690d0a2d745b18b5516a25e8c5af8485007a34a2034cb63000a2d6c5aa8a1716a100ae03a8b5116aa00145ad8b6316be00ac6a88b52805700ac5888b5f0dfe2d445aa800516b612145b1877f135226944438b6529561fec50b8745130e26144bf86930d2a4484475894912024b644c684fb16ae15643cd838106b228249b885bf0452048c1cb844d070500ae0158b5300d201d65b18073007101a65a88b55000a2d6c5b18d5116bd00ae0028b5b16aa2d8c5a8888716ca00ac5af8a17224226340ab402b8a9604cc1b0836300b200e2002cb5916a22d8c5aa94ab00ea00145a88b550ab62d8c3bf87db130e2614475802b0e361c543878b5316ba2d7c4e3847b297601a4592402b80ea00144638b5116aa25fc48c93270be2261c4a493cb130a156c03e8819102e2d7c5b0802b16ba22840fa8b2c805717c45a88b630dd62d543bf87db13522694ab3863d00562d4a03ecb5516c61dfc3ed94c900d22d7203ac005160a01d415982af16822c4422a807c80eb00145a88b6316aa01d4223807d162252ac5a88b630dd62d544c3897f0e0a2464bdc8b5c80fb2d8c5a88b550e3a5c545b08b0d16a2138c5aa8edb264e066c2f893ab0a7d01d60028b5109c62d8c5aa807500fa52ac4bf89191db64c9c0cd85f1275501f60028b0516a22d545b18b1100fa401c12994ab162200145a88b630dd6261c38283d116b901f65a88b630dd62d5405287f10be2261c3828b5d0f561c542c882b916bd01d65828b6316aa1dfc5a0831306f62cb2002c00516222d945aa8b630efe2d443fd8b2c800b001403a89c515ce33d2002c08716ca2d442718b6316aa2cb43ce800501463b6cc20819b16a65814a6e871f200e1bd403e40a396aa2d445868b62800b156c3bf87db02be1fc4002819b130a259c1ba94da810f2d945a88b550ab62d8c375877f0fb610c433a87f111222d5c4c28b5300ea10fc5928b2d2ace26345ae407596aa2d8c5b28b510dd622445a987f1130a261c3bf867516ae057c271855b0fb62d0403a8b5d0962549424640758c821c043cc8bc9129501a6ab38b2c80a72d945b18b6129ee2d6201ecb550efe180c2ff8b5916a62d5c8a597e3123e24744178935120226242b883590b72073c40b87a5007a01d45ad403d8dca196c8f3839f06da1f32004c03d0012014c2ed862b01b206b4b0e824280a70b04c2d81a72caa00f4004805300d2002401e85d51ee901ce315807680a716e42ea862b016237a48ce8dc6807b0b04b2a82fd00a608d421681bd0079014e160985b03120b04c2d81a700120b040dd9764807b0b04c2d8188801301a4160803d0eca109c004961d088e1e3c18186db30b659545b28b5b16be06e45b0400980a601a4160985b103a002c00f807305fa59541e5803d0eca10b4213878f047a43fc16781ad00120dfca8981711eea45ac8cc92710a1a48c2004c81d24e6021c0044053858200f43b2950e807b01cc03482fd047a0b04c2d9655007a014c40e9273206261ec13c4053ab420704029403da1fe595417e87e5014619ec33c83cb0462094cad086bf027a11d401e40a38582616cb2a837e80a70b04c2d965505fa43fc0398a11079619ec034823d059e028c0538cb102a200266588fcd103a002c93990e9246645b4bb9903104f2253407e805302fe)))) (q (q (ReplayFast.packedGroup 6 0x362084c7211b59041e1d8801881731c8405c40b5816a0062010c021003103e639081a6807300e400c400f801e0062040c721010101e6390807881e31c841904045808a0062076c16b003103ae8ac8018809b013400c40dfaf9a006204ac0950031037674b801881af31e400c40d392de006202fc05f00310346afa801881631c8405840cf90360062064c711003103063878018817f1bcc00c40b38e420daa056c3670031025e2a5801881230d9400c408f8e660062043c73b003101ee03d843100da25bc8b78087032241da043d7732062394c0478161010d023e65890bf190501ee03d813b20ed01ee8b7898d01125dcc8d69031011e554c4bf92d927360c34223807b1f85023e4c680890de21c442fe90310dd61f94aa9898712fe4b6405f939b055a111c83b8663035a086c27484e718b662ac01d4089995a340c1f58e12810f40c421c8bf307d60372036d031051610d48b840298a9600a2032c00d00c901a61f986b480cb0194c018c4b01ce315c00c8c55183e06b403292e517864bc44bf92d9130a61b46248c230f3a0ddc3fc8c45131a313c3208a67188d01960738019088e01d44c8882b18aa1b7cb0a8c4680c31d1c043404d8e2203b2024c0f90115010611594b680671bec9cd89951292226c18f86ab063a032c1848721303a0102018c0911c4500be83480488057086c03b401d8436015200ccde5000a006470d877f1bfe3874682879d003a06b40178dd500a200ac6288df3089e26347088a05273a0dd4376949117e100be2ad8e1b30825934417844713124f6cc018bf125e232ba015c8bd1c3500766828e1d0f3a37fc70d8d7300da0d0a00cc00501ce08ac06085b90c0e532400c8dff169637547088037003a37ca00ad33b0166034a009c1931835003600981ad0436040c11180350c4e18a402980d1001a111c00a816101c60804ad280350c4e088c388862901da040c1ff802b0bba45642bc898d005e5dcc7299031228e3cecc1d8d9f08c100be8e587bf005d00ae01a86270c525e2439d4027aee640c489f9147117a0b4200ac21b0206088c01a86270c52003402983ff01a2004c0d680152bb2009c04780890bae064c07581db0062110412e97730036450c1b8401587fe08049a783bf128e45a48d292712396457493680152235009e10d8103044600d43138629001a111c02980d1002606b4aec81f7009a15e401580eb01e20ffc01797731926009c8a3402fa34a472c61991828057086c01a81ad0026040c11186290c4e0034aec804d0ba607dc0298033006200bc06b974f005a076c14484410e76123c85683ff162600acbc584b5210a392c5bf90670f7e4efa026c053226a02342ee80eb1dfe00bc1b4974f0882076a006c21b002606b41028203031e003404680c901be03aa006c21b00a606b49ed82052b4a14ac101934f18b6034400998ab0b461664014800d0eba10bc196919e801b1f94006865680531c4407080ce801b1cecad283ff0e4204ac08580ad01d6148c04b89550052367c0069773227e4e2c8b4400da1a20034933402987fe40c48fb8cb317ea092470640138026086c0814013802653cc2af978d035a5c942298c5b00c20ffc818821b009e075c0ec8035234a472c81d90d112aa189c39895c4802753cc0d697250eca1c4c162816300264db4340828300520764a0d4013809a004ca79855f2f1a06b4b92845318b601841ba875d086201946fd877d1b3e33fc6e7879d0ca901966cf8357086201940348743194501a63be843100d236dc5f28675147a37341f382bf22d101a63ce873c80cb10c43a18cf8809b004ca79855f2f1a06b4b92845318b601841ba85f100d2013403281070bee1fcc8a18be5008a324c51e41078bee3742032c1ad08a6316ca79855f2f1a5c94030978d0abe0c146ef404d858a058c3f2804d00c901a6bc68069195101369b6804d0e5e4ea2034c5f100265e340d6845302c617dc2fa80690412039466040698bee114c62d81071945004e0098713035a5c943b285f106de38142298163021201a46fc41098be215e42f997d50411004e009897f0abe53ccbc681ad2e4a114c62d80611b3e10c43f64107858a058c3f2806526da0394305872f241d004e48c94f30abe5e340d6972508a6316c03087650862004a034c0452ee5004e0098db91bbe37aca2898130c1a452a009c0691c0a15ac00940618eca1d742298713058a618c0f986f127261ba4030846f068d04163518d768207003c01a410188fa15c207fc40f081a281207ec49d29c903ee6d58db30bee364207bd00319d103a638686f30f4e206c01c81b503661f3a071c1f7077e3bb204cc5f5013100de04585d5006e062206fc02f02d900260048cb10176387c3c0800527b66054683844720065dca004c0bb087a56841a480df0be2071400440df9c3e02ecad0819b1b5e380406f93550431037ea6898910efe3a8205dc72101ed028e38c816308a64dac06f8256811708ac071822b0ac203ec303880f01ce4e8c0d593d701d2028c70c821b031216e431390f904fe03fc04580bb1a49022e07f826f0116363c1098e5e8117251c04580fc81ff35c46a982131d4902ee69d801d017503f691892290a0248b207dc22b01f6088c9d140fb81462e9c051822b27ae15840748bbb163e2ed45c08b9b01f624ec4a28d0481f717cc97a8b8e8147) (q (ReplayFast.packedGroup 6 0x37f401285ab1bf638043c480f9280500ee4a480090dbe381437d872b06922634002803b26e20fbc05180c6807738143ce8022806f25fc96c80c2803b002436f800d2c2a25fc96c85f129ce030c702400b80121b7cb0a897f25b200747029145001617c42fe84288017007470286fb228a297c531800d0a7614cc00486df2c2a26144998901130e25243bf8037131a1c5c6f6879b0ab2001410d804b0b7212b41c094e30ae637ec278803b0162380489a808d0f7a4d640bf820d0e4a068c00590b922f2222a01dc7172eaa5d74a00829f241e036c02c4037803a381400486df2c2a25fc96c8987279637f49e380371eea37b410d82db009601cc70040378012001410d804b00aa16e49618e00803b003429a80090dbe58544bf8919130a1f6ca73977709c631cc01b8ddb007600f470b861d003a010a024c21b0009010e0508a8b0ab62404004800d0efe3dd46fc821b2ffe012c0948415045e16e408097b0807b00244c6802b1ee900eebb98037801a002436f961512fe2464bbb819b29ce17c42ad853525b2261449989010efe2564002821b009616e42b8847b00ee02c401b85d30bae00ec6eb879125863c8c86a8dd3088e1c943d782050406002c1df867f1e7d00ee10d898d08f200f422382052e52038401d403d80123c8c0d28e128077086c22398ab03e200ea01bc0b10436012c2dc80091b9a37d489a87911e4643542238725040a5ca4084800a80433f4c5fb40099c06008471180091bee1beca118991271200347a88de88013002400ec01d000900863f98020801300240738538801337a470f8e230f221bec05880431e4661c401b84470be237dc70187f91bb2001401e8979131a4f2c70a866f01b2002408240439bd2388c4c98933008637dc024803d9c3e1de43c880570b72263401e87b880af0204002404993224e24701850f1c45010e6f48e230df6003401b899127123d447014037a846380a010ce23000f001c01b8020801b00140068dc901ea00fc03e8808801b00340024013802601a2006c049001a00146e38057088e0124c0193db008636e43bf8c7d12fe246402e80511b7236f4c208db680bb015c3f98b2680af36e402b8dbd1b8e1dfc2fa85f71b76400c0d28d17131a343202bc0fd1b8d012667b8d651b8e01245fe8ca0809333dc0248d6508960dec3ce82531b8e1f746dc877f101201146dd86a10ab22f8c0748ae7010637044b28701132220042fa8dbc80933594225879d1b8e4dc436f899113ea36e2021cca121ca371a020d23d01d5005e24284f4800f001c00b800480430014062802101ce01242dc853925860942010c0051c02010c179804118c6181c1158e1f01ce375c272807921d61b7ca1692cd1c2600840bd8de71a0e35d42f082b70efe0dec13e4043818a001c00b403f818208ac0698005008203b400b8627011a44d40438369017e023a019c085008500260048029ac3a0012004c009004f003400240219b8a379ca278e008013039cbb980090cca009c01090031a0d009e01080090cca13ba004c029004e3b6472a8d61007e17c42fa85f7000a37d474193db0abe0194133898d088e00240198ee8807f1e7476c86fb270e3ac2013c0010052009c3bd86fb000a4f6c10d844700ae46ba01ec6891c2900a60738e22804f32cc65880e7004244644bf92d91e4632d2010c44727b6001200cc1312c2a1dfc2ad9860802b00440384013887e0082008c005003200440138013005203e400a402981f2019405986df088e03c4005834b179a59a44c8882b2c2a08e200ac0b3017a002a009c0f9000a004400c80270052086c00a8533006a00fc30280e50a524ea426b805d00ee038c89a808d0402004c0e3803c807f0014229802e802b004400284530032009c0148015005f33946bc8d6d1ace35a43ce94b2802b001410d860501ca00d403c8077211e14a49d4920f01c644d404684d70dae42d4100888b314605340d48014805301e401f860108a61b7c2238029259a007404086710fce25fc96c802f01f63c8c077402f81ca1c7c017403f8c02114c22382530a66007404086711aca14d403093a901ca41a401f402f8a52167c017406181ee3652014c01d0161009e00880050052114c6bb401180220064711802705661b8c00887e1088e1bec70180671bb213942fb8ee7132a252c3a0806080cf111c70186fb1b8e39d470a898d1bd20b0c6fb402981f20362013cbf5002300640088bf700320044223826b06f6342a008c6fb088e004436f8447179a59a44c8882b2c2a2f9a00cc00508b201f405d80b101b21b7c0738239000a0bcc059800b21ba02e40338a3b018a44644c393cb1292029a000d0310cca000483b80f500da1fac4bf930122a200648b882d13022394c66a808a8033451c8189151019a45c2000d773228e40c43328027227e46b4a6680050be2324c000807b131a00a46838089088e1c040d2983d003209e2014c027228e000410d98ab227e156cbb990310cca46b4a668c93131a022403d8d0702160de41c9839122e21fac0d693db00a2261c62d8205179a308c33982e10051042e81886650fb654f4504898504f2624400c407b86ee0fac5fe8a051aea113c0288c52803301ec00c402980520062034c0690031040e0818018801b003400c40678e42019a029c053003103a60748018806f1c8401b40d98e42) (ReplayFast.packedGroup 5 0x174c005401380a6001c0578086800b001c0e8800501561b2c361800308620004081803503aa034482e8fcf00b50016002800701690016003800d015e000401180210a720a3c025877f0ab6004c6ba8ce529ae00bc3fd85f1000a025c9d48c34802702bc0008021051e008c01d8539001a012c00180ff289d0046057800100422d22001c001015e004401080031692004400080af00420a3c01180990025000e0038011000202bc010828f0046003400986eb009622442b5815f015200142f8819b0192025c4c6821b006a00f425680470b46166423c85271d4e000a009c001015e004400f843f0a7100460038011002a005c02280310056010a008c00700020114067800d04a60014009802b1c0637dc00e84e30f3617d401b891d105e24344cb80dd1c2a004474540018036001c05a8007004e0e3c027805300020ffc0388007010e041c01f805080a718bc0354051804a499201bc55d0bcd004e00380128043001c1c28053087e02940098020803b56742ad8e9080231d5c01b801c801700440054033802200ca017c011005d012e00881de80630044018404380223dd201fc01101bd00f60088e9e807700448d640378022018a012c0111899008e008977280430044a6d401d802236d200bc0111c4500566f58011800e00fa005c00d09b6088c0e2804d0066002695890e709e24b32003c007001637ac00486fb001600346ef8a532292199c0028ddd043626346f1829500aa379a005c00d00121b7cb0a897f004a539c96c80150046001410d800b005e320403b97728017002400680250dbe58544bf89192eee066c00595312b420042005c0090dbe002c0069615130e252400a809d0e560d2401294e7000a008c019855b130a1dfc00d80d5002e4e343fd8dd30146311200bc21b00aa5dca00ac00d00121b7cb0a898711d6002c0128ccf08f6138c00b897f12325ddcbe7855b003a13f405b819b00121b7cb0a897f25b2261c4a4889b000a086c01b803b007a0c2402880e500420b3c07c80148043002436f80f300861cac37d8e0f00425dca021c09b2ca201bc14d969d220100f600486df2c2a261c44d894912fe4b640cd80b7000a00dc01d821b01362614480877f00ea117437f84090e560d2c0e1883f10d6068409085730b72012a01dc0050436066c00486df040a5ca406580750dfe5bf439581c30fb221d41088079239d00de10d84472e523134c0193db00ca14ac75c84311071009600580090dbe58544bf92d9130e252470286fb0e5600946f696df0f3600140199371006e01441f74037888e3f44acc93db1ad9009600486df001a58544c3800b1c0a25fc96c80370076))) (q (ReplayFast.packedGroup 2 0x8429c804b051e1bac00c8093289d00260038013012202b4000800b02a600b402f8005001a02bc11189ff009a174c26d80330011002e0298007002602440018431000a035c0568001005202bc024809f03b601640cd800b012a175c011828f0022009452a817a8017001c0018431000a01240ed80af013e) (q (ReplayFast.packedGroup 1 0x144ff4007800e000400184310026014c1118009015e001404f89ff00fe00e4a7a8041059500160038009000a00340578003086200042dc800f0c56) (ReplayFast.packedGroup 0 0xe000400184310026014c11180af20ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37972 : (runProg 6 (evenMask 217) (s37972,get4 s37972 0) p37972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h91 h96 h110 h112 h116
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u106 := (R u112 (R u110 (R u78 Z2387 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37972 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3237,Z6454,(R u1 Z4 1)⟩,⟨Z753,Z4309,(R Z7545 u64 64),Z753⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5135 u102 102),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u68 Z164 68),Z3491,Z6653,(R u68 Z164 68)⟩,⟨Z966,(R (R (R Z4462 u32 32) u96 96) u126 126),Z7748,Z966⟩,⟨Z1723,(R Z5308 u126 126),Z1723,Z1723⟩,⟨Z2665,Z5746,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z351 4),Z3710,(R Z6944 u116 116),(R u4 Z351 4)⟩,⟨Z1125,(R Z4731 u126 126),Z1125,Z1125⟩,⟨Z1982,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1982,Z1982⟩,⟨(R u53 Z2817 53),Z5970,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3874,(R Z7246 u116 116),(R u4 Z561 4)⟩,⟨(R u57 Z1254 57),(R Z5008 u15 15),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2196,(R (R Z5524 u102 102) u109 109),Z2196,Z2196⟩,⟨(R u57 Z2953 57),Z6238,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3319,Z6502,(R u65 Z21 65)⟩,⟨(R u112 (R u78 Z797 78) 112),(R Z4350 u91 91),Z7598,(R u112 (R u78 Z797 78) 112)⟩,⟨Z1475,(R Z5208 u91 91),Z1475,Z1475⟩,⟨(R u112 Z2488 112),(R (R Z5651 u32 32) u96 96),(R u112 Z2488 112),(R u112 Z2488 112)⟩⟩,⟨⟨(R u1 Z192 1),Z3550,Z6716,(R u1 Z192 1)⟩,⟨(R u68 Z1002 68),Z4536,Z7797,(R u68 Z1002 68)⟩,⟨Z1789,(R (R (R Z5340 u32 32) u96 96) u102 102),Z1789,Z1789⟩,⟨Z2691,(R Z5776 u106 106),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z392 1),Z3739,Z7010,(R u1 Z392 1)⟩,⟨Z1152,(R Z4934 u15 15),Z1152,Z1152⟩,⟨Z2016,(R (R Z5456 u91 91) u109 109),Z2016,Z2016⟩,⟨Z2859,(R Z6026 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4064 u15 15) u91 91),Z7333,(R (R Z620 u14 14) u15 15)⟩,⟨Z1308,(R Z5028 u15 15),Z1308,Z1308⟩,⟨Z2224,Z5556,Z2224,Z2224⟩,⟨(R u57 Z3014 57),Z6306,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3373,Z6546,(R u4 (R u1 Z38 1) 4)⟩,⟨Z873,Z4417,Z7646,Z873⟩,⟨(R u78 Z1534 78),Z5232,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5693 u102 102),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z254 u14 14),Z3596,Z6812,(R Z254 u14 14)⟩,⟨(R u117 Z1058 117),Z4604,(R Z7830 u116 116),(R u117 Z1058 117)⟩,⟨(R u4 Z1825 4),Z5364,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2739 117),Z5802,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z440,Z3793,Z7042,Z440⟩,⟨Z1178,(R (R (R Z4966 u15 15) u32 32) u96 96),Z1178,Z1178⟩,⟨Z2053,(R (R Z5482 u91 91) u109 109),Z2053,Z2053⟩,⟨(R u57 Z2916 57),Z6090,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4138 u32 32) u96 96),(R Z7433 u64 64),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1335,(R Z5055 u15 15),Z1335,Z1335⟩,⟨Z2252,(R (R (R Z5593 u32 32) u96 96) u102 102),Z2252,Z2252⟩,⟨(R Z3078 u64 64),Z6354,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3424,Z6582,(R u4 Z145 4)⟩,⟨Z914,(R (R (R Z4438 u32 32) u96 96) u109 109),(R Z7696 u64 64),Z914⟩,⟨(R Z1603 u96 96),(R Z5260 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2608 u116 116),(R Z5714 u106 106),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z322,Z3647,(R Z6872 u116 116),Z322⟩,⟨Z1098,Z4676,Z1098,Z1098⟩,⟨(R u53 Z1874 53),Z5412,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),(R Z5855 u126 126),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z520,Z3830,(R Z7136 u64 64),Z520⟩,⟨Z1215,(R (R (R Z4988 u15 15) u32 32) u96 96),Z1215,Z1215⟩,⟨(R u121 Z2123 121),(R (R Z5506 u91 91) u126 126),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),Z6150,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z734,Z4242,(R Z7487 u64 64),Z734⟩,⟨Z1364,(R Z5107 u109 109),Z1364,Z1364⟩,⟨Z2308,(R (R (R Z5611 u32 32) u96 96) u106 106),Z2308,Z2308⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6409,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3257,Z6469,(R u1 Z8 1)⟩,⟨Z757,(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7565 u64 64),Z757⟩,⟨Z1447,Z5145,Z1447,Z1447⟩,⟨Z2444,(R (R Z5639 u32 32) u96 96),Z2444,Z2444⟩⟩,⟨⟨(R u68 Z168 68),Z3498,(R Z6669 u64 64),(R u68 Z168 68)⟩,⟨Z970,(R (R Z4466 u32 32) u96 96),(R Z7762 u64 64),Z970⟩,⟨Z1735,(R Z5318 u91 91),Z1735,Z1735⟩,⟨Z2671,(R Z5755 u106 106),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z365 68),Z3716,Z6962,(R u68 Z365 68)⟩,⟨Z1129,(R (R Z4911 u15 15) u106 106),Z1129,Z1129⟩,⟨Z1990,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),Z1990,Z1990⟩,⟨(R u53 Z2821 53),Z5982,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3878,(R Z7264 u64 64),(R u68 Z574 68)⟩,⟨(R u121 Z1271 121),(R (R Z5012 u15 15) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2206,(R Z5531 u102 102),Z2206,Z2206⟩,⟨(R u121 Z2974 121),Z6254,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3327,Z6514,(R u65 Z25 65)⟩,⟨(R u1 Z819 1),(R (R Z4364 u91 91) u126 126),(R Z7617 u64 64),(R u1 Z819 1)⟩,⟨Z1496,(R Z5213 u91 91),Z1496,Z1496⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z5660 u102 102),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3570,(R Z6730 u64 64),(R u65 Z207 65)⟩,⟨(R u68 Z1013 68),(R Z4554 u106 106),Z7805,(R u68 Z1013 68)⟩,⟨Z1799,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1799,Z1799⟩,⟨(R u53 Z2724 53),(R (R Z5781 u106 106) u126 126),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3756,Z7017,(R u1 Z404 1)⟩,⟨Z1156,(R (R Z4944 u15 15) u109 109),Z1156,Z1156⟩,⟨Z2025,(R (R Z5462 u91 91) u126 126),Z2025,Z2025⟩,⟨(R Z2881 u64 64),Z6042,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4071 u15 15) u32 32) u96 96),(R Z7361 u64 64),(R u78 Z626 78)⟩,⟨Z1316,(R (R Z5033 u15 15) u109 109),Z1316,Z1316⟩,⟨Z2234,(R Z5562 u109 109),Z2234,Z2234⟩,⟨(R u121 Z3028 121),Z6318,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3382,Z6558,(R u68 (R u65 Z64 65) 68)⟩,⟨Z882,(R (R (R Z4422 u32 32) u96 96) u102 102),(R Z7651 u64 64),Z882⟩,⟨Z1564,(R (R Z5238 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5697 u102 102),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z277 u102 102),Z3620,Z6826,(R Z277 u102 102)⟩,⟨(R u117 Z1067 117),Z4612,(R Z7836 u64 64),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),(R Z5378 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2743 117),Z5810,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3799,Z7077,(R Z462 u14 14)⟩,⟨Z1182,(R (R Z4971 u15 15) u109 109),Z1182,Z1182⟩,⟨Z2062,(R (R (R Z5486 u91 91) u109 109) u126 126),Z2062,Z2062⟩,⟨(R u57 Z2921 57),Z6110,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4184 u126 126),Z7439,(R u78 Z689 78)⟩,⟨Z1339,(R Z5076 u102 102),Z1339,Z1339⟩,⟨(R Z2264 u48 48),(R (R (R Z5597 u32 32) u96 96) u102 102),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3094,Z6366,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3430,Z6606,(R u4 Z152 4)⟩,⟨Z922,(R (R Z4447 u32 32) u96 96),(R Z7717 u64 64),Z922⟩,⟨(R u1 Z1663 1),(R Z5268 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z5721,Z2613,Z2613⟩⟩,⟨⟨Z329,Z3674,(R (R Z6883 u64 64) u116 116),Z329⟩,⟨Z1105,Z4684,Z1105,Z1105⟩,⟨(R u117 Z1913 117),(R Z5420 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2760 53),(R Z5866 u126 126),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z540 u91 91),Z3839,(R Z7162 u64 64),(R Z540 u91 91)⟩,⟨(R Z1229 u96 96),(R (R (R Z4992 u15 15) u102 102) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2140,(R (R (R Z5511 u32 32) u96 96) u106 106),Z2140,Z2140⟩,⟨(R u121 Z2941 121),Z6170,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z740,(R Z4256 u91 91),Z7495,Z740⟩,⟨Z1396,(R (R Z5118 u32 32) u96 96),Z1396,Z1396⟩,⟨(R Z2318 u46 46),(R (R (R (R Z5615 u32 32) u96 96) u106 106) u126 126),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3180 u64 64),Z6416,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3261,Z6474,(R u1 Z12 1)⟩,⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4326 u91 91),(R Z7576 u116 116),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1455,(R Z5154 u106 106),Z1455,Z1455⟩,⟨(R Z2453 u109 109),(R (R Z5643 u32 32) u96 96),(R Z2453 u109 109),(R Z2453 u109 109)⟩⟩,⟨⟨(R u68 Z172 68),Z3505,Z6678,(R u68 Z172 68)⟩,⟨(R u4 Z980 4),(R Z4480 u102 102),Z7773,(R u4 Z980 4)⟩,⟨(R Z1762 u106 106),(R Z5324 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2677,(R (R Z5759 u106 106) u126 126),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z372 68),Z3726,(R Z6970 u64 64),(R u68 Z372 68)⟩,⟨Z1135,(R (R (R Z4924 u15 15) u32 32) u96 96),Z1135,Z1135⟩,⟨Z2001,(R (R Z5445 u91 91) u102 102),Z2001,Z2001⟩,⟨(R u117 Z2835 117),Z5990,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3882,Z7280,(R u68 Z586 68)⟩,⟨Z1289,(R (R Z5018 u15 15) u106 106),Z1289,Z1289⟩,⟨Z2212,Z5539,Z2212,Z2212⟩,⟨(R u57 Z3000 57),Z6270,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3341,(R Z6530 u64 64),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4380,(R Z7631 u64 64),(R u65 Z840 65)⟩,⟨Z1500,(R Z5219 u91 91),Z1500,Z1500⟩,⟨(R u112 (R u110 Z2496 110) 112),(R (R (R Z5664 u102 102) u106 106) u109 109),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩⟩,⟨⟨(R u65 Z214 65),Z3581,Z6758,(R u65 Z214 65)⟩,⟨(R u53 Z1030 53),(R Z4568 u106 106),(R Z7816 u64 64),(R u53 Z1030 53)⟩,⟨Z1808,(R (R Z5349 u32 32) u96 96),Z1808,Z1808⟩,⟨(R u53 Z2728 53),(R (R Z5786 u106 106) u126 126),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3776,(R Z7025 u116 116),(R u65 Z421 65)⟩,⟨Z1161,(R (R Z4955 u15 15) u91 91),Z1161,Z1161⟩,⟨Z2029,(R (R Z5469 u91 91) u106 106),Z2029,Z2029⟩,⟨Z2905,Z6058,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4084 u15 15) u106 106),(R Z7387 u64 64),(R u78 Z633 78)⟩,⟨Z1325,(R Z5044 u15 15),Z1325,Z1325⟩,⟨Z2238,Z5576,Z2238,Z2238⟩,⟨Z3052,Z6329,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3390,(R Z6565 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z889,(R (R Z4428 u32 32) u96 96),(R Z7666 u64 64),Z889⟩,⟨(R (R Z1577 u15 15) u32 32),(R (R Z5243 u32 32) u96 96),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2573,(R Z5702 u102 102),Z2573,Z2573⟩⟩,⟨⟨(R Z303 u15 15),Z3633,(R Z6838 u64 64),(R Z303 u15 15)⟩,⟨Z1077,(R Z4628 u109 109),(R Z7847 u64 64),Z1077⟩,⟨(R u4 Z1838 4),(R Z5388 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),(R Z5823 u109 109),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3805,Z7108,(R u78 Z472 78)⟩,⟨Z1195,(R (R (R (R Z4979 u15 15) u32 32) u96 96) u102 102),Z1195,Z1195⟩,⟨(R u112 Z2073 112),(R Z5498 u91 91),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z2928 57),Z6122,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4200,(R Z7460 u64 64),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1344,(R (R Z5092 u91 91) u106 106),Z1344,Z1344⟩,⟨(R Z2268 u48 48),(R (R Z5602 u32 32) u96 96),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3101,Z6378,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3446,(R Z6626 u64 64),(R u4 Z156 4)⟩,⟨Z938,(R (R Z4451 u32 32) u96 96),(R Z7731 u64 64),Z938⟩,⟨(R u65 Z1694 65),Z5281,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2635,(R Z5726 u109 109),Z2635,Z2635⟩⟩,⟨⟨Z334,Z3684,Z6911,Z334⟩,⟨Z1115,Z4700,Z1115,Z1115⟩,⟨Z1937,(R Z5427 u91 91),Z1937,Z1937⟩,⟨(R u117 Z2780 117),(R Z5872 u126 126),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z545 u91 91),Z3858,(R Z7201 u64 64),(R Z545 u91 91)⟩,⟨(R Z1233 u96 96),(R (R Z4999 u15 15) u102 102),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2157 u46 46),(R (R Z5516 u32 32) u96 96),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2945 121),Z6193,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z745,(R (R Z4263 u32 32) u96 96),Z7509,Z745⟩,⟨Z1410,(R (R Z5123 u32 32) u96 96),Z1410,Z1410⟩,⟨Z2401,(R (R Z5620 u32 32) u96 96),Z2401,Z2401⟩,⟨(R (R Z3184 u46 46) u64 64),Z6426,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u112 Z3298 112),(R Z6491 u64 64),(R u1 Z16 1)⟩,⟨(R u78 Z785 78),(R Z4334 u91 91),(R Z7586 u116 116),(R u78 Z785 78)⟩,⟨Z1470,(R (R Z5170 u109 109) u126 126),Z1470,Z1470⟩,⟨(R u112 (R u110 Z2484 110) 112),(R (R Z5647 u32 32) u96 96),(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩⟩,⟨⟨(R u1 Z176 1),Z3538,(R Z6702 u116 116),(R u1 Z176 1)⟩,⟨(R u4 Z987 4),(R Z4516 u106 106),Z7788,(R u4 Z987 4)⟩,⟨Z1771,Z5329,Z1771,Z1771⟩,⟨Z2681,(R (R (R Z5766 u106 106) u109 109) u126 126),Z2681,Z2681⟩⟩,⟨⟨(R u68 Z379 68),Z3733,Z6986,(R u68 Z379 68)⟩,⟨Z1143,(R Z4928 u15 15),Z1143,Z1143⟩,⟨Z2008,(R (R Z5450 u91 91) u102 102),Z2008,Z2008⟩,⟨(R u117 Z2845 117),Z6006,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3886,(R Z7291 u64 64),(R u68 Z592 68)⟩,⟨Z1299,(R Z5023 u15 15),Z1299,Z1299⟩,⟨Z2219,(R Z5548 u106 106),Z2219,Z2219⟩,⟨(R u57 Z3010 57),Z6294,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3355,Z6541,(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z4398,(R Z7642 u64 64),(R u65 Z851 65)⟩,⟨Z1518,(R Z5225 u106 106),Z1518,Z1518⟩,⟨(R u112 Z2500 112),(R Z5679 u102 102),(R u112 Z2500 112),(R u112 Z2500 112)⟩⟩,⟨⟨Z244,Z3589,(R Z6792 u64 64),Z244⟩,⟨(R u53 Z1039 53),(R (R Z4584 u106 106) u126 126),(R Z7821 u116 116),(R u53 Z1039 53)⟩,⟨Z1816,(R Z5357 u102 102),Z1816,Z1816⟩,⟨(R u53 Z2735 53),(R Z5792 u109 109),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3784,(R Z7034 u116 116),(R u65 Z428 65)⟩,⟨Z1172,(R (R Z4961 u15 15) u91 91),Z1172,Z1172⟩,⟨Z2040,(R Z5476 u91 91),Z2040,Z2040⟩,⟨Z2909,Z6074,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z680 78),(R Z4106 u15 15),Z7417,(R u78 Z680 78)⟩,⟨Z1329,(R (R Z5049 u15 15) u126 126),Z1329,Z1329⟩,⟨Z2242,(R (R (R (R Z5588 u32 32) u96 96) u102 102) u106 106),Z2242,Z2242⟩,⟨(R Z3073 u64 64),(R Z6342 u116 116),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3417,Z6570,(R u68 (R u65 Z116 65) 68)⟩,⟨Z903,(R (R (R Z4432 u32 32) u96 96) u106 106),(R Z7681 u64 64),Z903⟩,⟨Z1599,(R Z5249 u102 102),Z1599,Z1599⟩,⟨Z2582,(R Z5708 u106 106),Z2582,Z2582⟩⟩,⟨⟨Z315,Z3641,(R Z6855 u64 64),Z315⟩,⟨Z1087,(R Z4640 u109 109),Z1087,Z1087⟩,⟨(R u68 Z1857 68),Z5405,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),(R (R Z5835 u109 109) u126 126),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3826,Z7123,(R Z514 u15 15)⟩,⟨(R Z1208 u32 32),(R (R (R (R Z4983 u15 15) u32 32) u96 96) u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u57 Z2086 57),(R Z5502 u91 91),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2932 121),Z6134,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4212,(R Z7473 u64 64),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1350,(R Z5099 u91 91),Z1350,Z1350⟩,⟨(R u112 Z2285 112),(R (R (R Z5606 u32 32) u96 96) u126 126),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3105,(R Z6398 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3472,Z6642,(R u68 Z160 68)⟩,⟨Z944,(R (R Z4458 u32 32) u96 96),(R Z7739 u116 116),Z944⟩,⟨Z1706,(R (R Z5290 u109 109) u126 126),Z1706,Z1706⟩,⟨(R Z2660 u116 116),Z5738,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u4 Z341 4),Z3692,Z6934,(R u4 Z341 4)⟩,⟨Z1119,(R Z4716 u126 126),Z1119,Z1119⟩,⟨(R Z1949 u46 46),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2807 53),Z5954,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3862,Z7227,(R u4 Z554 4)⟩,⟨(R u57 Z1242 57),(R Z5003 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R (R Z5520 u32 32) u96 96),Z2189,Z2189⟩,⟨(R u57 Z2949 57),Z6214,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z749,Z4291,Z7522,Z749⟩,⟨Z1435,(R Z5127 u102 102),Z1435,Z1435⟩,⟨Z2418,(R (R Z5624 u32 32) u96 96),Z2418,Z2418⟩,⟨(R Z3232 u64 64),(R Z6446 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3244,Z6455,(R u1 Z5 1)⟩,⟨Z754,Z4311,(R Z7551 u64 64),Z754⟩,⟨(R Z1444 u91 91),(R Z5137 u102 102),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u112 Z2435 112),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u68 Z165 68),Z3493,Z6654,(R u68 Z165 68)⟩,⟨(R Z967 u91 91),(R (R (R Z4463 u32 32) u96 96) u126 126),(R Z7753 u64 64),(R Z967 u91 91)⟩,⟨Z1726,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1726,Z1726⟩,⟨Z2667,(R Z5750 u126 126),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z352 4),Z3712,(R Z6945 u64 64),(R u4 Z352 4)⟩,⟨Z1126,(R Z4732 u126 126),Z1126,Z1126⟩,⟨Z1984,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z5974,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3875,(R Z7247 u64 64),(R u4 Z563 4)⟩,⟨Z1256,(R Z5009 u15 15),Z1256,Z1256⟩,⟨Z2198,(R Z5526 u102 102),Z2198,Z2198⟩,⟨(R u57 Z2954 57),Z6242,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3321,Z6506,(R u65 Z22 65)⟩,⟨(R u112 (R u78 Z799 78) 112),(R Z4352 u91 91),Z7599,(R u112 (R u78 Z799 78) 112)⟩,⟨Z1478,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1478,Z1478⟩,⟨(R u112 Z2489 112),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨(R u1 Z193 1),Z3555,Z6724,(R u1 Z193 1)⟩,⟨(R u68 Z1004 68),Z4544,Z7800,(R u68 Z1004 68)⟩,⟨Z1790,(R (R Z5341 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2692,(R Z5778 u106 106),Z2692,Z2692⟩⟩,⟨⟨(R u1 Z395 1),Z3741,Z7013,(R u1 Z395 1)⟩,⟨Z1153,(R (R Z4935 u15 15) u126 126),Z1153,Z1153⟩,⟨Z2020,(R Z5458 u91 91),Z2020,Z2020⟩,⟨Z2865,(R Z6028 u64 64),Z2865,Z2865⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4068 u15 15),(R Z7342 u64 64),(R (R Z621 u14 14) u15 15)⟩,⟨Z1310,(R (R Z5030 u15 15) u109 109),Z1310,Z1310⟩,⟨Z2225,(R Z5557 u126 126),Z2225,Z2225⟩,⟨(R u57 Z3015 57),Z6309,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3375,Z6549,(R u4 (R u1 Z39 1) 4)⟩,⟨Z875,Z4419,Z7647,Z875⟩,⟨(R u78 Z1543 78),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5694 u102 102),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u78 Z256 78),Z3599,Z6819,(R u78 Z256 78)⟩,⟨(R u117 Z1062 117),Z4606,(R Z7831 u64 64),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),(R Z5365 u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2740 117),(R Z5805 u126 126),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z450,Z3794,(R Z7052 u64 64),Z450⟩,⟨Z1179,(R (R Z4967 u15 15) u102 102),Z1179,Z1179⟩,⟨(R Z2055 u48 48),(R (R Z5483 u91 91) u109 109),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2917 57),(R Z6094 u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4140 u32 32) u96 96),Z7435,(R u78 Z686 78)⟩,⟨Z1336,(R (R Z5060 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2256,(R (R (R Z5594 u32 32) u96 96) u102 102),Z2256,Z2256⟩,⟨Z3084,Z6358,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3425,Z6590,(R u4 Z146 4)⟩,⟨Z915,(R (R (R Z4439 u32 32) u96 96) u109 109),Z7700,Z915⟩,⟨(R (R Z1604 u91 91) u96 96),Z5263,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2609 u116 116),(R (R Z5715 u106 106) u126 126),(R Z2609 u116 116),(R Z2609 u116 116)⟩⟩,⟨⟨Z323,Z3649,(R Z6873 u64 64),Z323⟩,⟨Z1101,Z4680,Z1101,Z1101⟩,⟨(R u53 Z1879 53),(R Z5417 u126 126),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2757 53),Z5856,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z523,Z3833,Z7142,Z523⟩,⟨Z1218,(R (R (R (R Z4989 u15 15) u32 32) u96 96) u126 126),Z1218,Z1218⟩,⟨(R u121 Z2125 121),(R Z5507 u91 91),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),Z6158,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z736,(R Z4248 u126 126),(R (R Z7488 u64 64) u116 116),Z736⟩,⟨Z1365,(R (R (R Z5115 u32 32) u96 96) u102 102),Z1365,Z1365⟩,⟨Z2310,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2310,Z2310⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6410,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3258,Z6470,(R u1 Z9 1)⟩,⟨Z758,(R (R (R Z4319 u32 32) u91 91) u96 96),(R (R Z7566 u64 64) u116 116),Z758⟩,⟨Z1448,(R Z5146 u126 126),Z1448,Z1448⟩,⟨Z2445,(R (R Z5640 u32 32) u96 96),Z2445,Z2445⟩⟩,⟨⟨(R u68 Z169 68),Z3500,(R Z6670 u64 64),(R u68 Z169 68)⟩,⟨(R u4 Z973 4),(R (R Z4467 u32 32) u96 96),(R Z7766 u116 116),(R u4 Z973 4)⟩,⟨Z1736,(R (R Z5319 u91 91) u109 109),Z1736,Z1736⟩,⟨Z2673,(R Z5756 u106 106),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z366 68),Z3718,Z6964,(R u68 Z366 68)⟩,⟨Z1130,(R (R Z4913 u15 15) u109 109),Z1130,Z1130⟩,⟨Z1995,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1995,Z1995⟩,⟨(R u53 Z2822 53),Z5985,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3879,Z7272,(R u68 Z577 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z5013 u15 15) u106 106) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,(R Z5532 u106 106),Z2207,Z2207⟩,⟨(R u121 Z2976 121),Z6258,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3331,Z6522,(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z4368 u91 91),Z7620,(R u1 Z823 1)⟩,⟨Z1497,(R (R Z5214 u91 91) u109 109),Z1497,Z1497⟩,⟨(R u112 (R u110 Z2493 110) 112),(R (R Z5661 u102 102) u126 126),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3574,Z6733,(R u65 Z208 65)⟩,⟨(R Z1018 u116 116),(R Z4556 u106 106),(R Z7806 u116 116),(R Z1018 u116 116)⟩,⟨Z1802,(R (R Z5346 u32 32) u96 96),Z1802,Z1802⟩,⟨(R u53 Z2725 53),(R Z5782 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3757,(R Z7020 u116 116),(R u1 Z405 1)⟩,⟨Z1157,(R Z4949 u15 15),Z1157,Z1157⟩,⟨Z2026,(R (R Z5464 u91 91) u106 106),Z2026,Z2026⟩,⟨(R Z2883 u64 64),Z6046,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z627 78),(R (R (R Z4072 u15 15) u32 32) u96 96),(R Z7369 u64 64),(R u78 Z627 78)⟩,⟨Z1317,(R (R (R Z5034 u15 15) u109 109) u126 126),Z1317,Z1317⟩,⟨Z2235,(R Z5563 u109 109),Z2235,Z2235⟩,⟨(R u121 Z3036 121),Z6322,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3384,(R Z6561 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨Z885,(R (R (R Z4423 u32 32) u96 96) u102 102),(R Z7659 u64 64),Z885⟩,⟨Z1566,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5698 u102 102),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z281,Z3621,(R Z6828 u64 64),Z281⟩,⟨(R u117 Z1069 117),(R Z4616 u126 126),(R Z7840 u116 116),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),(R Z5379 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),(R Z5814 u126 126),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z464,Z3800,(R Z7081 u64 64),Z464⟩,⟨Z1186,(R Z4973 u15 15),Z1186,Z1186⟩,⟨(R u112 Z2064 112),(R Z5494 u91 91),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2922 57),Z6114,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4192,(R Z7443 u64 64),(R u78 Z690 78)⟩,⟨Z1340,Z5087,Z1340,Z1340⟩,⟨(R Z2265 u48 48),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3097,Z6370,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3441,Z6610,(R u4 Z153 4)⟩,⟨Z926,(R (R Z4448 u32 32) u96 96),(R Z7721 u116 116),Z926⟩,⟨Z1680,(R (R Z5269 u106 106) u109 109),Z1680,Z1680⟩,⟨Z2621,Z5722,Z2621,Z2621⟩⟩,⟨⟨Z330,Z3675,Z6895,Z330⟩,⟨Z1108,(R Z4688 u126 126),Z1108,Z1108⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5421 u91 91) u106 106),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u53 Z2761 53),(R Z5868 u126 126),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z541,Z3840,(R Z7171 u64 64),Z541⟩,⟨(R Z1230 u96 96),(R (R Z4993 u15 15) u102 102),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2145,(R (R Z5512 u32 32) u96 96),Z2145,Z2145⟩,⟨(R u121 Z2942 121),Z6174,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z742,Z4260,(R Z7500 u64 64),Z742⟩,⟨Z1398,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1398,Z1398⟩,⟨(R Z2319 u46 46),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6418,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3263,(R Z6486 u116 116),(R u1 Z13 1)⟩,⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4328 u91 91),(R Z7577 u64 64),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1459,(R Z5157 u109 109),Z1459,Z1459⟩,⟨(R u112 (R u110 Z2481 110) 112),(R (R Z5644 u32 32) u96 96),(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩⟩,⟨⟨(R u68 Z173 68),Z3506,(R Z6682 u116 116),(R u68 Z173 68)⟩,⟨(R u4 Z982 4),(R Z4504 u102 102),(R Z7775 u64 64),(R u4 Z982 4)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5326 u91 91),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2678,(R Z5760 u106 106),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z373 68),Z3727,Z6972,(R u68 Z373 68)⟩,⟨Z1136,(R (R Z4925 u15 15) u102 102),Z1136,Z1136⟩,⟨Z2004,(R (R (R Z5446 u91 91) u102 102) u109 109),Z2004,Z2004⟩,⟨(R u117 Z2836 117),Z5994,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3883,(R Z7282 u64 64),(R u68 Z587 68)⟩,⟨Z1290,(R (R (R Z5019 u15 15) u106 106) u126 126),Z1290,Z1290⟩,⟨Z2213,(R Z5540 u126 126),Z2213,Z2213⟩,⟨(R u57 Z3001 57),Z6274,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,Z6533,(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R Z4381 u106 106),(R (R Z7632 u64 64) u116 116),(R u65 Z843 65)⟩,⟨Z1505,(R (R Z5220 u91 91) u126 126),Z1505,Z1505⟩,⟨(R u112 Z2497 112),(R (R Z5668 u102 102) u106 106),(R u112 Z2497 112),(R u112 Z2497 112)⟩⟩,⟨⟨(R u65 Z219 65),Z3583,Z6773,(R u65 Z219 65)⟩,⟨(R u53 Z1032 53),(R Z4570 u106 106),(R (R Z7817 u64 64) u116 116),(R u53 Z1032 53)⟩,⟨Z1813,(R (R (R Z5350 u32 32) u96 96) u126 126),Z1813,Z1813⟩,⟨(R u53 Z2729 53),(R Z5787 u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3778,(R Z7026 u64 64),(R u65 Z422 65)⟩,⟨Z1163,(R (R (R Z4956 u15 15) u91 91) u106 106),Z1163,Z1163⟩,⟨Z2030,(R (R Z5470 u91 91) u106 106),Z2030,Z2030⟩,⟨(R Z2906 u116 116),Z6061,(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z637,(R Z4088 u15 15),(R (R Z7397 u64 64) u116 116),Z637⟩,⟨Z1326,(R (R Z5045 u15 15) u126 126),Z1326,Z1326⟩,⟨Z2239,Z5585,Z2239,Z2239⟩,⟨Z3060,Z6330,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3412,(R Z6566 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z895,(R (R (R Z4429 u32 32) u96 96) u106 106),(R Z7672 u64 64),Z895⟩,⟨Z1593,(R (R Z5244 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2576,(R Z5704 u102 102),Z2576,Z2576⟩⟩,⟨⟨Z304,Z3635,Z6839,Z304⟩,⟨Z1079,(R Z4634 u109 109),(R (R Z7848 u64 64) u116 116),Z1079⟩,⟨(R u68 Z1848 68),(R (R Z5395 u109 109) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),(R (R Z5826 u109 109) u126 126),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3806,Z7112,(R u78 Z478 78)⟩,⟨(R Z1203 u32 32),(R (R (R Z4980 u15 15) u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u112 Z2076 112),(R Z5499 u91 91),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z2929 57),Z6126,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4202 u32 32) u96 96),(R Z7467 u64 64),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1346,(R (R Z5094 u91 91) u109 109),Z1346,Z1346⟩,⟨(R u112 Z2273 112),(R (R Z5603 u32 32) u96 96),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3102 u116 116),Z6390,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3469,(R Z6628 u64 64),(R u4 Z157 4)⟩,⟨Z940,(R (R Z4452 u32 32) u96 96),(R (R Z7732 u64 64) u116 116),Z940⟩,⟨(R u65 Z1698 65),(R Z5283 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2639,(R Z5728 u109 109),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z335 4),Z3689,Z6914,(R u4 Z335 4)⟩,⟨Z1116,(R Z4704 u126 126),Z1116,Z1116⟩,⟨Z1940,(R Z5428 u91 91),Z1940,Z1940⟩,⟨(R u117 Z2783 117),Z5914,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z546,Z3859,Z7220,Z546⟩,⟨(R Z1234 u96 96),(R (R (R Z5000 u15 15) u102 102) u126 126),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2159 u46 46),(R (R Z5517 u32 32) u96 96),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2946,Z6202,Z2946,Z2946⟩⟩,⟨⟨Z746,(R (R Z4264 u32 32) u96 96),(R Z7510 u116 116),Z746⟩,⟨(R Z1415 u32 32),(R (R Z5124 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2412,(R (R Z5621 u32 32) u96 96),Z2412,Z2412⟩,⟨Z3211,Z6430,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u112 Z3307 112),Z6493,(R u1 Z17 1)⟩,⟨(R u112 (R u78 Z788 78) 112),(R Z4335 u91 91),(R Z7595 u116 116),(R u112 (R u78 Z788 78) 112)⟩,⟨Z1471,Z5179,Z1471,Z1471⟩,⟨(R u112 Z2485 112),(R (R (R Z5648 u32 32) u96 96) u126 126),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u1 Z180 1),Z3540,(R Z6706 u64 64),(R u1 Z180 1)⟩,⟨(R u4 Z989 4),Z4520,(R Z7790 u64 64),(R u4 Z989 4)⟩,⟨Z1782,Z5331,Z1782,Z1782⟩,⟨Z2684,(R (R Z5767 u106 106) u109 109),Z2684,Z2684⟩⟩,⟨⟨Z384,Z3735,(R Z6991 u64 64),Z384⟩,⟨Z1146,(R (R Z4929 u15 15) u109 109),Z1146,Z1146⟩,⟨Z2010,(R (R Z5451 u91 91) u102 102),Z2010,Z2010⟩,⟨(R u117 Z2846 117),Z6010,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z599,Z3950,(R (R Z7292 u64 64) u116 116),Z599⟩,⟨Z1300,(R Z5025 u15 15),Z1300,Z1300⟩,⟨Z2221,(R Z5550 u106 106),Z2221,Z2221⟩,⟨(R u57 Z3011 57),Z6298,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,Z6542,(R u65 Z34 65)⟩,⟨Z859,Z4406,Z7643,Z859⟩,⟨(R (R Z1524 u14 14) u32 32),Z5226,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u112 Z2505 112),(R (R Z5681 u102 102) u109 109),(R u112 Z2505 112),(R u112 Z2505 112)⟩⟩,⟨⟨(R Z249 u14 14),Z3591,Z6800,(R Z249 u14 14)⟩,⟨(R u53 Z1041 53),(R Z4586 u106 106),(R Z7822 u64 64),(R u53 Z1041 53)⟩,⟨Z1817,(R Z5360 u102 102),Z1817,Z1817⟩,⟨(R u53 Z2736 53),(R Z5793 u109 109),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3786,(R Z7035 u64 64),(R u65 Z430 65)⟩,⟨Z1174,(R (R Z4963 u15 15) u91 91),Z1174,Z1174⟩,⟨Z2042,(R Z5477 u91 91),Z2042,Z2042⟩,⟨(R Z2910 u116 116),Z6077,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4108 u15 15),(R Z7422 u64 64),(R u78 Z681 78)⟩,⟨Z1330,(R (R Z5052 u15 15) u126 126),Z1330,Z1330⟩,⟨Z2244,(R (R (R Z5589 u32 32) u96 96) u102 102),Z2244,Z2244⟩,⟨(R Z3074 u64 64),(R Z6345 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3418,Z6577,(R u68 (R u65 Z117 65) 68)⟩,⟨Z908,(R (R Z4434 u32 32) u96 96),(R Z7686 u64 64),Z908⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5254 u102 102),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2585,(R (R Z5709 u106 106) u109 109),Z2585,Z2585⟩⟩,⟨⟨Z316,Z3642,Z6857,Z316⟩,⟨Z1088,(R (R Z4644 u109 109) u126 126),Z1088,Z1088⟩,⟨(R u68 Z1859 68),Z5407,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R Z5836 u109 109),Z2753,Z2753⟩⟩,⟨⟨(R Z515 u15 15),Z3827,(R Z7126 u116 116),(R Z515 u15 15)⟩,⟨Z1209,(R (R (R Z4985 u15 15) u32 32) u96 96),Z1209,Z1209⟩,⟨(R u57 Z2089 57),(R Z5503 u91 91),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2933 121),Z6138,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4217,Z7476,(R u78 Z699 78)⟩,⟨Z1352,(R (R Z5102 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u112 Z2287 112),(R (R Z5607 u32 32) u96 96),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6400 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3475,(R Z6646 u116 116),(R u68 Z161 68)⟩,⟨Z950,(R (R Z4459 u32 32) u96 96),(R Z7740 u64 64),Z950⟩,⟨Z1712,Z5302,Z1712,Z1712⟩,⟨(R Z2661 u116 116),(R Z5741 u126 126),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u4 Z345 4),Z3694,Z6939,(R u4 Z345 4)⟩,⟨Z1121,Z4719,Z1121,Z1121⟩,⟨(R Z1950 u46 46),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2808 53),Z5958,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3866,Z7228,(R u4 Z555 4)⟩,⟨(R u57 Z1248 57),(R (R Z5004 u15 15) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2191,(R Z5521 u102 102),Z2191,Z2191⟩,⟨(R u57 Z2950 57),Z6222,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z750,Z4296,Z7528,Z750⟩,⟨Z1436,(R (R Z5130 u102 102) u109 109),Z1436,Z1436⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R (R Z5626 u32 32) u96 96) u109 109),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨(R Z3233 u64 64),(R Z6448 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3247,Z6456,(R u1 Z6 1)⟩,⟨Z755,(R Z4314 u91 91),(R Z7555 u116 116),Z755⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z5138 u106 106),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u68 Z166 68),Z3495,Z6662,(R u68 Z166 68)⟩,⟨(R Z968 u91 91),(R (R (R Z4464 u32 32) u96 96) u126 126),Z7756,(R Z968 u91 91)⟩,⟨Z1729,(R (R Z5315 u91 91) u102 102),Z1729,Z1729⟩,⟨Z2668,Z5751,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z353 4),Z3713,Z6953,(R u4 Z353 4)⟩,⟨Z1127,(R (R (R Z4908 u15 15) u32 32) u96 96),Z1127,Z1127⟩,⟨Z1985,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1985,Z1985⟩,⟨(R u53 Z2819 53),Z5978,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3876,Z7251,(R u4 Z564 4)⟩,⟨(R u121 Z1268 121),(R (R Z5010 u15 15) u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2200,(R Z5529 u102 102),Z2200,Z2200⟩,⟨(R u57 Z2955 57),Z6246,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3323,Z6509,(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4354 u91 91),(R Z7604 u64 64),(R u1 Z814 1)⟩,⟨Z1487,(R Z5211 u91 91),Z1487,Z1487⟩,⟨(R u112 Z2490 112),(R (R Z5653 u102 102) u106 106),(R u112 Z2490 112),(R u112 Z2490 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3563,Z6725,(R u65 Z202 65)⟩,⟨(R u68 Z1008 68),(R Z4548 u126 126),(R Z7801 u116 116),(R u68 Z1008 68)⟩,⟨Z1793,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1793,Z1793⟩,⟨(R u53 Z2721 53),(R Z5779 u106 106),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3750,(R Z7015 u64 64),(R u1 Z396 1)⟩,⟨Z1154,(R (R (R Z4939 u15 15) u32 32) u96 96),Z1154,Z1154⟩,⟨Z2021,(R Z5460 u91 91),Z2021,Z2021⟩,⟨Z2878,Z6030,Z2878,Z2878⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4069 u15 15) u32 32) u96 96),(R Z7352 u64 64),(R (R Z622 u14 14) u15 15)⟩,⟨Z1311,(R (R Z5031 u15 15) u109 109),Z1311,Z1311⟩,⟨Z2230,Z5558,Z2230,Z2230⟩,⟨(R u121 Z3026 121),Z6310,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3376,Z6550,(R u68 (R u65 Z62 65) 68)⟩,⟨Z877,Z4420,Z7649,Z877⟩,⟨(R (R Z1548 u96 96) u126 126),(R (R Z5236 u32 32) u96 96),(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5695 u102 102),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u78 Z262 78),Z3609,Z6821,(R u78 Z262 78)⟩,⟨(R u117 Z1064 117),Z4608,(R (R Z7832 u64 64) u116 116),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),(R Z5376 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2741 117),Z5807,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z456,Z3795,Z7071,Z456⟩,⟨Z1180,(R Z4968 u15 15),Z1180,Z1180⟩,⟨(R Z2056 u48 48),(R (R Z5484 u91 91) u109 109),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2918 57),(R Z6098 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4174,Z7436,(R u110 (R u78 Z687 78) 110)⟩,⟨Z1337,Z5070,Z1337,Z1337⟩,⟨Z2258,(R (R (R Z5595 u32 32) u96 96) u102 102),Z2258,Z2258⟩,⟨Z3088,Z6361,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3427,(R Z6594 u116 116),(R u4 Z147 4)⟩,⟨Z916,(R (R (R Z4440 u32 32) u96 96) u109 109),(R Z7704 u64 64),Z916⟩,⟨(R Z1605 u91 91),(R Z5266 u126 126),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2610 u116 116),(R Z5716 u106 106),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z327,Z3651,(R Z6877 u64 64),Z327⟩,⟨Z1103,Z4682,Z1103,Z1103⟩,⟨(R u53 Z1885 53),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2758 53),(R Z5862 u126 126),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z526,Z3835,(R Z7144 u64 64),Z526⟩,⟨Z1221,(R (R (R Z4990 u15 15) u32 32) u96 96),Z1221,Z1221⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R (R Z5509 u32 32) u96 96) u102 102),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2938 121),(R Z6162 u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z737,Z4252,Z7490,Z737⟩,⟨Z1367,(R (R Z5116 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2313,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2313,Z2313⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6412,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3259,Z6471,(R u1 Z10 1)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z4320 u32 32) u91 91) u96 96),Z7567,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1450,Z5147,Z1450,Z1450⟩,⟨Z2446,(R (R (R Z5641 u32 32) u96 96) u126 126),Z2446,Z2446⟩⟩,⟨⟨(R u68 Z170 68),Z3501,(R Z6671 u64 64),(R u68 Z170 68)⟩,⟨(R u4 Z976 4),(R (R Z4468 u32 32) u96 96),(R Z7767 u64 64),(R u4 Z976 4)⟩,⟨Z1738,(R Z5322 u91 91),Z1738,Z1738⟩,⟨Z2674,(R Z5757 u106 106),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z367 68),Z3719,Z6965,(R u68 Z367 68)⟩,⟨Z1132,(R Z4915 u15 15),Z1132,Z1132⟩,⟨Z1998,(R (R Z5443 u91 91) u102 102),Z1998,Z1998⟩,⟨(R u117 Z2833 117),Z5986,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3880,Z7275,(R u68 Z580 68)⟩,⟨(R u121 Z1280 121),(R (R Z5016 u15 15) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2208,Z5536,Z2208,Z2208⟩,⟨(R u121 Z2981 121),Z6262,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3335,(R Z6526 u116 116),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),(R (R Z4370 u32 32) u96 96),(R Z7622 u64 64),(R u1 Z825 1)⟩,⟨Z1498,(R Z5217 u91 91),Z1498,Z1498⟩,⟨(R u112 (R u110 Z2494 110) 112),(R Z5662 u102 102),(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩⟩,⟨⟨(R u65 Z212 65),Z3575,Z6740,(R u65 Z212 65)⟩,⟨Z1023,(R Z4566 u106 106),(R Z7807 u64 64),Z1023⟩,⟨Z1803,(R (R Z5347 u32 32) u96 96),Z1803,Z1803⟩,⟨(R u53 Z2726 53),(R Z5783 u106 106),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3763,(R Z7021 u64 64),(R u65 Z415 65)⟩,⟨Z1158,(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),Z1158,Z1158⟩,⟨Z2027,(R (R (R Z5465 u91 91) u106 106) u109 109),Z2027,Z2027⟩,⟨Z2895,Z6050,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4076 u15 15) u102 102),(R Z7376 u64 64),(R u78 Z628 78)⟩,⟨Z1319,(R (R Z5035 u15 15) u109 109),Z1319,Z1319⟩,⟨Z2236,(R (R Z5564 u109 109) u126 126),Z2236,Z2236⟩,⟨(R u121 Z3037 121),Z6325,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨Z88,Z3385,(R Z6562 u116 116),Z88⟩,⟨Z887,(R (R (R Z4424 u32 32) u96 96) u102 102),Z7661,Z887⟩,⟨Z1568,(R (R Z5241 u32 32) u96 96),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5699 u102 102),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z291,Z3629,Z6830,Z291⟩,⟨Z1070,Z4619,(R Z7841 u64 64),Z1070⟩,⟨(R u4 Z1836 4),(R Z5381 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),Z5815,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3801,Z7098,(R Z466 u14 14)⟩,⟨Z1189,(R Z4976 u15 15),Z1189,Z1189⟩,⟨(R u112 Z2065 112),(R Z5495 u91 91),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2926 57),Z6118,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4194 u91 91),(R Z7452 u64 64),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1342,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1342,Z1342⟩,⟨Z2266,(R (R Z5599 u32 32) u96 96),Z2266,Z2266⟩,⟨(R Z3099 u116 116),Z6374,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3443,Z6618,(R u4 Z154 4)⟩,⟨Z928,(R (R Z4449 u32 32) u96 96),(R Z7722 u64 64),Z928⟩,⟨(R u65 Z1689 65),(R Z5273 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,(R Z5723 u126 126),Z2623,Z2623⟩⟩,⟨⟨Z332,Z3677,(R Z6900 u64 64),Z332⟩,⟨Z1113,Z4696,Z1113,Z1113⟩,⟨Z1928,(R Z5422 u91 91),Z1928,Z1928⟩,⟨(R u53 Z2762 53),(R Z5869 u126 126),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z543 u91 91),Z3841,(R (R Z7172 u64 64) u116 116),(R Z543 u91 91)⟩,⟨Z1231,(R (R (R Z4994 u15 15) u102 102) u109 109),Z1231,Z1231⟩,⟨Z2151,(R (R (R Z5513 u32 32) u96 96) u109 109),Z2151,Z2151⟩,⟨(R u121 Z2943 121),Z6182,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z743,(R (R Z4261 u32 32) u96 96),Z7502,Z743⟩,⟨Z1403,(R (R Z5121 u32 32) u96 96),Z1403,Z1403⟩,⟨(R Z2320 u46 46),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6422,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3295,(R Z6489 u64 64),(R u1 Z14 1)⟩,⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R (R Z4330 u91 91) u106 106),Z7579,(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1464,(R Z5163 u126 126),Z1464,Z1464⟩,⟨(R u112 (R u110 Z2482 110) 112),(R (R (R Z5645 u32 32) u96 96) u126 126),(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩⟩,⟨⟨(R u68 Z174 68),Z3531,(R Z6685 u64 64),(R u68 Z174 68)⟩,⟨(R u4 Z984 4),(R (R Z4508 u102 102) u126 126),(R Z7781 u64 64),(R u4 Z984 4)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5327 u32 32) u96 96),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2679,(R (R Z5764 u106 106) u109 109),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z377 68),Z3729,Z6976,(R u68 Z377 68)⟩,⟨Z1137,(R Z4926 u15 15),Z1137,Z1137⟩,⟨Z2005,(R (R Z5448 u91 91) u102 102),Z2005,Z2005⟩,⟨(R u117 Z2843 117),Z5998,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3884,(R Z7286 u64 64),(R u68 Z589 68)⟩,⟨Z1294,(R (R Z5020 u15 15) u106 106),Z1294,Z1294⟩,⟨Z2216,Z5541,Z2216,Z2216⟩,⟨(R u57 Z3002 57),Z6282,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,Z6537,(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4388,Z7633,(R u65 Z845 65)⟩,⟨Z1507,(R (R Z5222 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u112 Z2498 112),(R (R Z5669 u102 102) u106 106),(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨Z225,Z3585,Z6781,Z225⟩,⟨(R u53 Z1033 53),(R Z4574 u106 106),Z7818,(R u53 Z1033 53)⟩,⟨Z1814,(R (R Z5351 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u53 Z2731 53),(R (R Z5788 u106 106) u126 126),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3780,Z7028,(R u65 Z424 65)⟩,⟨Z1164,(R (R Z4957 u15 15) u91 91),Z1164,Z1164⟩,⟨Z2033,(R (R Z5473 u91 91) u109 109),Z2033,Z2033⟩,⟨(R Z2907 u116 116),Z6062,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z639,(R (R Z4092 u15 15) u109 109),Z7405,Z639⟩,⟨Z1327,(R Z5047 u15 15),Z1327,Z1327⟩,⟨Z2240,(R Z5586 u126 126),Z2240,Z2240⟩,⟨Z3062,Z6337,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3413,(R Z6567 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z899,(R (R (R Z4430 u32 32) u96 96) u106 106),(R Z7676 u116 116),Z899⟩,⟨Z1594,(R (R (R Z5245 u32 32) u96 96) u126 126),Z1594,Z1594⟩,⟨Z2580,(R (R Z5705 u102 102) u126 126),Z2580,Z2580⟩⟩,⟨⟨(R Z306 u15 15),Z3637,Z6845,(R Z306 u15 15)⟩,⟨Z1081,(R Z4636 u109 109),(R (R Z7852 u64 64) u116 116),Z1081⟩,⟨(R u68 Z1851 68),Z5403,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2750 117),(R (R Z5830 u109 109) u126 126),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3808,(R Z7117 u64 64),(R Z490 u106 106)⟩,⟨Z1205,(R (R (R (R Z4981 u15 15) u32 32) u96 96) u106 106),Z1205,Z1205⟩,⟨(R Z2079 u102 102),(R Z5500 u91 91),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2930 121),Z6129,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R Z4203 u32 32) u96 96),Z7468,(R u110 (R u78 Z696 78) 110)⟩,⟨Z1347,(R Z5097 u91 91),Z1347,Z1347⟩,⟨(R u112 Z2274 112),(R (R Z5604 u32 32) u96 96),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3103 u116 116),(R Z6394 u116 116),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3470,Z6630,(R u4 Z158 4)⟩,⟨Z941,(R (R Z4454 u32 32) u96 96),Z7733,Z941⟩,⟨(R u65 Z1700 65),(R Z5287 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,(R Z5729 u109 109),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z339 4),Z3690,(R Z6916 u64 64),(R u4 Z339 4)⟩,⟨Z1117,Z4708,Z1117,Z1117⟩,⟨(R Z1945 u46 46),(R Z5430 u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2786 117),Z5923,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3860,Z7224,(R u4 Z548 4)⟩,⟨Z1235,(R (R Z5001 u15 15) u102 102),Z1235,Z1235⟩,⟨(R Z2161 u46 46),(R (R Z5518 u32 32) u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2947 57),Z6206,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z747,(R Z4274 u106 106),(R Z7511 u64 64),Z747⟩,⟨Z1418,(R (R (R Z5125 u32 32) u96 96) u126 126),Z1418,Z1418⟩,⟨Z2413,(R (R Z5622 u32 32) u96 96),Z2413,Z2413⟩,⟨Z3230,Z6438,Z3230,Z3230⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3312 u96 96) u126 126),Z6494,(R u1 Z18 1)⟩,⟨(R u112 Z791 112),(R Z4345 u91 91),(R Z7596 u64 64),(R u112 Z791 112)⟩,⟨Z1472,Z5194,Z1472,Z1472⟩,⟨(R u112 Z2486 112),(R (R Z5649 u32 32) u96 96),(R u112 Z2486 112),(R u112 Z2486 112)⟩⟩,⟨⟨(R u1 Z181 1),Z3546,(R (R Z6710 u64 64) u116 116),(R u1 Z181 1)⟩,⟨(R u4 Z990 4),(R Z4524 u109 109),(R Z7795 u64 64),(R u4 Z990 4)⟩,⟨Z1787,(R Z5332 u109 109),Z1787,Z1787⟩,⟨Z2689,(R Z5774 u106 106),Z2689,Z2689⟩⟩,⟨⟨Z387,Z3737,(R Z7000 u64 64),Z387⟩,⟨Z1150,(R Z4932 u15 15),Z1150,Z1150⟩,⟨Z2012,(R (R (R Z5452 u91 91) u102 102) u126 126),Z2012,Z2012⟩,⟨(R u117 Z2847 117),Z6018,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z618,Z3963,Z7301,Z618⟩,⟨Z1302,(R Z5026 u15 15),Z1302,Z1302⟩,⟨Z2222,(R Z5551 u109 109),Z2222,Z2222⟩,⟨(R u57 Z3012 57),Z6302,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3359,Z6544,(R u4 (R u1 Z36 1) 4)⟩,⟨Z864,Z4410,Z7644,Z864⟩,⟨Z1531,(R Z5227 u109 109),Z1531,Z1531⟩,⟨Z2507,(R (R Z5683 u102 102) u109 109),Z2507,Z2507⟩⟩,⟨⟨(R Z250 u14 14),Z3593,Z6803,(R Z250 u14 14)⟩,⟨(R u117 Z1053 117),Z4599,Z7824,(R u117 Z1053 117)⟩,⟨Z1818,(R Z5362 u102 102),Z1818,Z1818⟩,⟨(R u117 Z2737 117),(R (R Z5794 u109 109) u126 126),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3787,(R (R Z7036 u64 64) u116 116),(R u65 Z431 65)⟩,⟨Z1176,(R (R (R Z4964 u15 15) u91 91) u126 126),Z1176,Z1176⟩,⟨Z2046,(R Z5478 u91 91),Z2046,Z2046⟩,⟨(R Z2911 u116 116),Z6078,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4112 u15 15),Z7424,(R u110 (R u78 Z682 78) 110)⟩,⟨Z1331,(R Z5053 u15 15),Z1331,Z1331⟩,⟨Z2245,(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),Z2245,Z2245⟩,⟨(R Z3075 u64 64),(R Z6346 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3420,Z6578,(R u68 (R u65 Z118 65) 68)⟩,⟨Z911,(R (R Z4436 u32 32) u96 96),(R (R Z7687 u64 64) u116 116),Z911⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5257 u102 102),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2606,(R Z5711 u106 106),Z2606,Z2606⟩⟩,⟨⟨Z317,Z3644,(R Z6861 u116 116),Z317⟩,⟨Z1090,(R Z4648 u109 109),Z1090,Z1090⟩,⟨(R u68 Z1862 68),Z5408,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),(R (R Z5837 u109 109) u126 126),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z517,Z3828,(R Z7127 u64 64),Z517⟩,⟨Z1211,(R (R (R Z4986 u15 15) u32 32) u96 96),Z1211,Z1211⟩,⟨(R u57 Z2095 57),(R (R Z5504 u91 91) u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2934 121),Z6142,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z732,Z4219,(R Z7478 u64 64),Z732⟩,⟨Z1358,(R Z5103 u102 102),Z1358,Z1358⟩,⟨(R Z2292 u106 106),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6402,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3488,(R Z6650 u64 64),(R u68 Z162 68)⟩,⟨Z956,(R (R Z4460 u32 32) u96 96),Z7745,Z956⟩,⟨Z1717,Z5303,Z1717,Z1717⟩,⟨(R Z2662 u116 116),Z5742,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u4 Z346 4),Z3696,Z6940,(R u4 Z346 4)⟩,⟨Z1123,(R Z4724 u126 126),Z1123,Z1123⟩,⟨Z1977,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1977,Z1977⟩,⟨(R u53 Z2809 53),Z5962,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3868,(R Z7237 u64 64),(R u4 Z557 4)⟩,⟨(R u57 Z1250 57),(R Z5006 u15 15),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2194,(R (R Z5522 u102 102) u106 106),Z2194,Z2194⟩,⟨(R u57 Z2951 57),(R Z6226 u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z751,Z4298,(R Z7530 u64 64),Z751⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5132 u102 102),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R Z3234 u64 64),Z6450,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3256,Z6462,(R u1 Z7 1)⟩,⟨Z756,(R (R (R Z4317 u32 32) u91 91) u96 96),(R Z7556 u64 64),Z756⟩,⟨(R Z1446 u96 96),(R Z5140 u109 109),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u112 Z2437 112),(R (R Z5638 u32 32) u96 96),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u68 Z167 68),Z3496,(R Z6666 u116 116),(R u68 Z167 68)⟩,⟨(R Z969 u91 91),(R (R Z4465 u32 32) u96 96),(R Z7758 u64 64),(R Z969 u91 91)⟩,⟨Z1734,(R Z5316 u91 91),Z1734,Z1734⟩,⟨Z2669,(R Z5752 u126 126),Z2669,Z2669⟩⟩,⟨⟨(R u68 Z361 68),Z3715,(R Z6958 u64 64),(R u68 Z361 68)⟩,⟨Z1128,(R (R Z4909 u15 15) u102 102),Z1128,Z1128⟩,⟨Z1986,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z5981,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3877,(R Z7256 u64 64),(R u4 Z566 4)⟩,⟨(R u121 Z1270 121),(R Z5011 u15 15),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2202,(R (R Z5530 u102 102) u126 126),Z2202,Z2202⟩,⟨(R u57 Z2956 57),Z6253,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3325,Z6510,(R u65 Z24 65)⟩,⟨(R u1 Z817 1),(R Z4358 u91 91),Z7615,(R u1 Z817 1)⟩,⟨Z1495,(R (R Z5212 u91 91) u106 106),Z1495,Z1495⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z5659 u102 102),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3566,Z6728,(R u65 Z206 65)⟩,⟨(R u68 Z1010 68),Z4552,(R Z7802 u64 64),(R u68 Z1010 68)⟩,⟨Z1796,(R (R Z5343 u32 32) u96 96),Z1796,Z1796⟩,⟨(R u53 Z2722 53),(R Z5780 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3753,Z7016,(R u1 Z398 1)⟩,⟨Z1155,(R Z4941 u15 15),Z1155,Z1155⟩,⟨Z2024,(R Z5461 u91 91),Z2024,Z2024⟩,⟨(R Z2880 u64 64),Z6034,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4070 u15 15) u32 32) u96 96),Z7356,(R (R Z623 u14 14) u15 15)⟩,⟨Z1313,(R (R Z5032 u15 15) u109 109),Z1313,Z1313⟩,⟨Z2233,(R Z5560 u109 109),Z2233,Z2233⟩,⟨(R u121 Z3027 121),Z6313,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3380,Z6557,(R u68 (R u65 Z63 65) 68)⟩,⟨Z879,(R (R (R Z4421 u32 32) u96 96) u102 102),(R Z7650 u116 116),Z879⟩,⟨Z1553,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5696 u102 102) u126 126),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u78 Z268 78),Z3613,Z6823,(R u78 Z268 78)⟩,⟨(R u117 Z1065 117),Z4610,Z7834,(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),(R Z5377 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2742 117),(R Z5809 u126 126),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3797,Z7076,(R Z461 u14 14)⟩,⟨Z1181,(R Z4970 u15 15),Z1181,Z1181⟩,⟨(R u112 Z2061 112),(R (R Z5485 u91 91) u109 109),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2920 57),(R Z6100 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4182 u126 126),Z7438,(R u110 (R u78 Z688 78) 110)⟩,⟨Z1338,(R (R Z5075 u32 32) u96 96),Z1338,Z1338⟩,⟨(R Z2263 u48 48),(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3090,Z6362,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3428,Z6602,(R u4 Z149 4)⟩,⟨Z917,(R (R Z4446 u32 32) u96 96),(R Z7711 u64 64),Z917⟩,⟨Z1659,Z5267,Z1659,Z1659⟩,⟨Z2611,Z5719,Z2611,Z2611⟩⟩,⟨⟨Z328,Z3671,(R Z6882 u64 64),Z328⟩,⟨Z1104,Z4683,Z1104,Z1104⟩,⟨(R u117 Z1909 117),(R (R Z5419 u91 91) u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2759 53),Z5863,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z532,Z3837,(R Z7161 u116 116),Z532⟩,⟨Z1224,(R (R Z4991 u15 15) u102 102),Z1224,Z1224⟩,⟨Z2138,(R (R Z5510 u32 32) u96 96),Z2138,Z2138⟩,⟨(R u121 Z2939 121),(R Z6166 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z738,(R Z4254 u91 91),Z7492,Z738⟩,⟨Z1394,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1394,Z1394⟩,⟨(R Z2316 u46 46),(R (R (R Z5614 u32 32) u96 96) u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6414,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3260,Z6473,(R u1 Z11 1)⟩,⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4322 u91 91) u102 102),Z7568,(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1453,(R (R Z5149 u106 106) u109 109),Z1453,Z1453⟩,⟨Z2447,(R (R Z5642 u32 32) u96 96),Z2447,Z2447⟩⟩,⟨⟨(R u68 Z171 68),Z3503,(R Z6672 u64 64),(R u68 Z171 68)⟩,⟨(R u4 Z978 4),(R Z4472 u102 102),(R (R Z7768 u64 64) u116 116),(R u4 Z978 4)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5323 u91 91),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2675,(R Z5758 u106 106),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z371 68),Z3725,Z6968,(R u68 Z371 68)⟩,⟨Z1134,(R (R Z4919 u15 15) u126 126),Z1134,Z1134⟩,⟨Z2000,(R (R (R Z5444 u91 91) u102 102) u106 106),Z2000,Z2000⟩,⟨(R u117 Z2834 117),Z5989,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3881,(R Z7277 u64 64),(R u68 Z581 68)⟩,⟨Z1288,(R (R Z5017 u15 15) u106 106),Z1288,Z1288⟩,⟨Z2210,Z5538,Z2210,Z2210⟩,⟨Z2999,Z6266,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3337,(R Z6529 u64 64),(R u65 Z28 65)⟩,⟨(R u1 Z828 1),(R (R Z4372 u32 32) u96 96),(R Z7626 u64 64),(R u1 Z828 1)⟩,⟨Z1499,(R Z5218 u91 91),Z1499,Z1499⟩,⟨(R u112 (R u110 Z2495 110) 112),(R (R Z5663 u102 102) u106 106),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩⟩,⟨⟨(R u65 Z213 65),Z3577,Z6742,(R u65 Z213 65)⟩,⟨(R u53 Z1027 53),(R Z4567 u106 106),(R Z7811 u64 64),(R u53 Z1027 53)⟩,⟨Z1805,(R (R Z5348 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u53 Z2727 53),(R Z5785 u106 106),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3775,Z7024,(R u65 Z418 65)⟩,⟨Z1160,(R (R (R Z4954 u15 15) u91 91) u102 102),Z1160,Z1160⟩,⟨Z2028,(R (R Z5468 u91 91) u106 106),Z2028,Z2028⟩,⟨Z2901,Z6054,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z631 78),(R Z4080 u15 15),(R Z7386 u116 116),(R u78 Z631 78)⟩,⟨Z1322,(R Z5042 u15 15),Z1322,Z1322⟩,⟨Z2237,Z5572,Z2237,Z2237⟩,⟨(R u121 Z3039 121),Z6326,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3386,(R Z6564 u116 116),(R u4 (R u1 Z89 1) 4)⟩,⟨Z888,(R (R Z4426 u32 32) u96 96),(R Z7665 u116 116),Z888⟩,⟨Z1571,(R (R Z5242 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2560,(R (R Z5700 u102 102) u126 126),Z2560,Z2560⟩⟩,⟨⟨(R Z302 u15 15),Z3632,Z6833,(R Z302 u15 15)⟩,⟨Z1076,(R Z4626 u109 109),(R (R Z7842 u64 64) u116 116),Z1076⟩,⟨(R u4 Z1837 4),Z5384,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),(R Z5816 u126 126),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3803,Z7107,(R u78 Z467 78)⟩,⟨Z1192,(R Z4978 u15 15),Z1192,Z1192⟩,⟨Z2066,(R Z5496 u91 91),Z2066,Z2066⟩,⟨(R u57 Z2927 57),Z6121,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4196 u91 91),Z7455,(R u78 Z692 78)⟩,⟨Z1343,(R (R Z5090 u91 91) u102 102),Z1343,Z1343⟩,⟨(R Z2267 u48 48),(R (R (R Z5600 u32 32) u96 96) u109 109),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3100 u116 116),Z6377,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3445,(R Z6622 u116 116),(R u4 Z155 4)⟩,⟨Z935,(R (R Z4450 u32 32) u96 96),(R Z7726 u64 64),Z935⟩,⟨(R u65 Z1692 65),(R Z5277 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z5724,Z2634,Z2634⟩⟩,⟨⟨Z333,Z3683,Z6910,Z333⟩,⟨Z1114,Z4698,Z1114,Z1114⟩,⟨Z1931,(R (R Z5423 u91 91) u109 109),Z1931,Z1931⟩,⟨(R u53 Z2763 53),(R Z5871 u126 126),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z544 u91 91),Z3854,Z7191,(R Z544 u91 91)⟩,⟨(R Z1232 u96 96),(R (R Z4996 u15 15) u102 102),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2152,(R (R Z5515 u32 32) u96 96),Z2152,Z2152⟩,⟨(R u121 Z2944 121),Z6186,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z744,(R (R Z4262 u32 32) u96 96),Z7506,Z744⟩,⟨Z1404,(R (R Z5122 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2321,(R (R Z5619 u32 32) u96 96),Z2321,Z2321⟩,⟨(R Z3183 u46 46),Z6425,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u112 Z3296 112),(R Z6490 u64 64),(R u1 Z15 1)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4333 u91 91),Z7580,(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1469,Z5164,Z1469,Z1469⟩,⟨(R u112 (R u110 Z2483 110) 112),(R (R Z5646 u32 32) u96 96),(R u112 (R u110 Z2483 110) 112),(R u112 (R u110 Z2483 110) 112)⟩⟩,⟨⟨Z175,Z3536,(R Z6686 u64 64),Z175⟩,⟨(R u4 Z986 4),(R Z4511 u102 102),(R Z7786 u64 64),(R u4 Z986 4)⟩,⟨Z1765,(R Z5328 u102 102),Z1765,Z1765⟩,⟨Z2680,(R (R Z5765 u106 106) u109 109),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z378 68),Z3732,(R Z6981 u64 64),(R u68 Z378 68)⟩,⟨Z1141,(R (R Z4927 u15 15) u106 106),Z1141,Z1141⟩,⟨Z2007,(R (R Z5449 u91 91) u102 102),Z2007,Z2007⟩,⟨(R u117 Z2844 117),Z6002,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3885,(R Z7290 u116 116),(R u68 Z590 68)⟩,⟨Z1296,(R (R Z5021 u15 15) u109 109),Z1296,Z1296⟩,⟨Z2217,(R Z5542 u106 106),Z2217,Z2217⟩,⟨(R u57 Z3003 57),(R Z6286 u116 116),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,Z6538,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),(R Z4392 u109 109),(R Z7641 u116 116),(R u65 Z849 65)⟩,⟨Z1509,(R Z5223 u102 102),Z1509,Z1509⟩,⟨(R u112 Z2499 112),(R Z5677 u102 102),(R u112 Z2499 112),(R u112 Z2499 112)⟩⟩,⟨⟨Z228,Z3586,Z6787,Z228⟩,⟨(R u53 Z1038 53),(R Z4579 u106 106),Z7820,(R u53 Z1038 53)⟩,⟨Z1815,(R (R Z5353 u102 102) u106 106),Z1815,Z1815⟩,⟨(R u53 Z2732 53),(R Z5790 u109 109),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3782,(R Z7030 u64 64),(R u65 Z427 65)⟩,⟨Z1169,(R (R (R Z4958 u15 15) u91 91) u109 109),Z1169,Z1169⟩,⟨Z2034,(R Z5475 u91 91),Z2034,Z2034⟩,⟨(R Z2908 u116 116),Z6070,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4104 u15 15),(R Z7410 u64 64),(R u78 Z679 78)⟩,⟨Z1328,(R Z5048 u15 15),Z1328,Z1328⟩,⟨Z2241,(R (R (R Z5587 u32 32) u96 96) u102 102),Z2241,Z2241⟩,⟨Z3072,Z6338,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3415,(R Z6568 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z901,(R (R (R Z4431 u32 32) u96 96) u106 106),(R Z7677 u64 64),Z901⟩,⟨Z1595,(R (R Z5246 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2581,(R (R Z5707 u102 102) u126 126),Z2581,Z2581⟩⟩,⟨⟨Z309,Z3639,(R Z6847 u64 64),Z309⟩,⟨Z1082,(R Z4638 u109 109),Z1082,Z1082⟩,⟨(R u68 Z1853 68),Z5404,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R Z5831 u109 109),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z493,Z3823,Z7122,Z493⟩,⟨(R Z1207 u32 32),(R (R (R Z4982 u15 15) u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2083,(R (R Z5501 u91 91) u126 126),Z2083,Z2083⟩,⟨(R u121 Z2931 121),Z6130,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R Z4204 u32 32) u96 96),Z7471,(R u110 (R u78 Z697 78) 110)⟩,⟨Z1349,(R Z5098 u91 91),Z1349,Z1349⟩,⟨(R u112 Z2275 112),(R (R Z5605 u32 32) u96 96),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3104 u116 116),(R Z6397 u64 64),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3471,Z6634,(R u68 Z159 68)⟩,⟨Z942,(R (R Z4456 u32 32) u96 96),Z7735,Z942⟩,⟨(R u65 Z1703 65),(R Z5288 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,(R (R Z5730 u109 109) u126 126),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z340 4),Z3691,(R Z6931 u64 64),(R u4 Z340 4)⟩,⟨Z1118,(R Z4714 u126 126),Z1118,Z1118⟩,⟨(R Z1948 u46 46),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2806,(R Z5947 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z551 4),Z3861,(R Z7226 u64 64),(R u4 Z551 4)⟩,⟨(R u57 Z1239 57),(R (R Z5002 u15 15) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2162 u46 46),(R (R (R Z5519 u32 32) u96 96) u126 126),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2948 57),Z6210,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z748,Z4290,(R Z7521 u64 64),Z748⟩,⟨(R Z1420 u32 32),(R (R Z5126 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2415,(R (R (R Z5623 u32 32) u96 96) u126 126),Z2415,Z2415⟩,⟨Z3231,(R Z6442 u116 116),Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3317,Z6501,(R u65 Z20 65)⟩,⟨(R u112 Z793 112),(R Z4346 u91 91),Z7597,(R u112 Z793 112)⟩,⟨Z1473,(R (R Z5195 u32 32) u96 96),Z1473,Z1473⟩,⟨(R u112 Z2487 112),(R (R (R Z5650 u32 32) u96 96) u126 126),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3548,(R (R Z6712 u64 64) u116 116),(R u1 Z186 1)⟩,⟨(R u68 Z999 68),Z4532,(R (R Z7796 u64 64) u116 116),(R u68 Z999 68)⟩,⟨Z1788,Z5339,Z1788,Z1788⟩,⟨Z2690,(R Z5775 u106 106),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z389 1),Z3738,Z7009,(R u1 Z389 1)⟩,⟨Z1151,(R Z4933 u15 15),Z1151,Z1151⟩,⟨Z2013,(R (R Z5454 u91 91) u106 106),Z2013,Z2013⟩,⟨(R u117 Z2848 117),(R Z6022 u116 116),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z619,(R Z4056 u15 15),(R Z7306 u64 64),Z619⟩,⟨Z1305,(R (R Z5027 u15 15) u126 126),Z1305,Z1305⟩,⟨Z2223,Z5555,Z2223,Z2223⟩,⟨(R u57 Z3013 57),Z6305,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3372,Z6545,(R u4 (R u1 Z37 1) 4)⟩,⟨Z869,(R Z4416 u126 126),Z7645,Z869⟩,⟨(R u78 Z1532 78),Z5231,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z251,Z3594,(R Z6805 u64 64),Z251⟩,⟨(R u117 Z1056 117),Z4600,(R Z7826 u64 64),(R u117 Z1056 117)⟩,⟨(R u4 Z1822 4),(R Z5363 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2738 117),(R Z5795 u109 109),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z436,Z3789,Z7038,Z436⟩,⟨Z1177,(R (R Z4965 u15 15) u91 91),Z1177,Z1177⟩,⟨(R Z2052 u48 48),(R (R Z5479 u91 91) u126 126),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2914 57),Z6082,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4116 u15 15) u126 126),Z7428,(R u78 Z683 78)⟩,⟨Z1334,(R (R Z5054 u15 15) u126 126),Z1334,Z1334⟩,⟨Z2246,(R (R (R Z5592 u32 32) u96 96) u102 102),Z2246,Z2246⟩,⟨Z3076,Z6350,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3422,Z6581,(R u4 Z144 4)⟩,⟨Z913,(R (R (R Z4437 u32 32) u96 96) u109 109),Z7688,Z913⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5258 u106 106),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2607 u116 116),(R Z5713 u106 106),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z321,Z3645,(R Z6868 u64 64),Z321⟩,⟨Z1093,Z4674,Z1093,Z1093⟩,⟨Z1871,Z5409,Z1871,Z1871⟩,⟨(R u53 Z2755 53),Z5854,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z518 u15 15),Z3829,Z7128,(R Z518 u15 15)⟩,⟨Z1212,(R (R (R Z4987 u15 15) u32 32) u96 96),Z1212,Z1212⟩,⟨(R u57 Z2100 57),(R Z5505 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2935 121),Z6146,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z733,(R Z4224 u109 109),(R Z7482 u64 64),Z733⟩,⟨Z1363,(R Z5105 u106 106),Z1363,Z1363⟩,⟨Z2306,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z2306,Z2306⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6406,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3489,(R Z6652 u64 64),(R u68 Z163 68)⟩,⟨(R Z964 u91 91),(R (R (R Z4461 u32 32) u96 96) u126 126),(R Z7747 u64 64),(R Z964 u91 91)⟩,⟨Z1720,(R Z5305 u126 126),Z1720,Z1720⟩,⟨(R Z2663 u116 116),(R Z5745 u126 126),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u4 Z347 4),Z3707,Z6943,(R u4 Z347 4)⟩,⟨Z1124,Z4727,Z1124,Z1124⟩,⟨Z1981,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1981,Z1981⟩,⟨(R u53 Z2810 53),Z5966,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3873,Z7242,(R u4 Z560 4)⟩,⟨(R u57 Z1251 57),(R Z5007 u15 15),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2195,(R Z5523 u102 102),Z2195,Z2195⟩,⟨(R u57 Z2952 57),Z6234,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z752,Z4303,Z7533,Z752⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5134 u102 102),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R Z3235 u64 64),Z6453,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37972 ok37972)
