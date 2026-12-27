import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s27661 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 12282388643) (lf 1022431474689376278) (lf 12282388643) (lf 12282388643)) (node (lf 12691900403601495359512) (lf 6936804516513626652694) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 991349) (lf 8560226106682844512324) (lf 991349) (lf 991349))) (node (node (lf 5436088337) (lf 139653278580836) (lf 5436088337) (lf 5436088337)) (node (lf 9224218816401005428890) (lf 1044959919931719728) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944728738600517712) (lf 7231871362397781671968) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1153060609606975676)) (node (node (lf 6778363941) (lf 138550948364346) (lf 6778363941) (lf 6778363941)) (node (lf 5973286981) (lf 140754334449752) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 8191147092427720228900) (lf 66528037642313) (lf 66528037642313)) (lf 3277079)) (node (node (lf 26941055082509) (lf 8486529212276024311894) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 1153035863212032012) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980484325) (lf 1153030368069730352) (lf 16980484325) (lf 16980484325)) (lf 3408215))) (node (node (node (lf 598057) (lf 117659421818926) (lf 598057) (lf 598057)) (node (lf 93696104730989123407855654) (lf 1022407286104293408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961290) (lf 7674728322658879438870) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800663) (lf 8560262142076933308496) (lf 8523800663) (lf 8523800663))) (node (node (lf 1252047977019793426) (lf 136350985551916) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 69823216672815) (lf 1022421581634715708) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564909216) (lf 7231952427191074488352) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 9445881521099734106334)) (node (node (lf 100617059377319) (lf 123159932829786) (lf 100617059377319) (lf 100617059377319)) (node (lf 630859) (lf 7674521151578461880332) (lf 630859) (lf 630859)) (node (lf 136905372803241) (lf 8191291207615796346916) (lf 136905372803241) (lf 136905372803241)) (lf 3162407)) (node (node (lf 1433647) (lf 8855473106447699329120) (lf 1433647) (lf 1433647)) (node (lf 6107586579) (lf 8560009904213916385294) (lf 6107586579) (lf 6107586579)) (node (lf 909359) (lf 1153024871048380472) (lf 909359) (lf 909359)) (lf 3342685))) (node (node (node (lf 13624270987) (lf 131953878499386) (lf 13624270987) (lf 13624270987)) (node (lf 135802505322647) (lf 140754333990944) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 7231862351899992031258) (lf 1826911) (lf 1826911)) (lf 66527500640313)) (node (node (lf 14698373275) (lf 119858445107246) (lf 14698373275) (lf 14698373275)) (node (lf 8338874188302428700867) (lf 1022425979815510078) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 7674701306558673305632) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 1157564759124410592)) (node (node (lf 3288670245) (lf 131956831289446) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947140) (lf 8191093036038052151308) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 811051) (lf 846767995585265702) (lf 811051) (lf 811051)) (lf 3211577)) (node (node (lf 8781442908838841073806) (lf 1022424876948422668) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106587159) (lf 882783598464761870) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445818464107210014896) (lf 7674701321951836094524) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 3309929))) (node (node (node (lf 1171471) (lf 136353133035596) (lf 1171471) (lf 1171471)) (node (lf 16644513960) (lf 1022418281623388198) (lf 16644513960) (lf 16644513960)) (node (lf 123160269373654) (lf 8560226083593100328986) (lf 123160269373654) (lf 123160269373654)) (lf 1024123)) (node (node (lf 1297089471455625232) (lf 136351656640566) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878649893058) (lf 124807858061382) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 135805324288167) (lf 8560226086891635212320) (lf 135805324288167) (lf 135805324288167)) (lf 3293449)) (node (node (lf 1400875) (lf 9298167931624653324364) (lf 1400875) (lf 1400875)) (node (lf 6375923727) (lf 7674674273965792755724) (lf 6375923727) (lf 6375923727)) (node (lf 1663147) (lf 1153022671488221232) (lf 1663147) (lf 1663147)) (lf 3342661)) (node (node (lf 132503030849709) (lf 1022424877082640398) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631447) (lf 7674566193072293806102) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056437) (lf 8191291220809935880252) (lf 2056437) (lf 2056437)) (lf 3252619)))) (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 4094107685) (lf 1044959918186889238) (lf 4094107685) (lf 4094107685)) (node (lf 14564384969) (lf 828744800982728726) (lf 14564384969) (lf 14564384969)) (node (lf 16980582645) (lf 140750642446404) (lf 16980582645) (lf 16980582645))) (node (node (lf 11879456911) (lf 139654889193596) (lf 11879456911) (lf 11879456911)) (node (lf 8389107771) (lf 140754334122032) (lf 8389107771) (lf 8389107771)) (node (lf 123710025179345) (lf 6789194540624220913696) (lf 123710025179345) (lf 123710025179345)) (lf 14093884496544902529118)) (node (node (lf 94569275629730) (lf 9298140900131284402234) (lf 94569275629730) (lf 94569275629730)) (node (lf 7047159881) (lf 17181925468) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 7010591500505180471332) (lf 132506789404901) (lf 132506789404901)) (lf 3195163)) (node (node (lf 90673421184014633310388236) (lf 9150621006130030886998) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 132505178579089) (lf 1153043559793541132) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980484269) (lf 8560226095687728234544) (lf 16980484269) (lf 16980484269)) (lf 3211609))) (node (node (node (lf 1646761) (lf 131953073193006) (lf 1646761) (lf 1646761)) (node (lf 101717107957927) (lf 846764697520144416) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967331868874) (lf 936831192039817238) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 7986667575) (lf 140751447752784) (lf 7986667575) (lf 7986667575))) (node (node (lf 14362787991) (lf 8265060173910305767468) (lf 14362787991) (lf 14362787991)) (node (lf 140200551833775) (lf 936852083230507068) (lf 140200551833775) (lf 140200551833775)) (node (lf 843875) (lf 8560118000500578123808) (lf 843875) (lf 843875)) (lf 9408965512754617893054)) (node (node (lf 127005338427555) (lf 138553095848026) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698520779) (lf 6051252709085342334988) (lf 14698520779) (lf 14698520779)) (node (lf 9150634525732254580904) (lf 1044925280483508260) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3309863)) (node (node (lf 34637904994319) (lf 138001326563388) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 7674593210272011567118) (lf 14698602707) (lf 14698602707)) (node (lf 17114718439) (lf 882806688208945208) (lf 17114718439) (lf 17114718439)) (lf 3473761))) (node (node (node (lf 1155085) (lf 1785946) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 846766896543399972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338135) (lf 7674638252865355120666) (lf 6510338135) (lf 6510338135)) (lf 141303956299993)) (node (node (lf 10805797005) (lf 138550143057966) (lf 10805797005) (lf 10805797005)) (node (lf 1459208065542299714) (lf 1022439173955239998) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 128108474179749) (lf 8560145022098342395936) (lf 128108474179749) (lf 128108474179749)) (lf 3162371)) (node (node (lf 7046832169) (lf 138554572243056) (lf 7046832169) (lf 7046832169)) (node (lf 114912724082829) (lf 8560036924712169029644) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 882796792604295206) (lf 1941731) (lf 1941731)) (lf 3359035)) (node (node (lf 1450033) (lf 124803965747212) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 8560226076996030562318) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445818463007429755056) (lf 1153025970828460092) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3457387))) (node (node (node (lf 9664848010) (lf 123159664394326) (lf 9664848010) (lf 9664848010)) (node (lf 94905178124558541550665770) (lf 1022435873809694758) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 139652943790294) (lf 6493992592248802672672) (lf 139652943790294) (lf 139652943790294)) (lf 2072827)) (node (node (lf 1335331) (lf 8412679167994082541622) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 140754334302278) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 8560262115688654241824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244301)) (node (node (lf 11745468587) (lf 9298185946023162839116) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 8191201122429109239820) (lf 1712209) (lf 1712209)) (node (lf 8389533805) (lf 7674692308155511570480) (lf 8389533805) (lf 8389533805)) (lf 3293511)) (node (node (lf 132503030833297) (lf 124804099964942) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571270) (lf 1153009475603660822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056439) (lf 8191327249606954909756) (lf 2056439) (lf 2056439)) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 112161729380396) (lf 1597579) (lf 1597579)) (node (lf 1387172460663029796) (lf 1022420479841370138) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 16711950553) (lf 7305757412386998288406) (lf 16711950553) (lf 16711950553)) (node (lf 2072821) (lf 1153035867104346182) (lf 2072821) (lf 2072821))) (node (node (lf 14026940557) (lf 102266124582956) (lf 14026940557) (lf 14026940557)) (node (lf 139100906021037) (lf 1022425979412856888) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025113761) (lf 7305703374689027883040) (lf 123710025113761) (lf 123710025113761)) (lf 141304358953183)) (node (node (lf 125355869667493) (lf 126457528238156) (lf 125355869667493) (lf 125355869667493)) (node (lf 15638012103) (lf 140753059471464) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 8191183121224739258404) (lf 132506789404841) (lf 132506789404841)) (lf 3211553)) (node (node (lf 103915728511117) (lf 8855446081551400173658) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229187940496) (lf 6936651389728249266190) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523751535) (lf 1153040263674527792) (lf 8523751535) (lf 8523751535)) (lf 3359067))) (node (node (node (lf 1812045835) (lf 117659958689846) (lf 1812045835) (lf 1812045835)) (node (lf 135802505339063) (lf 1022424878290599968) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956382669815962) (lf 1153040261929697302) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130743) (lf 999917870841036888) (lf 16712130743) (lf 16712130743))) (node (node (lf 3825475609) (lf 9298140892434703007788) (lf 3825475609) (lf 3825475609)) (node (lf 139650796044462) (lf 103360737542204) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892579) (lf 7674692299359418548256) (lf 1892579) (lf 1892579)) (lf 141304358969585)) (node (node (lf 1035923583082487970) (lf 136354475212896) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 981896882577490058) (lf 7010483400919983849484) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 893027) (lf 7674638259462424887334) (lf 893027) (lf 893027)) (lf 3522861)) (node (node (lf 105015240155303) (lf 1022405085738827788) (lf 105015240155303) (lf 105015240155303)) (node (lf 1728709) (lf 1153018271159943182) (lf 1728709) (lf 1728709)) (node (lf 62129454063665) (lf 8191291218610912624696) (lf 62129454063665) (lf 62129454063665)) (lf 3391845))) (node (node (node (lf 1207006484530044938) (lf 1966192) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1515577) (lf 1022424878559035428) (lf 1515577) (lf 1515577)) (node (lf 69825364451415) (lf 7674674281662374150170) (lf 69825364451415) (lf 69825364451415)) (lf 136904835801273)) (node (node (lf 1548449) (lf 102266795671606) (lf 1548449) (lf 1548449)) (node (lf 1459221259950293061) (lf 1022435875822960708) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 9003056068993060733092) (lf 882793494069411872) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3326211)) (node (node (lf 12416524455) (lf 8486466156383682871372) (lf 12416524455) (lf 12416524455)) (node (lf 1062963875027697860) (lf 7674638245168773726220) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1958115) (lf 1153035864956862502) (lf 1958115) (lf 1958115)) (lf 3522875)) (node (node (lf 62125695672361) (lf 140754333827084) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610110882003) (lf 1153049057485979662) (lf 122610110882003) (lf 122610110882003)) (node (lf 958515) (lf 8560172059089269456956) (lf 958515) (lf 958515)) (lf 3408241))) (node (node (node (lf 1140973581) (lf 126458467762266) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124557991190806554) (lf 1022418282294476848) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690051105) (lf 7305649331493499338784) (lf 53332690051105) (lf 53332690051105)) (lf 2072701)) (node (node (lf 12013838499) (lf 112162668904506) (lf 12013838499) (lf 12013838499)) (node (lf 126458200129735) (lf 1044959922079203408) (lf 126458200129735) (lf 126458200129735)) (node (lf 57731273498665) (lf 140748226527264) (lf 57731273498665) (lf 57731273498665)) (lf 3162383)) (node (node (lf 11745452195) (lf 8265123247394833252438) (lf 11745452195) (lf 11745452195)) (node (lf 7584096337) (lf 8560145011103226118156) (lf 7584096337) (lf 7584096337)) (node (lf 7315693613) (lf 1153025970023153712) (lf 7315693613) (lf 7315693613)) (lf 3359055)) (node (node (lf 1080961229026328720) (lf 1022405086409916438) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9076798002144061472918) (lf 738672808435154966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056419) (lf 1153049060572987452) (lf 2056419) (lf 2056419)) (lf 3375485)))) (node (node (node (node (lf 335889) (lf 126455380754476) (lf 335889) (lf 335889)) (node (lf 34638441930775) (lf 124804905271322) (lf 34638441930775) (lf 34638441930775)) (node (lf 1794139) (lf 8191201127926667378710) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 1153043563685855302) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252850316) (lf 119858310889516) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1564735) (lf 1022439173552586808) (lf 1564735) (lf 1564735)) (node (lf 141302345441441) (lf 8560081971703559094304) (lf 141302345441441) (lf 141302345441441)) (lf 141304358756543)) (node (node (lf 10847144907794660253730) (lf 119861129461846) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14564335817) (lf 1152999579327774732) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388457) (lf 1153024869706203172) (lf 132506789388457) (lf 132506789388457)) (lf 3195173)) (node (node (lf 8707655931444491223180) (lf 8486529217773582450784) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8855446076609772716176) (lf 6936696425724523053070) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 909415) (lf 1153043562209460272) (lf 909415) (lf 909415)) (lf 3490139))) (node (node (node (lf 11476770955) (lf 136351656640566) (lf 11476770955) (lf 11476770955)) (node (lf 105015642841255) (lf 124805307924512) (lf 105015642841255) (lf 105015642841255)) (node (lf 68725987057741) (lf 7010483408616565243930) (lf 68725987057741) (lf 68725987057741)) (node (lf 16577781975) (lf 140752387293276) (lf 16577781975) (lf 16577781975))) (node (node (lf 1270046982567772170) (lf 9372062976718496792620) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 4765294659) (lf 140750105632828) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 8560136014899087638560) (lf 57731139018789) (lf 57731139018789)) (lf 141304224751841)) (node (node (lf 2751782949) (lf 131956697071716) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 720652912367501324) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007727) (lf 8560118003799113007142) (lf 1007727) (lf 1007727)) (lf 3375413)) (node (node (lf 105015105904807) (lf 1022418279878557708) (lf 105015105904807) (lf 105015105904807)) (node (lf 2007237) (lf 8191201123528620867598) (lf 2007237) (lf 2007237)) (node (lf 141303419314385) (lf 1044936275599786040) (lf 141303419314385) (lf 141303419314385)) (lf 3408231))) (node (node (node (lf 112711552835723) (lf 119860458373196) (lf 112711552835723) (lf 112711552835723)) (node (lf 136901614297257) (lf 124805576359972) (lf 136901614297257) (lf 136901614297257)) (node (lf 140202833862875) (lf 1153024869035114522) (lf 140202833862875) (lf 140202833862875)) (lf 9187586568371679461560)) (node (node (lf 158331889188880) (lf 123157516910646) (lf 158331889188880) (lf 158331889188880)) (node (lf 15369543875) (lf 140752723673156) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798918) (lf 8560181050895361425440) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178761)) (node (node (lf 15637749925) (lf 8855419052257054507084) (lf 15637749925) (lf 15637749925)) (node (lf 1062963875027648652) (lf 1153018271025725452) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859787) (lf 7674674293757002055728) (lf 1859787) (lf 1859787)) (lf 3195205)) (node (node (lf 11216124826914795094032) (lf 1022408384407977998) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110881943) (lf 6936696430122569564182) (lf 122610110881943) (lf 122610110881943)) (node (lf 811091) (lf 8191246184813662093372) (lf 811091) (lf 811091)) (lf 3359091))) (node (node (node (lf 2214731789) (lf 125359358771296) (lf 2214731789) (lf 2214731789)) (node (lf 105015911211163) (lf 1022425978875985968) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555800657) (lf 8560027928508030550048) (lf 53332555800657) (lf 53332555800657)) (lf 114852565098911132447113276)) (node (node (lf 8338730055520019054755) (lf 125356808634426) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 999917871176597592) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 7674593222366639472676) (lf 66528037642341) (lf 66528037642341)) (lf 3293455)) (node (node (lf 12550758539) (lf 8412724221582542372950) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418129) (lf 8191237151226128269324) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177957) (lf 8560172052492199690288) (lf 16175177957) (lf 16175177957)) (lf 3211601)) (node (node (lf 450611) (lf 846759199962005526) (lf 450611) (lf 450611)) (node (lf 66526963769417) (lf 7231916392896497319958) (lf 66526963769417) (lf 66526963769417)) (node (lf 1728691) (lf 936853182272372798) (lf 1728691) (lf 1728691)) (lf 3473789))))) (node (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 12550824099) (lf 1022435872735952918) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297584074776) (lf 7231952421693516349462) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389566565) (lf 1153035866970128452) (lf 8389566565) (lf 8389566565))) (node (node (lf 5436219409) (lf 131956831289446) (lf 5436219409) (lf 5436219409)) (node (lf 9224227823600260169882) (lf 140749300326448) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517664) (lf 7674593220167616217120) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 1153060609606910140)) (node (node (lf 10773348923201055662114) (lf 139650460008506) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7047028805) (lf 124809468690524) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 8560081973902582349860) (lf 66528037642281) (lf 66528037642281)) (lf 3293463)) (node (node (lf 33538393350157) (lf 9150611998930776129622) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178579145) (lf 972854491500707852) (lf 132505178579145) (lf 132505178579145)) (node (lf 15906676941) (lf 7969930285327948841008) (lf 15906676941) (lf 15906676941)) (lf 3424599))) (node (node (node (lf 1188989886728962064) (lf 119858445107246) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 93696104730989123407855638) (lf 1022408385615937568) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 882787996511272982) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800631) (lf 1153040265822011472) (lf 8523800631) (lf 8523800631))) (node (node (lf 1252047979033067543) (lf 138550008840236) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 105015911309487) (lf 882808887701962812) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564843680) (lf 7674674284960909033504) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 9445881521099734106302)) (node (node (lf 127005338443943) (lf 125358956118106) (lf 127005338443943) (lf 127005338443943)) (node (lf 6107537483) (lf 675616916093714444) (lf 6107537483) (lf 6107537483)) (node (lf 9150666052579048063176) (lf 8560226089090658467876) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211559)) (node (node (lf 26941189349391) (lf 9298240000213807661152) (lf 26941189349391) (lf 26941189349391)) (node (lf 1761491) (lf 7231862345302922264590) (lf 1761491) (lf 1761491)) (node (lf 16175194343) (lf 7674701319752812838968) (lf 16175194343) (lf 16175194343)) (lf 3318163))) (node (node (node (lf 11476885643) (lf 136351925076026) (lf 11476885643) (lf 11476885643)) (node (lf 135801968320663) (lf 1022408385884373028) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034775) (lf 7674584209669826576410) (lf 53332690034775) (lf 53332690034775)) (lf 13872496543863466164312)) (node (node (lf 120409073868939) (lf 123156980039726) (lf 120409073868939) (lf 120409073868939)) (node (lf 1613893) (lf 936853182742134846) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 7969849211738563002400) (lf 130307766132933) (lf 130307766132933)) (lf 1157564759124345056)) (node (node (lf 3825541157) (lf 136354877866086) (lf 3825541157) (lf 3825541157)) (node (lf 100344827885064449117683724) (lf 8560027917512914272268) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 614443) (lf 1153024869840420902) (lf 614443) (lf 614443)) (lf 3227961)) (node (node (lf 8781505959783715651726) (lf 1022425976460066828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232775721031) (lf 8560172033800502018062) (lf 52232775721031) (lf 52232775721031)) (node (lf 8892402629997261095088) (lf 7969849227131725791292) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 3342697))) (node (node (node (lf 1215997189231337482) (lf 138552156323916) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 1531963) (lf 846767996055027750) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 1153035864151556122) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 1040507)) (node (node (lf 1297089471455625232) (lf 138550679928886) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 1022439174492110918) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1153035864554209312) (lf 128108608413863) (lf 128108608413863)) (lf 3326217)) (node (node (lf 3154485291) (lf 8486529206778466173004) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879407054918) (lf 828739303424589836) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 9224444023323630321834) (lf 7010609521500759752752) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3162439)) (node (node (lf 132503030849705) (lf 1022425976594284558) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804653068487) (lf 720658409925640214) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007267) (lf 8560226102284798001212) (lf 2007267) (lf 2007267)) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 3539327) (lf 548899) (lf 548899)) (node (lf 7852236857) (lf 1022405086678351898) (lf 7852236857) (lf 7852236857)) (node (lf 16711885015) (lf 8560117995003019984918) (lf 16711885015) (lf 16711885015)) (node (lf 16712114405) (lf 1153049061109858372) (lf 16712114405) (lf 16712114405))) (node (node (lf 14026940559) (lf 95669054717996) (lf 14026940559) (lf 14026940559)) (node (lf 68723570860077) (lf 846777891659677752) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345490649) (lf 6936768493214165762080) (lf 141302345490649) (lf 141302345490649)) (lf 14093884496544902529086)) (node (node (lf 1026915284316102818) (lf 119860458373196) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 13490512069) (lf 1044959923018727518) (lf 13490512069) (lf 13490512069)) (node (lf 136904835916005) (lf 7231952429390097743908) (lf 136904835916005) (lf 136904835916005)) (lf 3244315)) (node (node (lf 103915460059301) (lf 9150666042126304673878) (lf 103915460059301) (lf 103915460059301)) (node (lf 132506252353737) (lf 1153049057351761932) (lf 132506252353737) (lf 132506252353737)) (node (lf 15906480301) (lf 1153035865627951152) (lf 15906480301) (lf 15906480301)) (lf 3227993))) (node (node (node (lf 13423149200) (lf 102266795671606) (lf 13423149200) (lf 13423149200)) (node (lf 101717107957911) (lf 1022420480244023328) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967331868826) (lf 8191291199919214952470) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 17114800375) (lf 8560289163674697580624) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214797335) (lf 9150503889449974857772) (lf 2214797335) (lf 2214797335)) (node (lf 105015844192430) (lf 1022431477239513148) (lf 105015844192430) (lf 105015844192430)) (node (lf 811075) (lf 1153022670414479392) (lf 811075) (lf 811075)) (lf 141304359002361)) (node (node (lf 127005875298467) (lf 125359358771296) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980235) (lf 6125039685380314759180) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579047833768) (lf 8560289139485441769508) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3326247)) (node (node (lf 34637770711055) (lf 1022395190134030348) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569923) (lf 6789194530728616263694) (lf 14698569923) (lf 14698569923)) (node (lf 16040911023) (lf 8560172056890246201400) (lf 16040911023) (lf 16040911023)) (lf 3490145))) (node (node (node (lf 1206988890464952330) (lf 1835104) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 9076626847213796245654) (lf 1022420480512458788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 8560081968405024210970) (lf 69825498701911) (lf 69825498701911)) (lf 141303956185305)) (node (node (lf 1269901) (lf 139649654702126) (lf 1269901) (lf 1269901)) (node (lf 11953940561512800755778) (lf 140754334236734) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 9003074085041039229124) (lf 1153025968949411872) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195139)) (node (node (lf 7046897705) (lf 139654620758136) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323589) (lf 6789194529629104635916) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056429) (lf 936839988132839462) (lf 2056429) (lf 2056429)) (lf 3391803)) (node (node (lf 26941189365801) (lf 1022439170599796748) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641372183) (lf 1153035863346249742) (lf 52232641372183) (lf 52232641372183)) (node (lf 974965) (lf 7674728343549600366652) (lf 974965) (lf 974965)) (lf 3506539))) (node (node (node (lf 11678122127) (lf 125358687682646) (lf 11678122127) (lf 11678122127)) (node (lf 94905178124558541550665754) (lf 124805710577702) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 6789140497428692369440) (lf 1843297) (lf 1843297)) (lf 2089211)) (node (node (lf 2617548835) (lf 9298167919530025418806) (lf 2617548835) (lf 2617548835)) (node (lf 117661167575234) (lf 1022435876628267088) (lf 117661167575234) (lf 117661167575234)) (node (lf 1908841) (lf 1153040262600785952) (lf 1908841) (lf 1908841)) (lf 3260685)) (node (node (lf 11611234467) (lf 8855473095452583051340) (lf 11611234467) (lf 11611234467)) (node (lf 6510223437) (lf 8560136003903971360780) (lf 6510223437) (lf 6510223437)) (node (lf 7584194637) (lf 8191201142220318539824) (lf 7584194637) (lf 7584194637)) (lf 3342663)) (node (node (lf 797232803100295312) (lf 1044959917650018318) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8191327264458147414166) (lf 6789140491931134230550) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023651) (lf 1153040264479834172) (lf 2023651) (lf 2023651)) (lf 3473785)))) (node (node (node (node (lf 1597603) (lf 117659287601196) (lf 1597603) (lf 1597603)) (node (lf 1387172460931465252) (lf 1022424877887946778) (lf 1387172460931465252) (lf 1387172460931465252)) (node (lf 16711885001) (lf 7674692293861860409366) (lf 16711885001) (lf 16711885001)) (node (lf 2007269) (lf 1153040265150922822) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 9371783753541599313964) (lf 11879587985) (lf 11879587985)) (node (lf 16980091067) (lf 1022431476971077688) (lf 16980091067) (lf 16980091067)) (node (lf 141302345490593) (lf 7674638256163890004000) (lf 141302345490593) (lf 141302345490593)) (lf 141304358953151)) (node (node (lf 1368103) (lf 131955086458956) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 5903597691702104670220) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915945) (lf 8560118002699601379364) (lf 136904835915945) (lf 136904835915945)) (lf 3244321)) (node (node (lf 130304812884133) (lf 9371954915616207143002) (lf 130304812884133) (lf 130304812884133)) (node (lf 1080978823225868432) (lf 6051252710184853962766) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 925807) (lf 999895880608481328) (lf 925807) (lf 925807)) (lf 3391835))) (node (node (node (lf 1812062219) (lf 123157516910646) (lf 1812062219) (lf 1812062219)) (node (lf 101717107859607) (lf 1022425977802244128) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555817037) (lf 1044917583902113814) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114783975) (lf 1044953867785830488) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972959257) (lf 8855446056262632734764) (lf 5972959257) (lf 5972959257)) (node (lf 139650796011694) (lf 124807186972732) (lf 139650796011694) (lf 139650796011694)) (node (lf 1859779) (lf 7969840204539308245024) (lf 1859779) (lf 1859779)) (lf 141304358969569)) (node (node (lf 1035927981128999074) (lf 138553498501216) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1679437) (lf 7231844329804901122060) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 8560081975002093977638) (lf 893003) (lf 893003)) (lf 3211569)) (node (node (lf 97318524477583) (lf 1022407284762116108) (lf 97318524477583) (lf 97318524477583)) (node (lf 16443449541) (lf 8560117990604973473806) (lf 16443449541) (lf 16443449541)) (node (lf 13577312605488510992464) (lf 8560226100085774745656) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3424613))) (node (node (node (lf 1207006484530069517) (lf 2031736) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8120639543) (lf 1022425978070679588) (lf 8120639543) (lf 8120639543)) (node (lf 8523604059) (lf 7231970438291049119770) (lf 8523604059) (lf 8523604059)) (lf 9445854497302812360920)) (node (node (lf 1548429) (lf 112162400469046) (lf 1548429) (lf 1548429)) (node (lf 13490495683) (lf 124807723843652) (lf 13490495683) (lf 13490495683)) (node (lf 9003074083391570215076) (lf 8191237162221244547104) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3416479)) (node (node (lf 15637749927) (lf 8855401037858544992332) (lf 15637749927) (lf 15637749927)) (node (lf 936861435992506508) (lf 792710506405560332) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056431) (lf 6936804530807277813808) (lf 2056431) (lf 2056431)) (lf 3350935)) (node (node (lf 62125695672337) (lf 1022399588314824718) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 6051252714582900473878) (lf 119311441748119) (lf 119311441748119)) (node (lf 974947) (lf 1153029269363392572) (lf 974947) (lf 974947)) (lf 3441009))) (node (node (node (lf 2214731791) (lf 131956025983066) (lf 2214731791) (lf 2214731791)) (node (lf 105016045559987) (lf 846773493613166640) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690018385) (lf 7674584212968361459744) (lf 53332690018385) (lf 53332690018385)) (lf 14020088513050675347548)) (node (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (node (lf 126458200121538) (lf 140752723771472) (lf 126458200121538) (lf 126458200121538)) (node (lf 66528037642343) (lf 1153043561135718432) (lf 66528037642343) (lf 66528037642343)) (lf 3211535)) (node (node (lf 12550791339) (lf 8855419057754612645974) (lf 12550791339) (lf 12550791339)) (node (lf 7583965201) (lf 7305793435686459179020) (lf 7583965201) (lf 7583965201)) (node (lf 8389501005) (lf 7305793455477668479024) (lf 8389501005) (lf 8389501005)) (lf 3440975)) (node (node (lf 1080961229026295952) (lf 1022407285433204758) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798001593970114710) (lf 8560027923010472411158) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 7674728344649111994430) (lf 2056403) (lf 2056403)) (lf 3391869)))) (node (node (node (node (lf 598033) (lf 138550008840236) (lf 598033) (lf 598033)) (node (lf 31339772698647) (lf 1044959918455324698) (lf 31339772698647) (lf 31339772698647)) (node (lf 52233044189211) (lf 8560136009401529499670) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147479) (lf 1153049061244076102) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 123156845821996) (lf 1812127763) (lf 1812127763)) (node (lf 34638576148527) (lf 1044959920468590648) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345375905) (lf 1153018272367902752) (lf 141302345375905) (lf 141302345375905)) (lf 140204310388959)) (node (node (lf 10847144912192706764834) (lf 123159664394326) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15638077641) (lf 5903633720499123699724) (lf 15638077641) (lf 15638077641)) (node (lf 136904835899593) (lf 7674728330355460833316) (lf 136904835899593) (lf 136904835899593)) (lf 3227941)) (node (node (lf 8707709976289488486540) (lf 8855464099248444571744) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 7010483402019495477262) (lf 1728595) (lf 1728595)) (node (lf 7449927727) (lf 1153049059767681072) (lf 7449927727) (lf 7449927727)) (lf 3178845))) (node (node (node (lf 13624254603) (lf 1523770) (lf 13624254603) (lf 13624254603)) (node (lf 105015642841239) (lf 1022439171941974048) (lf 105015642841239) (lf 105015642841239)) (node (lf 1567305453124927564) (lf 7231844337501482516506) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 16577781943) (lf 140753058463836) (lf 16577781943) (lf 16577781943))) (node (node (lf 1270064574753816586) (lf 100067235512366) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 13356277955) (lf 140752723607612) (lf 13356277955) (lf 13356277955)) (node (lf 64328745918533) (lf 1153024869437767712) (lf 64328745918533) (lf 64328745918533)) (lf 141304224686305)) (node (node (lf 3288670247) (lf 136354743648356) (lf 3288670247) (lf 3288670247)) (node (lf 51132727140365) (lf 8560009903114404757516) (lf 51132727140365) (lf 51132727140365)) (node (lf 909387) (lf 1153022670817132582) (lf 909387) (lf 909387)) (lf 3424565)) (node (node (lf 105015105872015) (lf 846753702403866636) (lf 105015105872015) (lf 105015105872015)) (node (lf 134154915823812) (lf 8560136005003482988558) (lf 134154915823812) (lf 134154915823812)) (node (lf 132506789224625) (lf 140749837140024) (lf 132506789224625) (lf 132506789224625)) (lf 3424615))) (node (node (node (lf 13758505101) (lf 123158993305676) (lf 13758505101) (lf 13758505101)) (node (lf 12416630952) (lf 1022439172210409508) (lf 12416630952) (lf 12416630952)) (node (lf 140202833862871) (lf 7674728324857902694426) (lf 140202833862871) (lf 140202833862871)) (lf 9445854497302006923448)) (node (node (lf 1297089471455625232) (lf 125356540198966) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13758963909) (lf 140754334285892) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798886) (lf 7969930276531855818784) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211529)) (node (node (lf 12416589993) (lf 8412724216084984234060) (lf 12416589993) (lf 12416589993)) (node (lf 6376005703) (lf 7010591487311040937996) (lf 6376005703) (lf 6376005703)) (node (lf 1859755) (lf 828759094633889840) (lf 1859755) (lf 1859755)) (lf 3227973)) (node (node (lf 11216124826914660876304) (lf 1022413881966198798) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441649815) (lf 7010483406417541988374) (lf 119311441649815) (lf 119311441649815)) (node (lf 811059) (lf 1153030368875036732) (lf 811059) (lf 811059)) (lf 3391859))) (node (node (node (lf 3288473613) (lf 126458870415456) (lf 3288473613) (lf 3288473613)) (node (lf 9224227824150620029098) (lf 1022431476434206768) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800609) (lf 6789149504627947126816) (lf 53332555800609) (lf 53332555800609)) (lf 141304224653501)) (node (node (lf 1351717) (lf 126456320278586) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 1022439175700070488) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 6789194542823244169252) (lf 62129454227529) (lf 62129454227529)) (lf 3162391)) (node (node (lf 6862972516324592599178) (lf 8486511197877514797142) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192777) (lf 8560172032700990390284) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980517101) (lf 1153029268558086192) (lf 16980517101) (lf 16980517101)) (lf 3244369)) (node (node (lf 483379) (lf 1022420479572934678) (lf 483379) (lf 483379)) (node (lf 12691900407449987498056) (lf 7674638250666331865110) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9224480056518695862450) (lf 972881979291402302) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3506557))))) (node (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 102266796662946) (lf 124804636835862) (lf 102266796662946) (lf 102266796662946)) (node (lf 12691900407449987383320) (lf 7305739397988488773654) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1024117) (lf 999906875724759108) (lf 1024117) (lf 1024117))) (node (node (lf 9731956877) (lf 138553901154406) (lf 9731956877) (lf 9731956877)) (node (lf 1548349) (lf 140752723509296) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600452128) (lf 8560036935707285307424) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 1139548161054703804)) (node (node (lf 125905692565667) (lf 8265060181606887161914) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352521) (lf 127558583386204) (lf 5973352521) (lf 5973352521)) (node (lf 108807751456828358694338600) (lf 1153018272636338212) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326231)) (node (node (lf 33538124849165) (lf 9298185951520720978006) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353741) (lf 999876089399181324) (lf 132506252353741) (lf 132506252353741)) (node (lf 15906676909) (lf 936845485690978352) (lf 15906676909) (lf 15906676909)) (lf 3473751))) (node (node (node (lf 1384593) (lf 123156980039726) (lf 1384593) (lf 1384593)) (node (lf 93696104703966975552176150) (lf 1022413883174158368) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 104576584825607806998102042) (lf 8560172038198548529174) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798679) (lf 999913472794525776) (lf 7986798679) (lf 7986798679))) (node (node (lf 1491095) (lf 139649520484396) (lf 1491095) (lf 1491095)) (node (lf 140200551866551) (lf 1022424880169648188) (lf 140200551866551) (lf 140200551866551)) (node (lf 1153045214162190496) (lf 828750298540867616) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 9445881521099733975230)) (node (node (lf 127005875314855) (lf 131956025983066) (lf 127005875314855) (lf 127005875314855)) (node (lf 745547) (lf 8559964867118130970636) (lf 745547) (lf 745547)) (node (lf 9150666052579048063144) (lf 1153035864822644772) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227943)) (node (node (lf 34637904994343) (lf 9150621013826612281444) (lf 34637904994343) (lf 34637904994343)) (node (lf 1794259) (lf 738668410388643854) (lf 1794259) (lf 1794259)) (node (lf 17114734831) (lf 855785090444673080) (lf 17114734831) (lf 17114734831)) (lf 3375457))) (node (node (node (lf 13624369291) (lf 1671244) (lf 13624369291) (lf 13624369291)) (node (lf 7010591510958326464662) (lf 1022413883442593828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338139) (lf 7674593216869081333786) (lf 6510338139) (lf 6510338139)) (lf 13872496543863466164280)) (node (node (lf 119859250946186) (lf 125356003328046) (lf 119859250946186) (lf 119859250946186)) (node (lf 55530236715075) (lf 1022435875420307518) (lf 55530236715075) (lf 55530236715075)) (node (lf 130307766132901) (lf 855771896305139744) (lf 130307766132901) (lf 130307766132901)) (lf 1157564758855909600)) (node (node (lf 7046766629) (lf 138553901154406) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939109294114947084) (lf 1153011673955860492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 109412288176133264657432618) (lf 7674701309857208188966) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3277113)) (node (node (lf 8781505959783715618958) (lf 1022431474018287628) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232775720983) (lf 8560181040999756775438) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445818464107209818288) (lf 8191210156016643063868) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 3359083))) (node (node (node (lf 96216999387275) (lf 139651667968076) (lf 96216999387275) (lf 96216999387275)) (node (lf 34638710399003) (lf 1022424878693253158) (lf 34638710399003) (lf 34638710399003)) (node (lf 139653010940122) (lf 1153049058291286042) (lf 139653010940122) (lf 139653010940122)) (lf 1007707)) (node (node (lf 15100813457) (lf 139650191573046) (lf 15100813457) (lf 15100813457)) (node (lf 6912925767) (lf 1044959921408114758) (lf 6912925767) (lf 6912925767)) (node (lf 9076870068535266394310) (lf 972865486616985632) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178765)) (node (node (lf 3959791659) (lf 8855464088253328293964) (lf 3959791659) (lf 3959791659)) (node (lf 12322848423588385046542) (lf 8560117989505461846028) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 1941613) (lf 7231970450385677025328) (lf 1941613) (lf 1941613)) (lf 3211591)) (node (node (lf 132503030849681) (lf 1022431474152505358) (lf 132503030849681) (lf 132503030849681)) (node (lf 122609976533143) (lf 8191075027137100775446) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007251) (lf 1153035866433257532) (lf 2007251) (lf 2007251)) (lf 3408249)))) (node (node (node (node (lf 1161964990027153418) (lf 100067101294636) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 11363716799950966112292) (lf 1022418280818081818) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 136904298930391) (lf 1153022669743390742) (lf 136904298930391) (lf 136904298930391)) (node (lf 2040053) (lf 936857580318883910) (lf 2040053) (lf 2040053))) (node (node (lf 10805715085) (lf 100067101294636) (lf 10805715085) (lf 10805715085)) (node (lf 8389107757) (lf 1022420481854636088) (lf 8389107757) (lf 8389107757)) (node (lf 123710025179297) (lf 7010555469509138186272) (lf 123710025179297) (lf 123710025179297)) (lf 14093884496544365527102)) (node (node (lf 125355601207458) (lf 123158993305676) (lf 125355601207458) (lf 125355601207458)) (node (lf 14027399367) (lf 140752723886174) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803303) (lf 7674674287159932289060) (lf 136905372803303) (lf 136905372803303)) (lf 3277083)) (node (node (lf 103915728511141) (lf 9372081014206750490710) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353681) (lf 5903633721598635327502) (lf 132506252353681) (lf 132506252353681)) (node (lf 9298240007367613317292) (lf 972874282710007856) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3277145))) (node (node (node (lf 1138699) (lf 1490998) (lf 1138699) (lf 1138699)) (node (lf 105015777091751) (lf 1022421579755667488) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331803290) (lf 8560226081394077073430) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16712130791) (lf 1153043564356943952) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825410071) (lf 9298077842039919706156) (lf 3825410071) (lf 3825410071)) (node (lf 1144019321196298414) (lf 972880880249536572) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 811043) (lf 7010609512704666730528) (lf 811043) (lf 811043)) (lf 141304359002353)) (node (node (lf 127005875364007) (lf 126458870415456) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504387) (lf 6493974566855176880140) (lf 14698504387) (lf 14698504387)) (node (lf 9150666052578913616040) (lf 1153049058962374692) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440941)) (node (node (lf 105015240155307) (lf 1022399588180606988) (lf 105015240155307) (lf 105015240155307)) (node (lf 14564352197) (lf 6936768483318561112078) (lf 14564352197) (lf 14564352197)) (node (lf 17114718383) (lf 8560181064089500958776) (lf 17114718383) (lf 17114718383)) (lf 3514795))) (node (node (node (lf 1207006482650996746) (lf 1867876) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 9076653869361651826838) (lf 1130506871569350692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523620447) (lf 1153018271965249562) (lf 8523620447) (lf 8523620447)) (lf 141303956185273)) (node (node (lf 1548443) (lf 8265060175009817395246) (lf 1548443) (lf 1548443)) (node (lf 1459221259681833026) (lf 1022425980218163268) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 9003074085041039229092) (lf 7305793446681575456800) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227907)) (node (node (lf 11342766245) (lf 139654889193596) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 7231916387398939181068) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941707) (lf 8191291208715307974694) (lf 1941707) (lf 1941707)) (lf 3440955)) (node (node (lf 62125695688749) (lf 1044959917515800588) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 1044913185855602702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958563) (lf 882808887232200764) (lf 958563) (lf 958563)) (lf 3285391))) (node (node (node (lf 11678113930) (lf 139652339056726) (lf 11678113930) (lf 11678113930)) (node (lf 94905178124558541550600218) (lf 1044959919260631078) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690051161) (lf 7010501426313609642016) (lf 53332690051161) (lf 53332690051161)) (lf 2056411)) (node (node (lf 11208532131) (lf 9371972910223507357750) (lf 11208532131) (lf 11208532131)) (node (lf 126457260597442) (lf 124808529150032) (lf 126457260597442) (lf 126457260597442)) (node (lf 62129454243941) (lf 999887084515459104) (lf 62129454243941) (lf 62129454243941)) (lf 3293453)) (node (node (lf 12550774955) (lf 9150621000632472748108) (lf 12550774955) (lf 12550774955)) (node (lf 7583965261) (lf 1153024868095590412) (lf 7583965261) (lf 7583965261)) (node (lf 7584194605) (lf 8560136023695180660784) (lf 7584194605) (lf 7584194605)) (lf 3375437)) (node (node (lf 1080961229026328744) (lf 140752723230734) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076798002144061571222) (lf 7305649325995941199894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023635) (lf 140750105575484) (lf 2023635) (lf 2023635)) (lf 3187075)))) (node (node (node (node (lf 13020446858) (lf 119858310889516) (lf 13020446858) (lf 13020446858)) (node (lf 1499191) (lf 1022431474957811738) (lf 1499191) (lf 1499191)) (node (lf 136904298930377) (lf 7969840199041750106134) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023543) (lf 999907975236386886) (lf 2023543) (lf 2023543))) (node (node (lf 14027071633) (lf 112161729380396) (lf 14027071633) (lf 14027071633)) (node (lf 16980091053) (lf 1022435875017654328) (lf 16980091053) (lf 16980091053)) (node (lf 141302345441489) (lf 7969786161343779700768) (lf 141302345441489) (lf 141302345441489)) (lf 141304358887647)) (node (node (lf 56628540203047) (lf 136353133035596) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270277) (lf 6493893502061884063756) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803301) (lf 7674692301558441803812) (lf 136905372803301) (lf 136905372803301)) (lf 3277089)) (node (node (lf 6936768500368374268044) (lf 8486529214475047567450) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1080987069898653840) (lf 6493974567954688507918) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7584210991) (lf 1044931877553274928) (lf 7584210991) (lf 7584210991)) (lf 3440987))) (node (node (node (lf 9597722763) (lf 125356540198966) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669479) (lf 1022431475360464928) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057755) (lf 1153049058022850582) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114783959) (lf 140751984623704) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 8855464070661142249516) (lf 5973155865) (lf 5973155865)) (node (lf 1144019321196298414) (lf 1044938474623098940) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1859747) (lf 846764697050382368) (lf 1859747) (lf 1859747)) (lf 141304358904033)) (node (node (lf 1035927981531652258) (lf 139653010145376) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921869) (lf 7305631306099873546252) (lf 44535388921869) (lf 44535388921869)) (node (lf 892971) (lf 1153018272770555942) (lf 892971) (lf 892971)) (lf 3260721)) (node (node (lf 105015240155279) (lf 1022408384273760268) (lf 105015240155279) (lf 105015240155279)) (node (lf 1777861) (lf 7231970431693979353102) (lf 1777861) (lf 1777861)) (node (lf 13577312605488510992432) (lf 1153035866164822072) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3457381))) (node (node (node (lf 11610988683) (lf 2064508) (lf 11610988683) (lf 11610988683)) (node (lf 8120639513) (lf 1022431475628900388) (lf 8120639513) (lf 8120639513)) (node (lf 8523604055) (lf 7674692296060883664922) (lf 8523604055) (lf 8523604055)) (lf 9445854497302812360888)) (node (node (lf 103364831690892) (lf 117659958689846) (lf 103364831690892) (lf 103364831690892)) (node (lf 13758931139) (lf 1022439174357893188) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 8560172043696106668064) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 11879653541) (lf 8265123241897275113548) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027697804) (lf 8191147079233580695564) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1958091) (lf 7010591507102250238000) (lf 1958091) (lf 1958091)) (lf 3547567)) (node (node (lf 11215841098488869093392) (lf 1022405085873045518) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610110881991) (lf 6493974572352735019030) (lf 122610110881991) (lf 122610110881991)) (node (lf 974931) (lf 7674737350748855124028) (lf 974931) (lf 974931)) (lf 3457393))) (node (node (node (lf 3288473615) (lf 138553095848026) (lf 3288473615) (lf 3288473615)) (node (lf 103916399648939) (lf 1022420481317765168) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332690018337) (lf 738678305993293856) (lf 53332690018337) (lf 53332690018337)) (lf 14020088513050675347516)) (node (node (lf 12013854883) (lf 119859250413626) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 140754334384208) (lf 1646665) (lf 1646665)) (node (lf 62129454243913) (lf 1153049058693939232) (lf 62129454243913) (lf 62129454243913)) (lf 3244303)) (node (node (lf 11745452171) (lf 9298140915524447191126) (lf 11745452171) (lf 11745452171)) (node (lf 62127843418185) (lf 7674728317161321299980) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389500973) (lf 7674728336952530599984) (lf 8389500973) (lf 8389500973)) (lf 3457359)) (node (node (lf 1080961228892078224) (lf 1022408384944848918) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777753) (lf 7674593214670058078230) (lf 1777753) (lf 1777753)) (node (lf 1859795) (lf 7674737351848366751806) (lf 1859795) (lf 1859795)) (lf 3416479)))) (node (node (node (node (lf 335897) (lf 1425454) (lf 335897) (lf 335897)) (node (lf 34638307680295) (lf 140752723329050) (lf 34638307680295) (lf 34638307680295)) (node (lf 51133398278171) (lf 1153024868766679062) (lf 51133398278171) (lf 51133398278171)) (node (lf 8121147447) (lf 972891874896052304) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 140752723574840) (lf 69823216705591) (lf 69823216705591)) (node (lf 1153045214564909264) (lf 6936804522011184791584) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 140204310257855)) (node (node (lf 10847144912193109426215) (lf 131955757547606) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 15638143177) (lf 6051207673089068548108) (lf 15638143177) (lf 15638143177)) (node (lf 136904835899561) (lf 8560172045895129923620) (lf 136904835899561) (lf 136904835899561)) (lf 3309861)) (node (node (lf 8707709974640019669132) (lf 9298185957018279116896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107619411) (lf 7231844330904412749838) (lf 6107619411) (lf 6107619411)) (node (lf 1040495) (lf 7231970454783723536440) (lf 1040495) (lf 1040495)) (lf 3195229))) (node (node (node (lf 10403045515) (lf 112162668904506) (lf 10403045515) (lf 10403045515)) (node (lf 100617327796375) (lf 1044959918857977888) (lf 100617327796375) (lf 100617327796375)) (node (lf 1567320846489067610) (lf 7674566195271317061658) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 16577650871)) (node (node (lf 12550627467) (lf 102266258800686) (lf 12550627467) (lf 12550627467)) (node (lf 13624729795) (lf 140750105829436) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280644) (lf 7231979448788838760480) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141303956250849)) (node (node (lf 3825541159) (lf 138553766936676) (lf 3825541159) (lf 3825541159)) (node (lf 51132458639373) (lf 6789140486433576091660) (lf 51132458639373) (lf 51132458639373)) (node (lf 909355) (lf 7231970444888118886438) (lf 909355) (lf 909355)) (lf 3473717)) (node (node (lf 7010555477762724118670) (lf 1022420478901846028) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761367) (lf 1153024868229808142) (lf 1761367) (lf 1761367)) (node (lf 141303419117745) (lf 1153049060304551992) (lf 141303419117745) (lf 141303419117745)) (lf 3457383))) (node (node (node (lf 13758734477) (lf 125358016593996) (lf 13758734477) (lf 13758734477)) (node (lf 16644513974) (lf 1044959919126413348) (lf 16644513974) (lf 16644513974)) (node (lf 140202699612375) (lf 936833391063072794) (lf 140202699612375) (lf 140202699612375)) (lf 9445854496202495295672)) (node (node (lf 158336117121048) (lf 126456051843126) (lf 158336117121048) (lf 158336117121048)) (node (lf 15369576645) (lf 1022431477910601798) (lf 15369576645) (lf 15369576645)) (node (lf 131407277777095) (lf 936836689597956128) (lf 131407277777095) (lf 131407277777095)) (lf 3227913)) (node (node (lf 15637815465) (lf 8486511192379956658252) (lf 15637815465) (lf 15637815465)) (node (lf 5436399631) (lf 7231952416195958210572) (lf 5436399631) (lf 5436399631)) (node (lf 2056395) (lf 8191183127821809025072) (lf 2056395) (lf 2056395)) (lf 3260741)) (node (node (lf 97318524526761) (lf 1022418280012775438) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804250415255) (lf 7231844335302459260950) (lf 135804250415255) (lf 135804250415255)) (node (lf 111830139851395718072385586) (lf 7969930291925018607676) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3424627))) (node (node (node (lf 5435957261) (lf 139653010145376) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150620029082) (lf 1022435874480783408) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555735073) (lf 6936723457217891975200) (lf 53332555735073) (lf 53332555735073)) (lf 1153060609606975724)) (node (node (lf 3020202019) (lf 131953878499386) (lf 3020202019) (lf 3020202019)) (node (lf 7047028807) (lf 1044959922616074328) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 7231916400593078714404) (lf 62129454227497) (lf 62129454227497)) (lf 3211543)) (node (node (lf 1417261) (lf 8855446079352376918102) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 1153029266142167052) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177933) (lf 7674737344151785357360) (lf 16175177933) (lf 16175177933)) (lf 3260753)) (node (node (lf 3959873587) (lf 1022424877619511318) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438467608) (lf 8560081966206000955414) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389599349) (lf 7674737355146901635140) (lf 8389599349) (lf 8389599349)) (lf 3539325))))) (node (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 3825623077) (lf 1022439171270885398) (lf 3825623077) (lf 3825623077)) (node (lf 15101272279) (lf 7674674279463350894614) (lf 15101272279) (lf 15101272279)) (node (lf 958565) (lf 1044942872669552708) (lf 958565) (lf 958565))) (node (node (lf 10805715087) (lf 139653412798566) (lf 10805715087) (lf 10805715087)) (node (lf 4094124077) (lf 140749300523056) (lf 4094124077) (lf 4094124077)) (node (lf 12986944728738332016672) (lf 1153012774809681952) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 2089087)) (node (node (lf 125905692598437) (lf 9298077849736501100602) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047094345) (lf 17181728860) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205353373736) (lf 6936804524210208047140) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162395)) (node (node (lf 90673421238059478307651620) (lf 8855473100950141190230) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085556881) (lf 140746884349964) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980484301) (lf 8191291214212866113584) (lf 16980484301) (lf 16980484301)) (lf 3178841))) (node (node (node (lf 1646737) (lf 126455514972206) (lf 1646737) (lf 1646737)) (node (lf 105015777091763) (lf 1022418281220735008) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610245001371) (lf 1153030366324899862) (lf 122610245001371) (lf 122610245001371)) (node (lf 7986798647) (lf 1044949469739319376) (lf 7986798647) (lf 7986798647))) (node (node (lf 1753239) (lf 8043699245025388494892) (lf 1753239) (lf 1753239)) (node (lf 140200551866543) (lf 891816086956720188) (lf 140200551866543) (lf 140200551866543)) (node (lf 827491) (lf 8191183119025716002848) (lf 827491) (lf 827491)) (lf 9445881521099197104318)) (node (node (lf 100617059360931) (lf 136354072559706) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758980291) (lf 7674539165976971395084) (lf 13758980291) (lf 13758980291)) (node (lf 8855486620552901755048) (lf 999889283538714660) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3260711)) (node (node (lf 26941189316623) (lf 9298276032309361573990) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728707) (lf 8560027918612425900046) (lf 1728707) (lf 1728707)) (node (lf 16175194287) (lf 7674728341350577111096) (lf 16175194287) (lf 16175194287)) (lf 3408225))) (node (node (node (lf 7453250302387237781643) (lf 1753174) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925158) (lf 1022418281489170468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701915) (lf 7231916395095520575514) (lf 69825498701915) (lf 69825498701915)) (lf 13872496543863466033208)) (node (node (lf 1319067) (lf 136351119769646) (lf 1319067) (lf 1319067)) (node (lf 55530505183301) (lf 999903577525436478) (lf 55530505183301) (lf 55530505183301)) (node (lf 134705812644005) (lf 8191210140623480274976) (lf 134705812644005) (lf 134705812644005)) (lf 1157563659344281824)) (node (node (lf 3825606697) (lf 136355548954736) (lf 3825606697) (lf 3825606697)) (node (lf 114912724082885) (lf 7674593209172499939340) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958125) (lf 7674728331454972461094) (lf 1958125) (lf 1958125)) (lf 3309881)) (node (node (lf 8781505959233624260750) (lf 1022435872064864268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 1153030365788028942) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818464106941382832) (lf 8560145037491505184828) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3391851))) (node (node (node (lf 95667176464522) (lf 119861129461846) (lf 95667176464522) (lf 95667176464522)) (node (lf 34638576050203) (lf 1022431475763118118) (lf 34638576050203) (lf 34638576050203)) (node (lf 139653010940118) (lf 6125057710773940551712) (lf 139653010940118) (lf 139653010940118)) (lf 1007675)) (node (node (lf 15033704592) (lf 9298077847537477845046) (lf 15033704592) (lf 15033704592)) (node (lf 12027736550504451858498) (lf 140752723689542) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9076870068535266394278) (lf 8191327234213792120864) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3195149)) (node (node (lf 3959808043) (lf 9150611993433217990732) (lf 3959808043) (lf 3959808043)) (node (lf 12322920488879407054862) (lf 7674692288364302270476) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7584194661) (lf 7305757426680649449520) (lf 7584194661) (lf 7584194661)) (lf 3260743)) (node (node (lf 132503030833321) (lf 1022435872199081998) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804116066455) (lf 8560009908611962896406) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007219) (lf 972880879779774524) (lf 2007219) (lf 2007219)) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 1409068) (lf 1335435) (lf 1335435)) (node (lf 1387172460931514418) (lf 846761398985261082) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 15101272265) (lf 7231970436092025864214) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 8560226107782356140102) (lf 16980549861) (lf 16980549861))) (node (node (lf 11879456909) (lf 9371765739143089799212) (lf 11879456909) (lf 11879456909)) (node (lf 12685107373) (lf 1022421581366280248) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490641) (lf 7231916398394055458848) (lf 141302345490641) (lf 141302345490641)) (lf 115457101795695841518534718)) (node (node (lf 125355869642914) (lf 125358016593996) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564270279) (lf 140754334498910) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404873) (lf 828752497564123172) (lf 132506789404873) (lf 132506789404873)) (lf 3178785)) (node (node (lf 97318390243469) (lf 8412724223781565628506) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898653896) (lf 6789077437138304417806) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7584211047) (lf 8560262124484747264048) (lf 7584211047) (lf 7584211047)) (lf 3342681))) (node (node (node (lf 1006739467) (lf 112162400469046) (lf 1006739467) (lf 1006739467)) (node (lf 105015777091735) (lf 1130507970812559392) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020317460381850) (lf 1153035863883120662) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16712130775) (lf 1153049061915164752) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972893719) (lf 8265123224305089069100) (lf 5972893719) (lf 5972893719)) (node (lf 139650796044470) (lf 1022435875286089788) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876195) (lf 7231970441589584003104) (lf 1876195) (lf 1876195)) (lf 141304359002337)) (node (node (lf 819750800968704162) (lf 131956428636256) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 14698504331) (lf 6789122472035066576908) (lf 14698504331) (lf 14698504331)) (node (lf 909421) (lf 6789194543922755797030) (lf 909421) (lf 909421)) (lf 3457325)) (node (node (lf 97318524510351) (lf 1022401787203895308) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777875) (lf 7674638246268285353998) (lf 1777875) (lf 1777875)) (node (lf 1974385) (lf 936849883737489464) (lf 1974385) (lf 1974385)) (lf 3375461))) (node (node (node (lf 9887797121270329483274) (lf 1884262) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 9076653868811560468630) (lf 1022421580024102948) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376087639) (lf 7231952423892539605018) (lf 6376087639) (lf 6376087639)) (lf 141303956054201)) (node (node (lf 1319053) (lf 8855446057362144362542) (lf 1319053) (lf 1319053)) (node (lf 1459221259950268482) (lf 1022431477776384068) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 8707908163813707907236) (lf 7674728328156437577760) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3293443)) (node (node (lf 11879653543) (lf 8265105227498765598796) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 7305703363693911605260) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 8560226090190170095654) (lf 1941675) (lf 1941675)) (lf 3473723)) (node (node (lf 62125695688745) (lf 140752723214348) (lf 62125695688745) (lf 62125695688745)) (node (lf 103367511432038939215151126) (lf 1153043559927758862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958547) (lf 8191237177614407335996) (lf 958547) (lf 958547)) (lf 3375473))) (node (node (node (lf 1187857) (lf 123159932829786) (lf 1187857) (lf 1187857)) (node (lf 94905178115550791936065562) (lf 140752723427366) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690051153) (lf 7231862355198526914592) (lf 53332690051153) (lf 53332690051153)) (lf 2056379)) (node (node (lf 11476967587) (lf 9371981917422762115126) (lf 11476967587) (lf 11476967587)) (node (lf 1035945575462789314) (lf 1022439175163199568) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 66527500755045) (lf 1044923081460252704) (lf 66527500755045) (lf 66527500755045)) (lf 3326221)) (node (node (lf 11611234443) (lf 9298194953222417596492) (lf 11611234443) (lf 11611234443)) (node (lf 6510223433) (lf 7674701295563557027852) (lf 6510223433) (lf 6510223433)) (node (lf 8389501029) (lf 1153024870511509552) (lf 8389501029) (lf 8389501029)) (lf 3457357)) (node (node (lf 8855234388183685070992) (lf 140754333843470) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076770979996205891734) (lf 7674584207470803320854) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023603) (lf 1153043563014766652) (lf 2023603) (lf 2023603)) (lf 3219847)))) (node (node (node (node (lf 204817) (lf 123156845821996) (lf 204817) (lf 204817)) (node (lf 34638441930791) (lf 1022435873004388378) (lf 34638441930791) (lf 34638441930791)) (node (lf 1117015867454570696) (lf 846759199492243478) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523817079) (lf 8560289158177139441734) (lf 8523817079) (lf 8523817079))) (node (node (lf 14027202705) (lf 117659287601196) (lf 14027202705) (lf 14027202705)) (node (lf 138551150198956) (lf 124806918537272) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709622460577) (lf 792721501521838112) (lf 123709622460577) (lf 123709622460577)) (lf 141304358887615)) (node (node (lf 10846928735012546469922) (lf 138552156323916) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 15638012101) (lf 7674485122781442850828) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 8191201135623248773156) (lf 132506789388489) (lf 132506789388489)) (lf 3178789)) (node (node (lf 8707709976289488486564) (lf 9372081016405773746266) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080987069898621072) (lf 6789122473134578204686) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 8523735143) (lf 140749300269104) (lf 8523735143) (lf 8523735143)) (lf 3473755))) (node (node (node (lf 10403029131) (lf 126456051843126) (lf 10403029131) (lf 10403029131)) (node (lf 135802102669463) (lf 1022435873407041568) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605901) (lf 6936696432321592819738) (lf 68725718605901) (lf 68725718605901)) (node (lf 17114783927) (lf 1044957166320730204) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 8855473077860397006892) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 1044959920737026108) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 8191201133424225517600) (lf 1876069) (lf 1876069)) (lf 141304224751857)) (node (node (lf 1384489) (lf 126459138850916) (lf 1384489) (lf 1384489)) (node (lf 51132727140421) (lf 7674566187574735667212) (lf 51132727140421) (lf 51132727140421)) (node (lf 909411) (lf 7674674288259443916838) (lf 909411) (lf 909411)) (lf 3309873)) (node (node (lf 131403519221903) (lf 1022413881831981068) (lf 131403519221903) (lf 131403519221903)) (node (lf 2007257) (lf 7674692289463813898254) (lf 2007257) (lf 2007257)) (node (lf 13577312605488510795824) (lf 999900278654992440) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3359079))) (node (node (node (lf 13758472331) (lf 2080894) (lf 13758472331) (lf 13758472331)) (node (lf 11511308765289750265880) (lf 1022435873675477028) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123710025195735) (lf 846761398515499034) (lf 123710025195735) (lf 123710025195735)) (lf 9445854497302812229816)) (node (node (lf 1318945) (lf 119858981978166) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 1044959921273897028) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 7674737335355692335136) (lf 57731273252903) (lf 57731273252903)) (lf 3383707)) (node (node (lf 12416524453) (lf 8412697194487219961932) (lf 12416524453) (lf 12416524453)) (node (lf 1062962225558880396) (lf 8560081960708442816524) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958059) (lf 7231952435987167510576) (lf 1958059) (lf 1958059)) (lf 3178821)) (node (node (lf 91882494582086001678942224) (lf 1022407284896333838) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804653084887) (lf 6789122477532624715798) (lf 135804653084887) (lf 135804653084887)) (node (lf 974899) (lf 7969885255928744820796) (lf 974899) (lf 974899)) (lf 3482023))) (node (node (node (lf 5435957263) (lf 139652607492186) (lf 5435957263) (lf 5435957263)) (node (lf 105015911276699) (lf 1022424879364341808) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332689952801) (lf 8191093047033168429088) (lf 53332689952801) (lf 53332689952801)) (lf 14020088513050675216444)) (node (node (lf 12013887651) (lf 123157785346106) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 124809066020952) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243881) (lf 7231871364596804927524) (lf 62129454243881) (lf 62129454243881)) (lf 3260687)) (node (node (lf 12550758563) (lf 9371927891819419615318) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192781) (lf 882782498953134092) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315497005) (lf 882802290162434096) (lf 7315497005) (lf 7315497005)) (lf 3490127)) (node (node (lf 1466419) (lf 1022418280549646358) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 6789194535126662774806) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859763) (lf 7969930293024530235454) (lf 1859763) (lf 1859763)) (lf 3441021)))) (node (node (node (node (lf 598041) (lf 112161863598126) (lf 598041) (lf 598041)) (node (lf 34638307581975) (lf 140754333941786) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 7674701301061115166742) (lf 51133398212635) (lf 51133398212635)) (node (lf 8523800679) (lf 8191327260602071187536) (lf 8523800679) (lf 8523800679))) (node (node (lf 1252030384833749010) (lf 131952938975276) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 69823216705583) (lf 855787289937690684) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976446263456) (lf 7010591498306157215776) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 140203773386943)) (node (node (lf 10847144912193109418018) (lf 136353804124246) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663051) (lf 6789077436038792790028) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 936838888621211684) (lf 136905372803273) (lf 136905372803273)) (lf 3326245)) (node (node (lf 8707709976289488437388) (lf 9371972933313251541088) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107586627) (lf 7674566188674247294990) (lf 6107586627) (lf 6107586627)) (node (lf 8523735087) (lf 7674692312553558081592) (lf 8523735087) (lf 8523735087)) (lf 3244381))) (node (node (node (lf 11476787339) (lf 123157785346106) (lf 11476787339) (lf 11476787339)) (node (lf 105015642742935) (lf 140752723378208) (lf 105015642742935) (lf 105015642742935)) (node (lf 1567320846489067596) (lf 8560009910810986151962) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 2039929)) (node (node (lf 14698111115) (lf 112161863598126) (lf 14698111115) (lf 14698111115)) (node (lf 14161600707) (lf 140754334220348) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280612) (lf 7305766425083811184672) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 1157564759124410608)) (node (node (lf 7046766631) (lf 139653278580836) (lf 7046766631) (lf 7046766631)) (node (lf 59929625468941) (lf 7674584201973245181964) (lf 59929625468941) (lf 59929625468941)) (node (lf 811083) (lf 7674692302657953431590) (lf 811083) (lf 811083)) (lf 3424567)) (node (node (lf 8781505959783715651750) (lf 1022421578413490188) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106587207) (lf 7674728318260832927758) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445818464107210014928) (lf 7305766440476973973564) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3211625))) (node (node (node (lf 918828891648401546) (lf 126457528238156) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 136351858475176) (lf 140752723410980) (lf 136351858475176) (lf 136351858475176)) (node (lf 1144037465621479638) (lf 8191291202118238208026) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 2056315)) (node (node (lf 158336117121040) (lf 131953610063926) (lf 158336117121040) (lf 158336117121040)) (node (lf 15369609413) (lf 1022435875957178438) (lf 15369609413) (lf 15369609413)) (node (lf 135805324288199) (lf 8191291205416773091360) (lf 135805324288199) (lf 135805324288199)) (lf 3260681)) (node (node (lf 15637881001) (lf 8855446073854818779212) (lf 15637881001) (lf 15637881001)) (node (lf 6376005647) (lf 7305739392490930634764) (lf 6376005647) (lf 6376005647)) (node (lf 2056363) (lf 8560118009296671146032) (lf 2056363) (lf 2056363)) (lf 3293509)) (node (node (lf 97318524526737) (lf 846754801915494414) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609976631495) (lf 7305631311597431685142) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023669) (lf 936852082760745020) (lf 2023669) (lf 2023669)) (lf 3473779))) (node (node (node (lf 3288604689) (lf 136354743648356) (lf 3288604689) (lf 3288604689)) (node (lf 9224227824150619963546) (lf 124806381666352) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287299617) (lf 7010510433512864399392) (lf 53332287299617) (lf 53332287299617)) (lf 9445872513900345131196)) (node (node (lf 6778331173) (lf 136351925076026) (lf 6778331173) (lf 6778331173)) (node (lf 5436416069) (lf 140752723837016) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 7674638258362913259556) (lf 66527500738601) (lf 66527500738601)) (lf 3227927)) (node (node (lf 33538393350181) (lf 9371954913417183887446) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461164236816) (lf 8560226075896518934540) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177901) (lf 8560181059691454447664) (lf 16175177901) (lf 16175177901)) (lf 3342673)) (node (node (lf 12550856883) (lf 1022425977131155478) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449987498008) (lf 1153018271696814102) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8121131109) (lf 8560181070686570725444) (lf 8121131109) (lf 8121131109)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p27661 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19442a981e90b8a1434290893f096e3cbc2af802b01223a740cc4f4d8c0e3cf63f487dd8fba177274ec66d0cd617cc2f4810d002600ac1c68acb05da3a741f789751e7929363f0878a932f1c3c378c7ed0de126363f0871292eb19b43358975132e113c4c641e99e6e24fc79781e891c7240414e88e283d3148401584b70cde07a408889010cde0a5c4518287020229323bcc7791e971fbc373497588a611544ba4f4984363a8a79bcf2f0bd2154c2f08f369e8f056c015493f9e5e17a42a985e1127e145479bc5c11d5716fc75586549e5f17a42a985e10a3e16fc18c8652933f0254015493f927e2afc4cf82891279267e33788f8927f24fc2f085e91e6e195428f85210cae3cbc49e8a41133e154c2e28f43812600aa49fc5e10bd23cdc32a86571e5e24f449f8f431e8e17a42f086570cda19ac208840b131e25e42288f3c9e8f2bd423e8b089e8b1b9c3f786fc9e87147c290899f961219b42088f43086a267c0154f438056263c1c4843912ad24fe797866b127d3d062058f3d88be2c3a79cc02302061c6436d499f8cda19ac1c4838d133e256c768898e9e6f3cdc328851f02be3cbc79c8f3c9e7f101436fc0230dbe1e3279ec5530b8a17cc2af866f0bc20eec14b80d30332043400982e1071200aa79cc0d31e5e3cdc2dd8af50aba27441aa8f389e7707a40154f39921e0cec5844f378bd2154c2f085c10b7e194c79ac15b1e67025c798c31900551c6e3f0871a9e5f17c42a9866f0bc214542e084cd031a0a5a796c08b00553cae0f085a7038539163348e449e530afc15d83ba9e4f02540734e4d851e393276dc66b0b5a3b6a792c66b0c6616a43514ea98cda3aa277cc6691d513afe04980e68f8b3be435147838fd21e0a3c9c3a508510e561ca87928f5b15142d98ebf0f891dde3d687769d5f164422886211c953aae0ad809700551d463aa87508f7b1f5c3de47ff8a8a3abc3a7468b8cce0a7475545d78ffe1d24331868b0bae09a2791ce6d0fe13c862da81c9037d3c7e1ce844308413c7601481f49e371fd43d34f198cde0a9c2d68563084e0cbc1968f1305051dc63f888010ee13c5e30f85970d113c5604480689e27080c00a4f118ab217d42174f0f85ca1362786c5e704063c2e1dd8f0985aa005276ac15b04c11f1e18b802a8f271e4c3e38ed49e0f0ca41d2842e9e0b19bc0bc82811c86080c7664f038af61b12780c70f0e0f1fb43834eff8e2a390636f802282f319bc2b0817702f239023a1c7e10e853bf60ac852a8e8f1e8c3a343cf873a0f3a774c4071dd13bee33782a70d4d3be62f7827a9def164434447c98f92151277ac5a50d413bce31a86a08da71b4c3f94ef186da16da75ec665064615cc75e46d78dae1fc433a4eef82e6158a776c66f02e60a9c2d686a90bde0a0a775c2df06a13ba61d183ec9dcf19bc0b982a70b5a09ec2f786a89dc7162c7714ee582da0a3c771c05d03351e4640087908d1b198c3464ee18c221a0276fc59d0d19399e3378e668f57169435346d58daa1eaa1f8c6c11c7107c61d3801483db07c401281ec87d70fc42f683ea9dbb167c331862305421a2a76dc2a70d453b6615486a29daf12c425a81309c97392c3444ed5884217642a24ed38dae1f142a247998daa1e62768c573086e397e22986631da219cc3f886d70f221ffc72f4ed188a60c942ce86630b96173c3448ec908413b3e3fa87929d9b0cbc19680149d970cac19380149d930e543c94eb39d662012763c4b3096a0052762c62108aa1a223b7c7d70edd3b0e3f987f50fa13b0672387ce9d7f20043e74ebd90061b4c3c987ff0dae1fc421b86730b9e108275dc5911d73198c3454eb7895e183c2c084cc9d6b3a943ff4eb38fd21eea758c5450f2e3abe3eb87c89d5b01740ce4eab83fa09a20d1c5350a8616dc0d183668d13198c3444ea98c2219f2753c7911d4b20043f84ea384ae008c3a286df8f9a1b7a750c2bb05d93a7e0a680ed02193a76117825a9d371fbc3884e99875210aa74bc07901b13a56052863d014d38fe31d8e3e87a30f441eb85fa9d273a4c644814b19313a4e0a38149195139fe27183111cfd3a4665f82fd19913a367468cd505fe3382666cccd05f20bdc6674ccd99ae0bfc6664e8f9d1e336417b8cd49d1f0bf41818ccc84f30af417541b9837209e4079817a9d1b0c1c1818cce85e70bcc1788e8b86160c341a84e8982a200aa743c4270ac53a160b4858b1d070ca42b14e818fde1cca73fc13300260bba73ec30d072d39ee188802a9cf333d42d88ce29cef12c433586330bf539d618d864d0b7214aa38cc7ef0e3139ce0a680ed026539c6047809119251d8e3f6876287030e040154e6f863600aa736c8010e9139ae72d8480872b1b4c401438f871e009c1ca434586d60c841a24e69895e132a733c27d04fe179c2a786849ccb1bfc3f086f49cc718f42fd4e618cda0ca42174e5f8cc6167419286890baa108272ec3150ca5396e72387a49cb312bc16f84d29caf18142ba828d0ce93956401874b8fea1d2a729c1fb04d139461b584809c9f198c3c887930dae1b4c3f888030ce614bc3444e4d82da09fa725c54510061fd43e34e498bfa15cc33a4e4790021ffa722c6110d09390e21785f90501390621783ab002938fe25885ab025a13a2179c2bd05e538f631b86a88a4b112419082e506c5148e29180290a49) (q (ReplayFast.packedGroup 6 0x19f27aac39d086e3c7e19184209e33051c7514f0f82ba149a76cc32508413abe36d873703b53ab61fb864284e3059c1384e5382ba14aa3b9c7731c871e0c1e64e05811201aa400c1630f851fd615d82ee8fdf181c7aa47ed82e63c623f4c6631d5d068e2d081a28fcf077c7b047e1895e3812265c4af09951f7e3128f0e8f8b19ac3e247d98cde390a292c5990a49165e25485968faf19b47ab47d58cd63b620d7c66f035d1f363338e528f97056c7a147c98cca3c7a3dbc58b1d5909b6333826c897b129c25e44d98952136226dc4a909b51ec63fa87b08dc32004370477d90021eda3aec7cd0eb91c9e3e687268dd71f3437547358f9a1cd237bc7cd0ded1d9e3e6877c8eb71f343b346cd8fc21b323aac7e10eb51c963f087248dff1f8437f47318eaa1cc23e1c7d70f911f063eb87d48f671fa43f3473b8fd21cea3d0c7e90f651d4e3a987a08ec31d4c3b047a38ea61f0a3c7c7530f1d1dfe3a9877e8ed71d4c3b5479d8f461f0239bc7a30e6d1ca63d187288e3b1e8c38e46cb8fde1b2a3acc7ef0f391c863f787588e131fbc38446c98fda1b22371c7ed0e4117763ef85dc8dc31f642ee45458f961512011c6e300451b6e37080228db31b6c01146d18db2008a006c6d100191b3e367800c8d9b1b3400646cb8d960032260c0fb09813b7e3318ede84d3199c13442718cce09c2135c66704d509be333826e8ce7198433946798cc219e2724c6611c911a3e331868e8847199421144258cca1092210c665084112fe25384be8983129c2604f5989663d627a8c66b1ea12bd63358af495b712c456d4ee58b163b920f4c66903d139363378e4c9e5705a479547ab8cd61eaa77ac66b1de93bee2d68efa9de719ac7794ee18cd23b82762c59d1d893a663368e988373010c0dc4e7f82a639fa738c08d1ce139d60af8e748d4b19ac35246a38cd61a8a353c66b0d4d1a8633586a08d5319ac3544e3d8cd638f2216c66d085910ae336842a850719bc14144318cda10c2214c66d085110be336842e8f2719b43c946818cd21a0207cc4b501f10b0625982c089d312c427444cd895e1332268c4af09a1139e25884e689cb12c4272427b8cde09ea13ec66f04f909fe337827e850319bc1404e578cc2395a267c4af099d134e25784d28d0b19a434246838cd21a0a33fc6690cfd19f6334867c9e0f19b47834a418af22902788c66d1e212d160c1817f16891b26364800c9edb1dec1bf4f6b8082158a464c9491192073445142bf85de12cc15f85fa9ed332ec6f2847f1bd53d9e2ad8559008e3b1a7b2c39108b20cc22cbc59709b53d8e0458f5a9ec305a40458091038239cc0cc4f5f857a0bb27aec5e30bd6194a7adc04100d1397630585150ca5061e2b88101030d381625a855b021a0662693ce371a4e12e470244cb8c163974265465d8c5e183420586568cb7196c2ef865c9eb30c3c18a82c09eaf18341d285fa84b3096401546d78cc21b5a78dce470f5d166e254859b0c4e3d5a3f9cf1b0fe53d5e08a84da8baf19842eb4f55894e1ebc39c84bf041a13ac12886549ea7180c2b786758cc219d2797c4b11e5d3d463158af49e9f18ac76d473d8e7a1cbe3eb872e9e8312340734f3785ca2b8a33bc6610ced394e0b38e529e5f14343168ada9d4b143474ec5a30b81175e33a8ea50bad1dd63eb87748e93114434446d78dae1d2274dc2050bf52c3e3338167053609a23dac7b50fae1cf2396c7b30fd21cb23eec7e907361f722f9c3050be52c260808a4a94db04e453645f38be6008a0d7c1af036a0a0a580c0230be6014a57ac5a50d452b6e2d184e6948312bc52047bb8f761fa43b94a418c16145426549ef88160fa24e8c7d70f691b763f086dd00451e2e40e829f107507a67978f370a42154c0f485c51e8614342d7863f15ea290404089d1160202cc23f8e9d15ea2c0418283bd08061e2c3f0877b06fe3a6c7508adb066e2c224e8caf51d3a00ac04489ef13a20d7c1ea8b0e9d3b0bc474dc9d11d0302240154ae9836204c250fc7870df71fb437d47db8fea1f6c2ee49d195ea2ba41ae89ee931b10d472f41e99e6e148479781e9005525c61468289112124fe06d85e1931a1bfa0f4cf2f127e3cdc0f489710b761434275863f00de024404a808b0bc11b9e3738e8103b5197e18084048bc3180c2b784a70cbe2a245808a4113a227bc059802f0bc219cc3fc87d70f6a12fc25e814103020c04011804b0be73d2c36d45e1960202cc2f985e108f60eec7508ae905f610144bfc78b0fc225de38980e292e325d41c6840b0cda19ac4b849758a4200aa4b8c45f161e19ac4b88395888a0e54227897e92e319b43358975132611544b849758cda19ac2268929889225da2f4c921072b114448d41e99e6e14342908f2f0aa607a42e28395129a24a42f485e10cae19b43358f40925324a4335866f0056022c158855f0aa60704494866b0cde0abc11f84410bd219b42f9866f12ea0fcc1768011018a2c2450f841b10e92b2e74d86e6929b0e340154929959600ac14c855f0aa624a21cac55303d2171479b85211e5e157c1ca8299005624a604581c30cd619bc480894d053e232239fc7e90e7d0e5679b85211e5e00ac74e855303d2171479b850d127e19b4335865f0cde0e341c4894d1252240445189451266245c2cb861f02ca15c4223832508660e543474e9d9e6e) (ReplayFast.packedGroup 6 0xc0c17b82ff067a332465f8cc102b239ec0458b9b005e013437486ed0eaa1cdc0668cad058a138c63f81a720b90b1683c84b7059e0adc17641d7a0e232f417b8cbf20ce06040eb907f02a631fc075815f193e03bc661801b00420bd4662833d00a61ba438d8725020608241628cad019a30e401886cd01362f6c1ed80a9042a046c26a82f0a0ff03bc6618e7b197e0bdc83d507d87b6029a83dc3b51979075e0eb906799920c0c163d0711979075e8388cbd05fe33040458b9b005e060400d9067004a41c465e82ff1982022c5cd81d7000e0bdc65f818101de330c01082f5020612dc163907909aa138c83d8c7ea0f30094294840b05e1075e01782f7197e06040778cc30036008417a804b0dd21bb4372871b0e6e41e408180e901d631fc27181310342075c2d782f1081614aa83cc2f7197e006c01082f5096e0b1436480e901d631fc27181310a4e06842d781d6a0e303bc1da8cc2a0df08dc11585faa0d308f42fd50678e361ba402540ef860a3304834808b1736419c1828cc120d20244598808b1736025c6468025060232f417d8cbf05760c2466482f5145a28bc199834706960bb426a84dd09c6158c63f80ef20f603a40758c6d20d7132408640ef82fa060463684c901de042a834d06b17b60c0465e82fb197e0aec1828cc10612332417a8a2d145e1f1c0a9815902be057463f8c6d193e3234075821b20de0ccc1a6834706962cc40c0907117360bb426e90690ac541c600d8021034e00bc83c8116a0df0aec838506ba0d63312833c30919920c0465e82fb197e0aec17a82e1099231b425b830519820084176906f09aa138c048809718fe2cc464680eb034e419a835c2fb197e0c0465e82f520d63a8283ad063009d41ae17a830519820bec65f8301197a0aec839830919920fd401084d509ba138c63f9075094216e483583870116024404b82e117362cc464684b70992069c63680eb20cf060408c9067020541ae17a8301197a0c146608309199228b451787c7072605640ae8333069a0d1c1a58c6d191a2cc42b180eb030241ac83dc01b0042069c017811920f3013c7a58722a0eb0bec65f82f5060232f415d9073198e11b417d8cbf0612332426e82f5060a33041808cbd09c631fc83a808b012e2e6c0e28c8d20ef069c41250758f8e14441cb507387ca0baa838c2e120df0bb42848392a0db0004026506b973641a601f8068a0cf1b8c38b5065843603ac08d50639e961bca830c1a100cd417e17a82f905fe32fc7e68cbc99970e5c2dc8ccaa0bb006c010818303a9416e24a8cca8e17026c05d80a10dfe1c2a82cc0310096415e05d90558e0e1b92829c035010a01a2828c5f70bd6092a2e9c5d30bb6413e75c904d9caa09a2825c155021941264b888a3050e2402823c03500bd41161d483ec9fcf11447f350438c360fdc22183cca083026c04f503f80ea01cc649503d810201dc5ca503b860a2bc281ccadf14d2135c57e45078db61e742835037992e363423f8d848feb0c2c3fa50358f662012819c18f021540c60da808903d540be33781ff1cc540860ff9020a05b167c347502b8e76083a814c1ff0491409e0a28e409db70a9c0b98edb0bde0a0a812c27d04fe17bc2ab86a2a04707fc152827ca0430a8c80fc17305054076720901c9167266c08088b28f8b0a9c3e2501d8f1a100280dc6090ca51de603e837f0ef2013a111c1f9044540660b6828f04f5405e0ff85faa02b0c7429650138202181c25f501185121f323eac6370b5a1f52807c6090cad40361008130a01701e402948b58ade15d445a50098c56401e2088652a00b14fc21050038c561a92800c03500293ffe31684e89f3715cc7cd48018b4220027fec0811dff3bfc06c4ffb816e108a7fcc5fd1f013fde2b0819a84d707f413547c58b5a05cc3e24ff5804e039a7f9c2d507753fc631a86a89f4f0a3c7d341938326158a7f7c58509a53fb60608f049fd716247f4c2950d093c361d28f0701863c327f3c6170bfa393a7f2c56f0c0619ca7f1c2931ccd3f8601f806c9fbf0ca42144f7b8a163dea7eec6330b521a827edc58b00ba0d52727ce4f084214cc29d86731d6a1a227ecc4eb05c613927ccc3290b060b7c7cc848906a13f5e1fa86429fab0e941dd4fd39d6a19d27e8c0f102113f3e060842e9f9b0aec1754fcb9f323dec7e4c31d082d3d8621c8f8106d63d843fd4fc78cea3c8c1354fc58b5218cc187831d09c93f0e2d4863309d213940a9852c9f8303942524fbf87460eea032c17500ca070a7dec2e107753eee0a9812e9f733b3c2104fb785921d840114fb58efa1f8a265c51b09953ece3ed88029f2716047c94fb1807a019a7d7c6d30fc93eb63048f569f57057c2934fa98bfe13bc3224fa782da0a027d2c15b04b53e8e0e181c502e204ca7d0c17304f53e7e01e806c9ef7160c7bd41d98db61cdc0ec4f9d8e420b227cdcea70cf13e661d282df07753e5e37d86d09f2b184c7344f938c1e39a27c8c2df0746101c30983ba9dd7160c7754f8f807a3c527c6c03d00d13e2e2d68f898c561a827c3c4110cb53e1621983230f913e0e2d68ef29e3f10cc78f46a78b5a1a9a7c0c4391eff15cc3394f7d8b06184c7bdc2df1cd114961b585249ef3160477c4f778bfa3dd62b984371eaa3a9c3394f73811601aa7b8c7750f2d3dbe1ea84169ec31b542404f578b0e))) (q (q (ReplayFast.packedGroup 6 0x45ee20c8460a2f30c3c17551778e22038a8bac337059145ce11882270bf545c60ac8e7aa2d73d2c390916aa2df0e94215516d8632125c20b516b867a0b24002804ca2d303c41025167867a01328b2c319012a0e428b1c31907aa0baa8b0c62f0c5a0bba8afc2b91f6d45760af8528933b256c4c78437133900ee01c803b0ac5456e26482e0a2b306ac03150cd829a43328abc1a700c545560178339009d454e1d183f2a2a30c6424a8398a29f1c2c05d8017229b1c34375804c8ecb1c843b2514b8bfa19d28a4c3c70141451e23d897ea28b131c74f514387b2029a8a0c2fd09ae1b6c394811aa27f02bc1849026a27b02ac04d893f013d0f861f080a69feb3fd420b513b82be055c2665139872e0e442be83569f9b0c2c7e64e6f812e39ba89bc3011c8144d601980628f730f1c50447b1897e1ec43dc5133925613b44964afb807a3b1a49ac55b2265246e57d891b12693d260588f4893cb01cc4f25133833a262c0cd51318b6228d27f4c5890bc63fa2895c4f3126d44a6276896c95af44a456b82ff15e129b68958a6d14b944be1198132a24b0214892512d80f23236018804a931712bc25a904a930712bc258898b191a260a895c145027e290a894c30706062b3a893c07901022712892c03500cd448e3e985b4a1e70c3c8794afb95f62bac23a8aee95f711fc23b8afaa2431f0c3a7826ea23f0094130511d805209824c4caed130f16c453f4981895e12c44c0898909f2261a50fc0a1143e0ff288dc4ed128544660388e40a22f01e4018804b15972b2c06d51158e1e444e37d809ea223057c130510f895e12d48734af7952e190457b510da21a266427c89a0a21b13bc279899aa21739b439c5109897228c2883c0ab01411d763ae8700a20b01fc7575103944e11ec54b51018bd617d425884b305da0fba87fcb1115fe190454e50fd88fa2bc287dc5eb0bee12c425a813302620aa412450f9a1f211fc23e8af6a1f32bb423d8aeaa1ef12bc25a8159021943d60ac8198a1e712c425983d505dd43c67a5804aa1d3079c0af85c09e6f008c3b082d0923712c449685eb0bea0fa448d90e91e6d43b6015815b21d943be74f81bea1db055c0cc50eb81220e42874c45510d1439e0ab810c940f2b8c57d83c7140d43960f085c0806f00dc76350e3863616ec870c097072d183e3078684a1bf02fc00a50dd8b22185c75c46df8dbe0ff286dc5470a9e070a3adc75b0f19436607a8204a1af3a7c86690d58b0a39a2869c3db015143463ae878ca19f054409950699d2a41a405250cd81da0422865c6111ead410e1ce9042a193043474f815909cd05de101817704f53eee2748fbb09c9431e26981591cd143162c5819c897b17fc25e4d1796d2345c0c08d6aa1870ca421650c1854a38f285fc6231d713e6e0ab81108b9318841ce85c89eab3d5421b8f9aa1773f4c3444e4f873a42ea2e4c4351c9d171e2e485470b8d00363b0800ca17b15f41c285be8fbf12a43ef50bb886a42e63398ea71db142de30d843507ee3ebe3398faf0c8542d60fc86290dc1411e0a29046a167117435450b1861a0bc2857c77d0fe142b63fc87c10b6542ae1d483e88e9318843a449778dba25da854c631202d429e1908362a14b13e432150178cde405a851c75110163ae272cc6131cb11cce22b8e9883ab01ec0ea804b1e961cca7dac6431f6a1362850ceb90a7a09a23e9c7b30fa5427e31c84e4a13b07fc13d509b8b4a3bca2eec7c30bb9426622c86a0a12f0c5c170509585ca3b1422a9093900e1dd41b1509182ca09a2847c2df14811fa619187e8a11b03b409744bd89f212f2845c7b10fc9146e28e851b0055422627684bca10f181414486749d833b0434444c185861302842c0c11e0d420e1cb850d05e142060d58116a0ff01cc06c4fff89861b421acc5271ffe14b21a9c3590a9a0d4a83dc20302ee0a0283cc34d0721418610f84d70235130e3719061022d0d2e261834b05c141de26e82eca0eb153c2b08354a0e3008400e801912ff25fc1fe50678622138c176476b8ed61c1282fc2b90591416e2d486a8a08f03ac63f81190dc61c5c36884fb02053ce616487610ddd3a46017907500c5393604b8398999702441cb4007813e001c08b4cc786521e4a65fc5470aaa0d5264fc41b20b13236276898898ff13d42768f38987300a45edc025072d2e6e328852a9663025c1cb8a2f805207ca126c63b0b5604b42734121805604840524245849a17bc12244df82be0c74328852c858f105c306862d0bf5075e1d683b30bf503be0778cc303ae3234163809719820bfc83d42c7a0e232f417b8cbf060633240eb8c8d02ba39ea0ebc1d7197e0bdc16342cf839a205a0ebc1d716620b3c0778cc305ea137c66082ff197a331482f8ea1080e0f5426e84e3198e11bc8298c7f03922e6c0e290768d9b021482344df83ae2cc4167809101de330c17a84df080e332a26fc1d716620b3c0488e7b01de330c17a82f10a26416c20b42cf81de330c17a8cc91d220c1c1818cc1197a02441a68fcd080e0e42162c0f10219075e0eb8c6d01de330c00d802105ea28b451782cf187200c41da83af076e32f4662830305ee0bfc19e8cc9197e330402681590dd200ac392875501160b145cd84d509c6137c63f85fb034e047407882150212393410242cf83ae31b40778cc300360bd41da8cbd198a) (ReplayFast.packedGroup 6 0x21f6144887ca443159c3e144cd8212488426641ef829e07ba942c0f10bf54a0e1008014a4eb0ea42aa9274a50337ac6f886411b4149fe31a85faa4fb15ec356867ca4f71a9493d86a8a467030473392330d321a042f285e701820a042b0842ea16718d4859527b8b4a1b1a93cc7fb1efd3c0e3408f030d09401679e8ecf200942862cf8eb895b718ec56d45d38e9a201485045418a82174a8ecc3891d1121f68ec87cc90df21f4229886ea18b169c8624eef8cd616b477740c381863b1a93bc329075128be0138a2e9d0b19ac2d68e8482f303040bc527588ba3bca939c1e102d23b8a6c1c47d1b053eee9168fba85470a4c1515245a48a0d5a938c5a909c949be3e087a8a4db1604269526b8c6a0fa2934c76f0681176e2a085db04d1499e25c82caa4cb0c1c36e526389d60b0c73452618c5a139292fc725023549762d087c2a4b715840cc5259822e1c9c38052358b1e48d226dc58f09e6186426d5257932e036a92ac03100f22b2a929c4f30c32191284ec2a52139448e25491228d9f1ca43674e9b80263a6a928c5932491493e040918ea49b020489e524b96c20cdc5ae524986da16ca891c6251e791ff62b384f922461ff2923c5a90c66139a922c54d0ac20672921d05b0a4549062d682a91c7948fe08984e6866b0cd42db523d8ad6159c4b44e838afa3a0a91dc63915b548e6047805ea46f056c0f54ef18b263bc291ac4f30b6909fe153817304fd48ce215842d0bf21584140501f854e407a918c6e10f5d48be2a3855506a147368e682809f4318b427342a385463e82916c2e9002948ae04b81f4a45306fc78a81c6a44f02941f95225802201a2266c52b0999488e863852b1cd1488690e8029062e0424266509da13a155c71e521f9d960d5290ec4d3218e04227dcc749073a11447dc8802a43715fc2e2412d825a18ec126824709d60944322521988b63e0a90bc3ab21be10b490ac32f00290eae1d5832d085113061c2805d20ea0d4c26087b687030e1c1c052138ace13e44e887c1097a0cdc2d951218cce4482908c6b30c561a8a790c5ab049a04b42758f20a18b05a42bf8562a09738fc8cc824c8ffb181c27c920c8f63162c862904b0335166e2b384ed0f62166a398c28d02c6073472b81870e621ff2907c65b092e171a7e9cfd31d7125361c5894ca023421c79190108b3713b42cd509183f60a1c848520d84a6187432251f983fe47e263fc4f718fd25d628f8974858f12c416350838912420a868c30121a1451e0599146a2bf0bdc8af5141827e4502851c623214547ae18491eaa35b026c8d6518f8136463a08ec13f0239472e30b91caa2d701e48b551578066455a905c0ab01b541fe058907ea0c304fc83050958b3a42522e9c5370ba53f2e3098fca8fc315243f050bf8b2242fa900c6352401479618491e4a29302bc8a4515580ee455288bc0ab222d43a62bf90e89737057c5cd4fa98c323ea2804c6b3201147fe04791fea0d70564835434b86360d2a8e4c32b239146860af91a0a2b70c5c8ad519f82a6467a8b2c49722c912f62b384bc926b152449a5077862241da3efc5990fbd41ce1869072a0670554819503f80ee40fa81ec08320793dee3058f7a916b15a445a45978c3e165a574c14f15d13eb635c8faca4131aec8e7508d829a423282dc63320b5481e2c38e44a40b0c347af41e98a9607a2750c30b1d41428e14e90a30d1547663a887fd0ced14d631591d88a5f14bc29a904ea40718ec27452018b52416c1f284e8a3ff05540c781f4a3fb055408451db82ba14b21ffc47923b50fee1fd801f07fd47ee30984d0a3f30a8c7d381eaa3ef161c34251f587620ee42fd475b8eb60ff28f9c0af0db947c609f84b901d6040a8f7c015025602928f6c08b1f1947ae0a591e9816a1b728f3c57f0b85479605a86410809420e1ea9083082d478e7e18522a37b151c2ab81969cdf02448de404582ba39ba021c0450086158a8f0c08b0721477e2be8562a3bb15cc19184370681476e17f833721a3434416451d98d623bd205ec0bd1d8d475e1908340a3ab12cc25885f50bd60fa48e9c30d05d921b6436844f10ed474633585ad0d4217ac2b151cf8af63be20e2c027082d06f60e285570379183e2c0860ea39b153c342480b90161a32135c8030e9609aa789cec70c1a0aec78985fa9f4307fc7d050898ace4222243cef71cb6121a1d4c3a908ba10a28e5c5fd2175472602c816f008d471e2a386a8a38b0f9405351c3845e0292201ce410f1a100a8e0cf4b232146fe2bc84cca37b0d3402f51bb867646d601791b4a373148c72cc5831cb104760d5811ca36f009407351b580e201328d9c0eb022d46c617f8e40a35f0ae417b82c8a35b00cc03980ab0e1611148c74acb959601328d5c30f005546a60558efea34f1c5406d51a58d32119208ec4d702393ce619c8f39232d468e1c482e0833f022c0344195832a153c0cf50d1a1a20ff28d0c65104bd1d9617387650599467e2718132a33b0c34175519b82124354086519986220baa88ad11501b1465e03e83390099465603e833b0099464e19d9191806201328c7c0ab127e02828c6c15f0055462e1d2842e8e8f021c0734703815a052c04f82570e8e1c0a8c4c08d01cd461e119918582a2096a8c1c5150af217028c0c2ff22ff45ac8bb517d8e220362120c23b048217ea7a8c6b11ea1)) (q (ReplayFast.packedGroup 6 0x388a99dc40b0ca5398e9418e62a67314943dd87de9fcf0e747f352c38ae617f427990ad1efd42be5e583611c213c7e2fe90ae9c3338b470c835d179d3b3e222836b086a4b0c2e7cecf0da63c7c2e79320a66f0914102533586424252971c59d25c549862869260a44f17bc91353338c7a08042fd53318c1a40ba997c6310fad4cb6057870aa657086c08d53298b121a12993c36b087238a2992c8050e7607ec14386070202084a991c0b112ed17462cf85d0a64310dc7bf4f758c0a3dd298fc30d05dd2c3e788866d085610bc196832f08ce4a0c31b85fa825704ac90146278c4e2c3a910c1cd0fb9413625392209d73015c1ab46d78dae09ba2ebc4b1095e14a22e8c5d71d7217448264eb99d72172c2eb50bf853a42fa98ec5690ce90af627484e7057a466298dc5810d8d4c6696886c685b3184c25786370cd6153c0b4817503e217ec90e82d925054c5e0af825ea62b0564085531382a60912494c39512513bd635a8ef4a0870b8c821531181820aaa4a0c4f909de2502987c5af0d8d49162c59244a527129c94987cf24913ed630d82e50b323ed2756c61b1d5949262c992489003129c40052938cce4a4a986c56106a1234627582e324e10a8614f82a111a13ed62778fb4a49313e4924530ba616125424b8cf2a61738b424c8cde927f02ac49f80a2a427484c7dc48018ae2200281ac617253640d4852468d853e1a3292ec16724b94c261c284a49dbf114c76f5307812e0e4a741c5a71d0542be30c856909e63eba26dc56909b642bc339530586324382981c59d08a61a22977c32525dd3a9e7538424a603183432b44cb8c16169431584caa5ff0c3c1775183819a183a755d16f0f2603342e945158b0e481c0698356899715e428a918309963aaa97ec40b08c14bee02180c4a5f300f406252f7829625da97ac61305be0d4c8638380a5e70e141a952f186364632977c59d1f714bb62bd86b725b54bae22586211ded1fce1b8856909021fcc33952e9889e3dd2973c41109494b962288f749cbb1af472e52e38c2e1a227f2c4351fc94b8607b8204a5bf0e8c20583ec8dff18ac35440078dfe1c9400352dd805e018a96dc6090cf94b660759140a5af18c412d499780e6482c4cb9134a5ab0a4496747d9811e07d20bcc1790fb14b4e2328e38a033162c0b6828f0f6e017416f81051d960d5a159c2b3203149e63cc9278a5970e742278ed8a3bb0c0418291dc9eab113c7aa52c58afa4b2a943ceb7219a139a874c1e721d1499e2b89286a21712bc88551578606499a741c66d1d053f2e03a91568b93111c2e44f999f96184c7cc523d8ad248f2809c57120252e6e18e8b9aa013183480452a38d5e4a8a873c0f121cd1f6614980c10502179c96287d8a5a30a54967c5891c89422e2848f7c8a5f14bc42b4fd98ae213bc809908b1f512c3e0fe8fd9161d4a8e22c92cf0cfa4a8c2ef855521314b3e22c85470a9a42642f684289de7151c77952cd85362072938c63324e14b2e1c285c49fbf11647ef52c98d5e3de23e4cecf0f914b1e14d8828a3af0dac8eb52c58a9a1a123e9c4f9214a1f4c96052c38f4e1202960c59306e216ca95fc0330e15426e16184eb1f253bc635a8ef0961f07f45874ef188b6426a134c16704d11f762b58ef08ba71534722452f853a1874297859d1d7114be95f852f10061d2c40389d1100a174c14e861d03fa18443338e450b0215ec96087dd2122227a960d09111394afe29785890ba63912297c855051214ba95ec2bb05c1435630990d4a1cb15fc2d390e4a5770dc42db52b98b2216ca95ac56b1159429e1b590a6914f10d421c88a69faf184c7be82df09d63f5c1dd4a1f815e287a931c5b324c60d0a835c0ed20d53e667cc8cc68fbb1ecc3ee52958aaa0d5a3a6c5ff03fa094c0809091050e4a543a647dd894e17fc3ee92b4a41b180490652b78cce05942b687c2a56b12f485282c307ea0eea852c5ff21494ace1fb8480a56305a42d381e1037d4abe1f686391d414ab620384a08a5f18742fe852ea1470ef438545d38c020a1414e81fd0c3a174c39d8253041d39467bc867d0af624e248cc44d1ca11a2e22a89188a7b0594851452f83fa0a7429786750a7a1a2a851c59121454aae2a685550b814aa631c85ab09cd4a9e1c284a29fa7015c195835485af160c765801505ae0d42111c25304451a2e2978fd28a7b1fc429e8e6d0d154a960b38678a13f16ac84f52a3a54619f206ec70f01b919e61348f230cf146f60ab91bca47f16a4319923ea52b1cec10643358ad219ca0c4c56b039a0cd40c4502ba0561fda86ed29521b94a8e2f28428a54313bc2b887b4a1d3055c8de90e89fb304543a6873f0441037e19085b31fb20d8a06ec0dd002e037a7d1c1bd02a63e8a94fc31b07214a4e0b39292a4670a4c919529d89e6136294dc6171ded3b267648748a53316443a450058cca1a2440290051005442e25885231621413e2b381cd20261cb639681868f6b040480987b504253cf60fd8165020209bc88582128c8b0a7c2cf8167209d12fe25f82070c891e5679e879508414a5e73687aea52b200c3a59090a52716841908ed2a4bb0c9492e529188c21a922f0c5e10145390e7218804a51f155c0cd528d8af239a2945c57f03314a2616b82c0a42b0eac90a8428886302fc1978430824f049c914528789de404a4ccc4f91331) (ReplayFast.packedGroup 6 0x114c4334ad5a6ee1cf61da873c95a7154425785490962148c9cb85c48e7b1cf43a389ec8e7b1564257854909661cf44d3c2e1019e0d5239ec9ed01ca414c034802d0a92154418b85bf1eba0bd401480e526ce11ac25784b1096a034405e8935021a44740fa90ff0ef24edc4b889a6823b206c39e811c95a32bc41ae8ae4959f1134437473d80c24dba08ec4b11d4228cc1ae8a35095e12cc18982e106660d344d891b50dd229341a689b100e20c4c25784b5076a28dc17d811d13e20f1c8f980af026e1004086863f1442175c0a28a3c823b1c944d8807100c212bc25a935d126a0294087811d042a288451e8a2d0e7a28945118141034e46ca566c5590a920d5237cc7290df129de20d83cb0e1528b625784b1145928c617d91e8945b16ec7874a138466433a08ec2fd0e4a47ac513910f144205148f989f1014a470c10a8233145a04745114a078bd617d434c846508d2122c1f749ff89623a824fecb1126b62bca1a6c4af09660c4c1a645e9889a17a24f0ca0713c20f0c1e289fe93c32b7c1e58a029383192c291490ba0c6012a40dd361103627f49b0881b1382242c4f08ad506be2b3a485c81b26c2242c56a89fd89162b62485ca77159e27f4040890a93fb2b344fe8ad115f6284c40d846b231e242e4858a30959b29dc567936122862b541ad8acd154b0c3c9b84a77a6c2206c4e0c49515b1037637d80dc92172b4c40d85590bea152406780c7085e0d5c50989c1272a2b642498ad50836242a4e0d3c910374d848be8ad30a92178c9af84091d8e3ae440d8a31019e03449b789c1126a2a9434291e114ee4e54457c8ad114e22a240dcec7005a45f445783d913fa4d7c56983bd0156206c509809b0e16028437e8f4b2776270403c804d0866463a9ddd17d115e3b1c75c840921e62b3401a89e106ba43ac567481b95a615242f180cd01962a9434289c1126a29dc40d8815086a205a9a7c727126145f69af8461115d44367a5917c94a316f4726498f8632105a393c4af0962443208bc0ad0436045c12b87270e8922be56a8ad3269e284c20d85590bea10a42578549096a178c4c78fe90d0a043c0688a51146211c4457498f8ab215249e9835713822b54569934f1426106c2fa8429095e12d49dd810f14a222bc2388a3101a22a940c288a7116122be4c78101115d4eee2fa8ad3269e284c9e9855915aa106c214893501a24eea9e9cad515a64d3c509841b0ab217d421480cf277728c42388920a69f2bec4f093bb15a9482e238920aa63f12c4259931e94ef06140c18a51269e29da9e8c14f03663b5a9e7c181279b00c403d804aa7971f9432153c989362b629e3c1a11f3d4f160af865126814f0e24d80e6a3a712c425991d295a30ef425884b3078a0f2c56892ff15994f060da8e04a77f04fc36c53bd85ea4e5c56b53bb896212cc1af8acf06c2474c5664117827a086c08b53b99246040444c5365953629741048ab68e7b15442ad93af0e7a4d92550c07300fe276a527ca4f1542082454753898ab615249c453b7895e2c449da893aa69317ac2f193490ca94ed627784ed128d07560c081d4a767087c4fb534b8bd612bc25885e3269619529d8c4b1096a053c099467982ca19e29d7c4b1096a054c09953ad80c61bc438780d893eb27d450484d713fd1de655b8ab3149629d44de8aab067606042d88778a7534ea456e53a7a74e28ca81dd03b06120c1c575503ba0762bf29d5c2fd05f62bf29d4caf109ae299a9d3ca2309ae28f2537ca6f1621433e25884b5219d4e9656684b914a529be53784d715cd4e8e0ad922aa743193c12e539f96222b6425c8a5ea73b442451e539b838e07b205ec55b0bee02f2472c9030536239294bd013252e42429ccc31d272f05742eb534f895e12d49a7539593820cec5675393944a05fc515538f895e12c40af938ea72326f4552833915554e3e18b8528a22f2734504911714354e364d88a25030228829c5c15302614d662ad854926b14e2602a819ca70f0c742eb5385829e3b5a9c1c1c105614e0601380250bad4dfe5258a75030226f29beca7f14b206044e4537b94e2291c0c089b8a6f3050c0a38a44a6ef125c7935375828e01fc0ed537394c2135c548434d869a0b82085c4af096a055479d810a83cb07940155371896212cc1ed82ee94cb290c25c8a6496130a3458451a3895e12cc18991a304b102f605e8280a0a317ac2fb84b1096a09245749050a2134424510536f819e031c7b3536d8ab615240cc81e105614dae52e818113994da60a189769d7315642a48eb886b305648b8831d06b14d7e25a84b326bd4d9e2a485e30cf9100e0598402930f261c5824a8594be2a140c089cea6cb054c76b5363895e12c401380250a4d4d862fa85e307754d7e86f8f10a6bb03340698f66a6b716c4542535981a606629abc08903e64d562f585f7036a06cc12353538bd617d4249849907d14d4625784b5031a4d3e0aa810a931326245825131947a44c4512473d847e070a0c3c1fb0c0e059408081870e7a08329a6ca5909722b4a9a5c657063a3c3a9a4c5eb095e12c42f1852302a64d1e32b9345863a149a9a1c319072d413e0b1904ea6830c6c2eb4f2d8a9e155c2e046a588b61a9271cc3191e59230646081cd113133c66788e2908ee38e271accf11c6a11fc714533187464cc299fc3a30c2240ba99ec47d08f6)))) (q (q (ReplayFast.packedGroup 6 0x1cf412588570d664472125c24b0962213a125c05101ae127c22081d510361e3439e8f1710061b4c3f0824b223a206c39e805101ae12bc35e88b505b62bec36680d5050a181433a424b80a207543c687e10ab215244c18979103625b40ea873d00a227fc3c6898121f2035c2ad85f70d9a447457d80d50d7a0a5c14191c3049613b44a447e192f6206c4ff896d10ce40ec02890f91d8e00d43f093d114da4ea481c808101663cfa4c1c81b12da26144c0c6b904c125ee0ea881b0e7a18fc88e4979a0a60d523c6d0f901ae15442a484a51eba24c42df87271621075640d896d10ce014487c80d70bd6178c32c878d03aa129487f893092db00a439e4867895e12d4086478d80a20ad44a2903b21f21e344f592f713b91e3602882b5128a40ec87c886712da25e450b8a1b029639043c691e492f340ec0288945056a43e4433896d019a4bdc9b2496d95262a5c54d8a0d148e051406586d913723d2c8dd4945816602c454a48e9828a25da433c0510ef2036c0d087151c821ee609b8ed714d91de692b9134856b02044f2424b94362bc450487b9249d075657d881b0e7a00a44ff935f00a217ac2fb84b1096a12cc00a81d5049604c409981bb0491092e01a84b5005212bc08690f9056a092c88b936b1501092e2a885490b8617ac2fb824b0bea0fbc2f18659095e1de44a28983130213bc47447798bd6178c32c85f507de219c4f08a0712d90ad62f585f70496035c01490f90ef227843dc894512da40c40da86991f4e0ad23dccafd0f722b924b6c5eb0bc619644bc825312d925e653093b3151d25b62588943207227d41e38219158125162f585f70496178c32c88e115b225143208a91078e27da4a2caeb249a280a3bcc5eb0bee092c2fa83ef0bc6196481d8a370ef2127c46a886711c71ad423448679306260412993728ef312bc258893112f213bc4bd41d595f6014425984b51036005401a802d0e7a00a4257810d05b6009c4ff8779014a029c10a83bd11c61a6411f81d520624d5c8fc936c83ab0ef42f585e30cb243e42a885490b8601ac0d0886703aa02044a288ad0676270c4e389b9136626d405a92d8915b12bc45648e3842a12d4257810d0bd6178c32c903b00a243e42a885f70a9212c412393d10262170c0d0886703aa251447188ad915a4ed442e49458bd6178c32c8af7130e251a0eac9c514f629540a481d491c7020419d89c7137202d445bc14b0c823a8a456c4af096225ac4b684f912c5219e57e8a81139a297483881d48ef317ac2fa83e9014d1cf6257854909660b847e98ec680a3206c258873d00a222dc51187791d42238a3bcc087134e03440678935221e22b44338779005207d413086bd1d7d22b604393c28ef302f425a84b32076005401688ad12e22acc5578aab08f21de2456c5510a92170c2f18685115a26144a28948915b15242ac83550bc61a145828ab715e22a044e6833b030622b24a2c4b109da25124c2c4af1279238e04388e32786219a471c8e3096a269c06880cf126a12bc08785eb0bc6196405e85490d0a154425982f50626170c363936508d6124c9a98015014e00b44f08779130626044b884ef1309238e25a8087134e03440678935095e043c2f585e30cb202f42a4868515f6400481d8867005207ac81881f5149e4d5407380a508d6124c35a89e110ae238c4b88aaf13f6282c5085001893616f436349a7810e269a56cca17143619045064a3795fa286c5058a0894474dbc02848b780a222dc9b74a0b8136287a4d3c49901cd22de40d8051134e0144043873d10360c5c24d811d8b720e5a028c73d023a206c4ea84af0966014418b82e10ab2152425a88b720020d5245bc4b3095e01441da8a37062e0b8419984b1069a16e47508e75145a26c42938a33144e289456c813705f602d48ea4051916e0c4c0458a0b1e8e0ed451b84b11d42282c9e893a723d2288451e85eb095e178c51386590c82014408089a494170d344d88a2500f647a49c68a3d09623a8425784b306260b84199808b144205141da8afb00a2282c5138031009a3a243748a23274e1c94075811903423dca45bca3d23d228840a285510ab6152425884b5146a0c1c1da8a3726b6289489885c3262a020c9b391f313e23b1c01a938d033222dc9b88151225d4dc6257854909664e9c1858fd305c14d9e04183b5146e1dec51c847906fe3b1c19d803513614d6e51a84b509664d6c03e9366a6b747a49e88089096a12cc9ad9367a00226c29adc3b5146e28f451a8307144205149ad8e410f1a4d9c51391e508f228e29b3ca3d1442288c9ad80eb02b600ac1858a332282085412d535b876a28dc05a8a2702b600ac18593a705b612c451c833b12214c565138a3d0bd6178c1fa86410cb24c528f4d10f144e28f48f485eb095e12d42f183b515f628dc32c8641262a40cc9a880d4a62b15442a491310b86251a8f4d10f095e12d48f491eb82fa043a8f4ca27076a01428eac07b1601014625784b306260b84199834d136228e451b8309016a190457d8a0b1e0e00c402886e9149a4794200846b08da0ef42308a3a8e7b047439e8a3ea2fb1bac3c64ad9895e12d40be931527192b5675083f2934f0c5c433c559095e152425989a68e7b206c25784b109663a8439e8313012a0b8456a89ed15f63c1c07385eb0aa212448ea86a110ae2b9c57f8b0d0786) (q (ReplayFast.packedGroup 6 0x26ac57d801900f2100c03989ab27a226d48938527139a474c4e184d70ab617dc25889af0cea26f414088fb04ca0ad44df4675803201e4201807313564f444da91270a4e27348e989c309ae014425784b126a226cc25c8936856b06d47b9401980320ad432cc0351d8d006625a8403095e40cc03980510bd6178c293867513d6275c25c91d30e6e279c00c873d142619644ee864110fd1cf64f389e30bd617d425789d307de0f1c435401980e619d439b91d313c60144201852713d612d4257903313ae12e400d801900de17ac25885e313b2135c39e878d134a141432987bf0b7a1c649d1817d23e11e360ad85510ab618fc4f685bd274607cc12e8fe9038e0aa435f473d93ce27ac2f584af0962178c32c89dd0c82269239bc31900a201cc33a91d313c60ae4201852713d612d4257903313ae12e400d806f1e8e00ac4ee814f13b2135c393875f05991c9e075801b00321ca43ce811b04a61412376c05105864e9426b8a648ceb00d478a84028a4f0c6c51644f1a4b2027a201c72720a62a820eac149029605140ea8a7087d312bc25885b913810d3603f80e280a3206c1da805084970be472041db85fa39020ead10f148906be8e086d8824305240a0814714ba443c54d40d782960514549910f14a9018630387b480a3206c030831700a20d3439e405180c212cc40d84af062e0b8402885590a920d54516812101ae29f453f80b308f6206c18b8549095e12cc170855906aa28b40288727066612d400a802d1595035e090805100c2206c18b8549095e12cc170855906aa28b439390f7066612d40ea81af014a0054016804d0dd21bb47a587430e6e1c441f48945042a43dc12580d703b616e40c08a5e87d30c5c25784b11f56468c9c741db81ae16bc0ed40d7842a12bc25885230c7e035c07182572205092e25784b114ae06041258a9526ea095c2d7863f0a4506be40d8061062e12bc25982e121ee15242ac835503aa04840288a2d0e4e0ccc258910108061fd40d78a570302014c7a587111d2d092e2588e7515fd075651684af096204dc9bc81410276149c52391d9148506be0ea818114b227cc529847b035d0756580805305f63d2c570871108f6038a090c05100c2206c18b8549095e12cc170855906aa271c4e4847b024106be17d81d48243206c18b8a2d136e43dc4d9814100a202cc40d8317145a1c9c2588ea113860bec4bb406180a2206c0d78313069a092c03080a5024201bc03f8079005626ac4db815b26aa3dca090c81b035e0d34189824b014a085425984b5002a00b425782e1066601442588121003a02cc4a289c7221e08cc750804d14ae29a481c86e901d6497a090c81b035e0d34189824b014a018425984b5002a00b49af84af05c20ccc02883e902422bec4f589e713d226ac053830908f601341de917d07f9048640d8313069a17ac2a8855b0bee3d9c045802b1ee60484123815b037d0fa6052881b06260d3402885eb0bea12c410a822f0cea3d9c0458ea1014e00ac27883e9026e3dcc154846508d625da33acafb13d6279c4ee8309116d018640d81af062612cc25a824b002a00b425782e106660d3402884b100c24d7449a80a5021e029c1de878d0cea3a84278467580e619d48da86e90dca1b7437880b3128a470c1198ac522b229a23c6c551026e29b43dc802b047e025c0324675939a271c4e489b3016611ec3c6424b903606bc18984af09660b841a6855b096a092c0308675021e4d743d8467580a201cc258881b062644043fa84f108060d3433a89cd138e27244d689c3136611ec1e3878d828a1b7a33ac81b00a201cc25784b306260b84199802f236a1ba437286dd0de21ee40d08062849712c440d81af062644043fa834d00a212bc25a867515f603341258935021d19d6028881b069a0c4c25891010fea13c43c68f6700a201e440d8313095e12cc1708333069a12d40458015005600b409b86748f1b26ac4e389c9135a270c57d847b078e282c4d7472780fe01e44db4675880625dc36c8f4b009a271c23d89c889e34eac56f830915c9100e05980ab1405092e4f589e713d2275c4d589d313c60c24059847b028a01e40eac3c70dbd06be028881b21f240ec4b68867035e0ad427881d513ce1f844eb41d580a2206c0ea80b315d61cf4185835d15bd0756278805101ae100c252849f103625b443381af04960ad40ea903b0bd617d433a8a6d028a05248678a4526be1cf41198027061607d41f788e28ceb014487c897689e306bc40d89eb0e7a0c2c568440380a206bc15a881b12da219c81d90f90cea100c57e8a5d150202cc0a08976880715442a486750b86206c4b68867035e092c02882b5207643e425784b10e4e1cf4185878d1342266c27888e9080622cc529440386ba0b9420189e691d32b7457582e508051e3615a878d15d629543f0c0b311d11e362d889db06ba29e233ac549103625b443381af049607542a8873d004e07d42df881b0e7a0c2c9af911d0d620144232891a84974d749c48ec6835f075440d896d10ce014487c80d70bee1524258873d004e1e344bd824b12623b1c01a803d1fa6035433a81af0fc224b20d7c1f5246e1adc0d782968ceb15442ad84af0a9212c42e181990cea24344a4892d125e13b4495494995e20cec4e648b592e224ca33ac4af15da29644c388b2849701440ea881b0f1a) (ReplayFast.packedGroup 6 0x359c1ae8bac94872db40c08d18946f19ac93f4a2d815a027a511c4431c9d135e04d84d6930f07ec4c34a1b80f2482a08bc13d022d285e2fc9226925311ac4944a138bfe3ed2508c66524b901862b88060938f0db44e347a588661e92381c1650e05061e1438186857b155415e4a0d896a4cca26dc5fd09b5189e14d862693ff0a1c4ff41ef836607ba503c13923651ed622e87b48d4b18d4352454380e24b720c4c5430311280e30092a093ff181c79e487d8c0a21f24fdc6bd241d27d618d908293e70aec8ce49ab86721b74374804d000a26aa125c081049527be226885693db396407d82128187030c78849eb8c121a1225ed29b1e3612f24f3c2930c1d279605980b10c8d278e7bc864b1f25278623c8cde8a530c5c16f852893bb2064172881293b73e147b8852493b314bc42949d7847617ea4ead11f01cd0f861f0906f0149274e04583968723144474e406b83064f3201fcf6300d601a41cb8391007e169c8ef4877959e21bc222887683e707cc0fa81a102fa3a42485c3cb231d23460c0880e8ef301cc3bc47d385720bdc16647bb85fe020405886d88e9f0ae48ba45cd874618bc4f745b5804e009429544d98c36164c17284f309b21eec1b14249848a403412444c9a0ea32fc1a981990992479a267c31914a10ac603c919085230bfc1838dfe8347159c30d83f70fa504a642388510b262114190836d0ad604a442b866308aa4254762884f100e1dd43e084cf0c5a037c2d5881d0562068c82682911099133e42888450ad6215c76288070f82214c35f9249109a183c1498851108a15ac1b6859310ae3b1440387c10b6613ac1909095109e20ec158852f049a20b2094c8510ad60db442385930b9a1f042da85b3109613ac35786b310aa214c2fe924909e64ba4426884f1092133c92384590252485a2e6c8510ad61fe42e686af0d66215442985fd2642392442482851fda421c41d45cd8ff21fac423885110961734426890b10aa1aac429861b07ee42922e6c8470f2e212c7c2884910a2173441d88d124661b1a2e6c8471096184c3cb8f8510920e943f5874f10a2173442986c70c360fdc2c08e45050a3fac40781650c0207ec323826f04a602dc587882c8b9b15ac35986ab109621542da87f9210d16d6224856b0b690ac640e883b02ce199c42888450ad60db4190859310ae0ac422a8ec5053e201c3e18ac3158e123c1c742918ad60db4190860b0b26234442b866308aa4254762884f100e200c31680df0ede1dd43e086d30a8e155c3ee81a324c607240e687c30092203c2e6819b05220a1498e885491a315ac35986ab1096215422486051f021fe42dac77511a2149442744cf903a211c42885690ce2164c31f85fd0d7e1b1c2da884908b2274c422836d0fba16cc0e684eb09e6203c427858520b6491c93882991f9a4044267883b054a42324e9c63f1f3116d62b4859325d221147be82df09d616cc2da8369039a0d4c02e880e81bf164c3e0877506da037a110c7b30e7e1874129920d044213ac91f48d186ee1dd43e092c111a2271e190859306c5270e06384a0938318bc306933a8f4b0ddc7c284430f221e9495949bf850e07ec08086070fee1cec10949b9815602c45c749b586020b2202cc58b02de01640cc49b3815e02824d7c0cb019e30da4d6c02b1e8e057432a450f8a1e16fa4d5c33905fe3eda4d3c5470aae06724d0cf231c91261e302828925492616302833493070a6c80847efa122040473687ee93033cbc28686310d623d44116865492f735bc5ac81851a0925e62b3929292db1a8c2a3867c92a3182435c868092930cec6ba45d1853e17424a2c43906ee38a2225c621089642ea496c5a324c117460b385d0923707e43fa491989120d4a485c6031f0123a630684110d7a194a471ce0b17160cf471d420d84a607e410648b790363ad47fc48b39232396c971486b8baa3bda40dc44d25c51fd62538f4c8fc3060c68047bf867246d23dccc7319c212e466747b58c6a4112396c5fd216d19e62ba86788e3f00bc038890b25b91c0e80982870e59013e03d818123e21c7c38d87610dd2455c002804e83df02240f7430b86164af2293c0772361135e055911488070ebc1db85fa87e7086c38142b5856a00640678403146a01dc1f9440380320ad406784b5095e100c81980cb0bee156c0698281145615242f1868500a20b0c2588527273a474c4c28a3f09ae4e9c14488fa89af16f425a84b32762005482880552745100e15a8019019e289403a83f38cb2275215ac051058617d42f183bb056a100c03e8019146a0fcc26b42b587e601bc02882c30ab20ad21f9c40300f601c403e801900a20b0c2ac854909621cf41f987b5092e4c7c24489f113aa28945198a391476149c9e883cb067a4e9c1ab89508f6b01f400c87b487e71ed42f585f50912474c1f947b5946a1264579478d8ab215241ab47878f0e0ff239ec05105864d8239bc3c5141519d618782ec8807100c4e189ad003226c400b8051058617d425884b30bc6031c4e489af077643cc1878ec713960bbc016841b2145100e4d680191362100c1e583c71396271c24680191362135e03780e68807014415c8403138a135c1ad89ca89af00644d8801700de01444e483ff1e82271a201c0191362014416185590bea15242f1835722ca0eea15ac3192271006603c801900e6))) (q (q (ReplayFast.packedGroup 6 0x1f41be837916762ccc25c895a801702241b48e8d23f6034c0058ca5195231ac63d8ca1193a12e419b82d10ebe1c748f884c3851a24f2005cbd7015a00d41b48e8d23f62f5c2618c7518f231bc6338337043644cc1be8fff00163eda261c03506d23a341048cb918fa32d4657821b01d612e419b84c30eae0b425c9c66b18da2e4c5f18b99209b050c0a58c7898db262c0aa928523352e668fd8be317b22e625f1c3691d1a32945978ca9213631ac650833b0dd212e48264bd986d20d4c0568be316362f9c5e98bdd067612e44874b9986d22c4c74680230dba1d843748bd919a231b45cc89ab1651334659c89ab19a12e665cc8c6d966646ec5ce4993932631b25c9c5af011e47fc0c8909723f642dc9238bd7172632a46358ca118e312e44264b9386d23a340568b9300ee31c41048023197232d46578761173312e419b82d097272e4c1048b98a16f053c0154c7197260d741788c70a14b1c54851c47d01b5426e6528b2f23762e5a5ecccef174246ec59d4bd797a62f5c1048bd8a12f04dc0154191832207b43ec82970b5a053c0b982a7038d420e82686e8a0f30dc442550718672465c4d586e909fa41363aa82d0a09713f4168504586e226664cc8930a0670204819503f85fe3ce281dc0ad135513de28184fd09ee269281ccd89060635d2708c14b0f7535f603e8c490062005c03e8d8517f635f453b8d86975f2ebc71782fd1c212ebe18382f91c352e56038807d175d2c5e58b807901022d4258bcb2d00fa324a58acb15172a01c45964b13962e40e403e8077162540e659b8071173d2c5e03c808100e62c5a557c0ab155d364e81c8d9308ee361281cc47d08e2361a042c085005540ce0398bca9b1b40fc81e8bae933313cc4cc4d83a066360c6c6503388fe11ec6c24b1580f201cc58a503190a613e4426502d9f9a3602806c6031ea94006072802a9fd311f46c54921921a10dc4904fc1862e0aec185850b05d93ed62a5855d06a93dae79286a30a46151c91148bb839a3dac45d81fd117926867b58891112a222c450816713413dae2d781cd09e222f446381651341233e0ba8f6b038123362d78371119e23327d5c075173d38ce719836d112938ce2d7836d09e1380e32586c68a231634288437b9c06226a1bac37506f62432710ce2108fa11fc7194e219c4e11ec7104fa780fe020c6704f738302014a7b8c07500f62c4a0d4c1a90e3d231644e81cd11893d7632786c69e9b02549a148c3913607344614f4180de0e5a79fc1a103762e8403a91349e7b0c64797c09107313c8e36386c5238e391264fc09b193d3c6e20d884891970a84465460b8b0a182c7344d39861e0f6c20b4d338062157e17f82b91e71154e052823f04763a540678ebf01ce031c0438f67080619bc2a9855f0cd64e0a697cd331a5e052409d8d389a5f34cc697813f1abd34ce09e814b028e34ca69dcd3b0276358276bc563084e4bea769c0b126d13ace0a592649723034c5c84e9d86e2251a748ce3f20963f34009921c8007069c00149d787a6275a704c851109620741b88b549c070ddc44a4b87a3164bf25bece031c122e1c19b8b7c9ceb1aac30480d10d01382619c833b1c11380e7018b81067a38a25e3cbb106ba36025a2ce1906be0d6c5e34a4385fe26aa4bdc97b168a290a692cd251b6a08246f2477186e2164c192843506c61dc419a47f38bfa1fca28dc5ef0bce146c32a4bb780e62eda4d0c9a104dd39762b587c10ede0d0484d85b289971ac42654e5b89421274727c09525e139260b484af0b0a158a6ffc43323691e6e21d879f0f361d5438382c9000a02ea6b3c305141517e62f385f90775345e599818118dd3416048831320f1047618d811c9a0302cc4bf4cbda12a16c45284987894e07ec33386252462261a61bc00f040904ce07a8132971f0afc49482ee96ab2e7c64181a719252d06754854d23152bfe161909700a23a6a57ec4ed12b92bde0a9802a949f03c408747ef83f60a1c3f745e9949e17a23f0cd170fc205fc0c28b548fc31f845a048cf86da233a57ac18509722272575c62f25bd24161b6837112092b7e6268c630b6231922f4cd1503022d9a1cac3950bd1264e66484b9197924a600982048bd317a449489928a0f12e4181850695b703ac08b4ad981ee158a136c167053e09b2135c26b217d2b461c791ed1e0d261e27690128c8f094c30e86468d1f18ac57a8f25268e19522cbc29b130d0876347821d0b2d2b3e0fd87f4959701e426b4ac782b6055c0ca4ac58af6169435685be916711344594ac38b263b4a3cac3230b221d2490988068a6f14ec29b879485430a8445d829d11792b0604d80ba89e3244c0e688be80c71ae47bc4007895e182c2fd40038276001c37a80630002000c2784aaf80e2495c2a14aa1853e40b254ac445109e11047ee8a9510961abc42a4a958882416c14c8fdd0b524304920883b1096207435a88510ad24042288c03b00bd0496092851115b52a3e18d83988d9f1b3c50344e189c239ca53ec48124de16ca53cc21b09ad29a6317840d1cb9299602d802a94c3183420886b30c56195a52bc0910725294e1c68fc094a31f7c7598ec48ee70a24478464d8b0219f43268f928b3318941728599089e0c941ce877306c5252652889491b0a0ce46bb4949867a2522528cb5316a20cdc5a64a4f830605fc59f4a479ad2) (ReplayFast.packedGroup 6 0x183431f82b50bf603c48cd814d167e293c02e8f2f17f631242888d30967f3df43058f2f0d9a363259ec0511aea2cae2fd8f2f1efa01745274b29826e435c6974b2385fe0c1c6bc485d8b5e149c1f9885d1a0628b61048d6c90bb21746658cfe90bb149c058885d145a2b6c1998f2f041235a2516c06f04120e5c6b4485d84123592293c1430296340a1f9c08101620fcc6ca8a2d1af112de17f897687e7020418382d086fb21741bb887885a302c477f41078cd616bc7498107022e328c6448ca91942289c64e80910bf60e647be805d149e31ac25c817382fe2272083c5af020e05cc66582d085df293c76385fa85a319ac8988be119c232c461e85fb01360b44078919b029a0fcc64142d1841231ca0b9c369010616c47468cb917ce30fc0568ea30dba085410d821904121bd46428cc918f23cfc84641078cd616bc5ea8a25192e322c05685fb020e324c73883991efa01745278172820f32646478303066e041c011915f1f6e2b6c3b08c91056e31a416882ef01e212dc2d490c8820f322c64c903d06fa02140b9814d248e44cc7be81070d9905ce1048c68822f32242d88ca88017192432784130822192c30685af0016149c0b9811716460ed459490e10fa3301c6cf8db31b4e34345b08daf0156061418181450fa12ca606690e1164f301c6d98da71a1a2d846d78c5101560c0c0a28079067a06ba591c60d0c96104c32481730c9e10441da91fb164636cc6d38c711a1905ce33583b5075e31b208bc52700161aac324864f0826102c208864b0c1a16bc1d783b5022e43840b947ed986e03120b9d1fb016205cc68f8b3f1a36348c03c8303029645ac36c417386a619ac2d78173029e42dc87d85fb164e053c07a80cd0fda0a3c0ef8205026208e4587846120b51fb60f682970b1a3bb43f6846082e705cc593cb2b0e2f050c05882091bbe2d9c6e58079164d05ce0a18353016216bc14280cd02e605f41478717185230846168b2106061f4619e807916011c5e0be924701621c5c6308b7f1a9e026c896821b1e8a027a38bc17d02860d4c91e80b103921c5c03c8b290fa107760ef81dc965301445768b27867a2b6a3e8c0790cd61f442fd471781622dd45938b4723e2026c10d91130e2d1f463e882990432091441647d1816219ac3e88245171e2ca23e8c1f70d32164c2db87d10e962cf45a38c451a96327c6a64b3d81d6411c63f826911f505ce0f682970b1a16b480f8173054e17dc0e38eef01123d6a594c0b11a8a2dbc6fa821b01d601e48a041178c960ed48fd83af0a4e002c35586490c9e104c20584110c1a18fc2d7808f0196034c85b8b23022e2fbc6218d2319f2144604d83f2822f023c85b85af022e14441048c128a232cac04790b70a222ca2595c2091bc52ca659482091a7e29e462a4b2980e644946388bbe8a23023c0eec1dd0055045e923808f0cd607b42d6827f0412304c5558de30bf6144419981430162045c56d8d4714f2316a56dc4b906063cda08bc1a1003601cc56d81b5048a2e3c10280e9022e12e4168875f04121ca469f8dd520c2370208bc1171a8d2b6e56d8ba88a4f16bc00585270cd618343258649075e0ed463691fb082610442d78b2921c231ca594c5af21c2338466e8ccf166e0d4c25c833d121d149e3278413082247fc0698b2318e6149c6514b23811e0e5a58ec66b0bf63bbc2b181ad01ee4cda293c2091961002e1b486ab0c92193c209840b0822192c306863f0cd60ebc1da8c6d23f6002c29380891d0242dc09b924720a60d4c58e8afd1646302c5d28b1e96470bfc04080ab135646c45b187150e392bf61b483531b562d746d4833b08fa2bf44ad4b1d86d20d4c923808123f602c45948b1d16452ca65cc836906a602045948e071a920c1c7a44b29816202045954b2398462ca46124527801619ac63691fb06d2149c1a98b3d172613f407f8b23180513f668781451b7103fe23e833712b613f407f8d129727008400e80810286052c6948d1d168611f48bf4b3d86d20d4c8fd8b93167a302c58f8c03174b2fac604833b097211f44ad4b3d81020da40558b2305fe26ac0118b3d16c62d943b084b924960b42591c0ab010236ac6858da9060e409c8524b1d85fe26ac5928b1d164612e423e833712b52e4e5c98b9985fe02c47fe4b9381620da41a9808106ea1b7499186e906ee11f45bb91b517812cae23e837512ed1c7604090a28a4f002c3358c6d0196023c84b808f23f6149c38e8beb1a16343c0558b2a8e3b1c746058c03181212e423e88788e3b42dc923808101561c7417f8efe96570204516471d9b562ca46d44527811e42dc92391fb0a4e1c745f98bf1165311f4899471d8162020438e91b10e2a2ca483f8ba4965302040588a2d85fe11f44bb471d99ee29e46204527816216bc0c8808f01021c741048b91181e305c29390a48e3b02c485b808104121c748d887011652315c6a0809b043628b2594c2ff010211f4769471d8102373469e8c5308fa086c89e400b8cd631b48fd83691726022484b90b7248e002c1a9871d194a2cbc6548c6b19420cec25c837112b51c768fd8bd906d20d4c74691fb16521c745958b1b13562f72594cb2918de01f44d54b2b86d20d4c74682090e3a334436d80230dba1ca43b086e9165632bc0668b98965726ac19b8b2b05a22cec276906497332ccc8c98c3a8e3b)) (q (ReplayFast.packedGroup 6 0x9cc2fd40ef81063eaa005c15d005500162d7863f0c1a192c208840b0826193c32486ab0016041c1da8263056206ec0a68353000a095c09180ef003e0c0c5b28adb13a62eca077c3531efa0ccc33585af04f246a460589f700a62fac1d780ef0bf509e658f80ab1f6e457c15b82eb16bd048e7be83331b562d7460180ab04f22b6c091427981562c040d78183189e03346ce42579efa0ccc0dd80b106ea457c77f830304f2095a15fd10d236909e605883530b5e2b6c4e98f7d0cd62f1413c83570b160fcc5d38a4f1d3e491c15f43f3979a0604104889b11462eec21a8297210a226212bc0b10cd62c9406c89cd0e261d0c12b8215043608641d78b4916e217ec74f80f516860814104827316d50dd67be82d106ea02c41a985af15b6048c4e98bc282470d4c27a84fb126e491c9388e9f04f20d5c2c5889d118a06040918e3917450dd61a98f7d0b5e2dec5bb84f505fa13ec5b9892b127a24dc13c8471086a16a41ab8b791246153c2c58699118a2b440e1400586a63df419985af056219ac0028ca1144e2cbc65483af0bf6014c63580ef97b60b12029c3030972420c7b9400586a63df419985af056219ac1ba80051d1e0c0c13c8be7167633bc1ab858b00a61d047a5804d236a00b40cf8ba080a7007c7be82570436086464280ef1d3e1a6463c8cc703024ee444d84351145001600289f116360ebc2fd83f30eaa1ba40298f7302fa293c5e943f385920adc15c82eb17bd0016056915f1f6e1b7415b80050dd201341758b3486eb0ccc5ee8cd506ea3a3c27a84fb04f20d5c2c5889d1a2e24dc74f924686eb02b45998b0102fa345c86683f31d450536306864b0c9e002c1da8263037616bc2088413020e0ac40a68510837705240a081471652344a0a6c6490c9e104c208864b0c1a18fc2d789ab003e053417f830305ee0e3c209840b082218345bf8e0f15b62f240dd802506ea348c0c08e27067a243444a8471032a38ac0668279170d0dd68cd801305d506ee5bf841308161044713833d121a11c471582791f1a2e1a0a6c5af145a16bc1c7852714e2014400f866b06ea380427d83af0bf62b6c5df814d004a06ec26b825718b61d1406687351b964f1c82e41bb842a086c10c8d471be603d40dd812e829b29c456d8bbf0056053426b8f8d18b505367008215043608646a38df3029a03d40dd91fb1a360814462828f0e2d2b6e0178e97275a1c440e690f094e32dec2d88b74935716bc53891a9071e2b6c4d58c0b0b62301a4d5c0b113561b646144adb964216c45924a718b5e46a4516cc250b620e3c61045279b4e16c46d545118b5e10441da864b0a220e3c74645118c9610443278107076a098c2d784130562002c2888527022e2f9c2d8838f17c1045e74985af145a02b408b838f194528b62d789ab0db20e3c66e46d98dba1ba419e9167000a3eda293c5af167616c41c78b368a2316bc66a85b1071e333a1f9c21b19010ac6037807f010601ec1cb8b3684c70ed4083800b0c92193c209840b0822192c30685af075e0fcc293851106a63df419986ab0c1a19ac17786d914e2130c98f82790bf60d5c2c58a4f05620c0c5fe8d0304c60334516426396ae03546258263052d0ac65a68bf91af233f427d889d030a35940668297188e098e131803101360ac482a80b894e319ac36c80b114e21b748af86e91f6e0adc002804d05d62d3a538c051169a17ec5388b01019a05f46b28a4f030a33f236ccb2d191e2f5464c8a25015a0c0c56d85fb160231a40be8a4e87e70ed4083800b0c9e104c208864b0c1a16bc1f98b3f0a232d2c6448d5717ee357c6ad80ab060645ac28886d8967f16bc20884130016041c1f983b50c9e192c30682ef071e2c8a490c92112652c8e4a48a6501622c8c5a386dd1f6e1ba4002804d16a62cfc5a84b479aee2cfc6ba4b23964640e2538cb4d035e311a532cb2d191e2f54746903b192514460a285108a4f3d041a94511965233ea261c4c31af20bdc6bf44c386060bf46b943f380de0e6458b42ef9652149a083c00b0d561924327841308161044325860d0c7e19ac2d783af076a032c069810705de0fcc2618ccb00fe369c6038db3015605241818efe898701fc2d88c0b1b5636e417f833708fa46a4486813714c90fce2d78bf71aae357c5388d5b1aa602ac2fd83f31ab23cbc7be805d149e33ec25c84c311390fce1818081066e11f406d87110e261c8482586dc85df18fc306864b0822102c209864f0c92002c1d783b50196034c083866b0b5e0fcc2888b4705de01fc7978b6116c62b5c18185fb185a31840788a79233605346a74b6380fe051c1684b6180a2308462d85fb14f203c46a3814d23352d1e03f814701622d1c199805b16c22d8c5b78209072e348a5b7c3971bc52d8e8af830315b646a45f78e7d17d92d861cb885c968f3cbc5a38de30412348a5a3c85d06062d1c10491a917dd2d1e8d48c1290bb346c1048dca8a231834335885d0a220bbe7be805d00ae0bba288c5b100fe051c1ba8511235230cc19b8b3f88fa243259eca4f021e2cae25a85fa90bb16c403f814716560bfc42e4b2b9a3a08246e8485d90ba08248d48bf290bb46a460d4511a35230921f9c63f0c1a192c208840b0826193c324800b075e0ed406580d3020e19ac2d7885d16520fcc2888d8915022caa288c66b0c1a2cf405883031dfe) (ReplayFast.packedGroup 6 0x2c5c041807b166d04a627b84f50db9041e08381290b2d03be2d785230e06230c46280ef05d1045e74683ad0bc216c46678b3717c201ec08b487f933216c46c94835802203122cbd05b007200142d783b50b2e0c644c7863522a61aa47af838f0a8e0d5a2cbc039076a16bc002905b0a460d4c41a92d10bd2165c2d785230d9e0ba442545e983da16b4354863506fb071478e841685d317a471584711c4d04a60838039000a19ac2d78693106a1844968888b02520c74296852323c600940ae815309623f241d182e91cee0e5c45d83b51d5603341a987ed1f1a49041be87031182230c2228e3310fe389245dc66b00721a4c44592d10d2e03548b783b50cf60d4c45f83531176205c38148bb9176230446182cf088a337a45fc66b2482233c102833115b122ee83c8c92911718441498e4501aa15241d781b184ee17ea094c8350b5e06c40669207071e04a243fc47108661f8444a4817903a07344074129906a06c406692071d56041c00281288e9b022c9a1470386a625246c9890c8bc33a4c58b8a65191106c60028693106a18441d783b5047216bc0d8898f22a6481428a838e8473491c73b81b581ea08e410241b180720ed441a8353000a041c349861125a20ebc0d882990cd6165c367884b0bc217a40da8c6116fe30b410a8aca8b2f1b3c1d6ce8d1932335459d8be71f4e045a0dac6cf0e9a17a440b41b1853216bc0e481ed036a49040d89247260a0eb436785970e9917a623b847d1c6d165e83c8c611c5630b45e4844923590eb638186cf043232a410d8c8486fb0df46498b9f16aa2cdc2f4871e850701440ca89b714ea2a0457a8a4484c70df43678ce0820f00e400285af0c263964083905b04c6125420786af076a47ec2698fef1ca614ac2a3854d0a9e15940a98e3d0d521e4c0df85ef075a0a0c066827a875b16bc14b80d5016e0eb44a488c9118225c445d84371122222c2cb888c875b22fc48b88d3130623c2131c107000a20341d68263106a3f2475b48358b5e0014363480d8c2647ec2698fc90a8e3fc2083ce590c2612bc01c80050cd616bc349880d092a1abc1d783b50bf6134c7f781f70a9a041c3c980d5016e09dc41a924103da20ae41588759292211241ac2770fd920ae46489711341203630980050b5e0ed43a2d31b09a51c0e3a28be08d9f03bc895887e843f0c3c7b740eb987e32145d0899318f22f9c66a8cd9013600cc0d580eb043e0ae436743d1895e184c8fd83d11f9113ee5cd8fc907aa13a2148c2f9052113d627d850109ea269227ec4fd0286052c6944219906e20ac406883509da1c0a10bc2171b46307c10d8d44842f0864603821717e9086610c821f1a6d205e39a85fb040a03d440b847110e9205e6158db118be29e46a6474d926220fc41988170e9a21e243acdaf18ba30a453c8d4a904b24c442d883f104a25e443c4741886610e443a473595da11c457747178a9e4c32293c5af0a46413427b8ca88a2302ac0588c06849318dc12444b78286348a1bec905119a0dc41be893112f2216a16bc4b31d350b3e4668371059d00e6065803884af095c61640398b5e001401c848b0d8e034c9038f3d0b5e122c3638e450a9a0ebc21792070c1e0b5c20483d523c604a216bc48b08c103be27c911a8073001401c825d0b5e0ed488e80ef0d8e125420386370cd60edc1d782b100ae3b1c2fd917304021aa4765854706a103be31b866b0c221abc20b83a301a63914791854922e500e606590530072331c02b805d0b5e03bc25b846b080e125420786af0e2e034c1db83af0a22149c39a907b1dce0b5c3a087d9927a23123a0cc491b0a3c6c6c34735a09231543a08c13227a0bc41758215125239da288c7d902ba053c0f692471dda0bc482485110e811c5e9858cdd1e3630f225bc039000a24da077c039076a0014077893708d6103c35780d300b600ac09b836900ae017439a84b7135e1c5a25bc081015612da39ac3690e6a26be824907b1dce0b5c4d5c84d127b203c42a873110391cd65da835f1b9d1c5e5c8835f183103be1b4803900ae016c02e8333076a00142d78717126e11ac20786af212e24f407787350e8b2f941af8b8c8e6b034c17f8745209241ec00a82b70e6a3eda49ec3690e2e0bfc8ff819103da2f5c77690490e8924de2d786c70c22034c8fb48a38052105a3cdc2f71c1d00e682980388e8b32bc65a89af196e026c20d879a807300e420482b087e7433486a8e9e80730fcc06585af000a1b1c96886111e5e00e41da8745124618cc2d4905b082e228c8a980d309c639142a781c11096203c40e81cd1b25248e295852302b249b2451c7450b5e00143638f2f00721a5c34980d3082e183c72291530a46153c27181c11c111d162d780050d8e0ed47c9916f1e5e04a683c8845109640c442484331c4d00e600285af02521d143ec81ed2472053c2d68039038d092e04080db0e261c5436e824b052104a62d7800502521d1696883f30d8d1d0e04084b68e8331546ea8c131216378239ac0ad194e0d7c5cb471799a62e741af8cce82531a4c3ec923902ba053c008924705da454c09445e180fe02046c4452780fe3632288c081176d03be0778d8c87e7101c158437584ba09848de8e3c856316bc094427992e22322131c63520b62b5212bc0ab0bc203620a6c60f1c05048e30786c6820f1abc14b866b0d26))))) (q (q (q (ReplayFast.packedGroup 6 0xeb66b5835f1759098e4668e3305060a444a48731112906165fd8d851ad231246c38b5119fe2e540c28c9e843f16bc0f6821f119a16541488e330ffa098a15ac2b51bc50dd6067837380a61b3c15acd23041236ca029cb671bc634546e58ddf1ad201ec02942b1a08a38cc6818d6d0412357a0dfd143037d087e74e8930837f0ac4002849901ce07141ee85530b5e034479141bb9aba0d7c5d541a5a23a105a09ac01503e20b0207fc30305fa37f201cc64b1f9100160029143007103be02e939a809f466c309810c807300e4002866b0b5e03bc15a80ff07e6491c1db83af009d03fe18e864b02b214b430980a70746101c07f40ef8072001433585af20b60edc1d783b5009f029c203840b07ba1b1c96881bf167900e600285af03760ed401c831d076e029c20383db0e8a478a01cc039000a06ec1b983b523f61a4c2d786c701de029496880a7076e19ac11f924113ae07b42a4855900a2391428a80d3071e27145338aed14f62954578833d009d03be052836925a2029c1db8d3924e219ac2d7924113ae07b42a4879b1c8a21fc06981a480730ed40dd80050b5e416c01c85230c26203426984070a8e38f40544039876a06ec00285af06e600e420483dd0d52151c2aa821f000a416c35485ad0cd60ebc1db85510bf604d42d7838f23f61b1c79192d101a617a40774135847a03d409a41a58e060ba446140ef81de06921b9c00505df101c05342d18ad215b495a400d8ad242b400642b5858601441d9866b0d26029c4eb80a48563102c053429186e224aa141c91706ee24ca10fc35706a2016c1cb41bb881600e60538004801b181498e4005800a003401c815704c100e600680050cd616bc01c848b0d221a541da83b7075e087c36392d1219a2cf427481be831b262c0aa818d1fa217ea091c00f018900e601c83b5024606ea131c94911a506ee0dd8597076a00342d780050376416c1278f930d8d093e18e8efc837f3e4c18e8922837700341db83af000a00e41da85af020e048e20382b0820f1a4c33580ff26322cf207fc6930cd612bc2fd80f10d8e4b442c0921c81b3466c1628b2a801b00142d781070916003406c8319223e0e5a06cc005020e122c006821f0b5e19ac348869500720ed406c84df24e23b547ae92d10d9e41e46918b7f11a2362206cd1fb07a2468411484fa807b17841d6400d820e122c00285af001a00f40dd92070d8d00f600681070d2a1a4434c848b0072001433585af076e0ebc1da80d5043e095c131812303de03643638e450a9215342a785fb058203fc01e8015040603d412781bf038a3ec207fd2710252035412b80fe81b3122c10f85af03de3e3c06c412989ea0a4407ece0f05ee380206cc5af0d8e4b44177927101b2008407f40d9a4e203f43e8885d0252036207fc353050613dc07f84b70fa103fe27e8b9301fe2bf2141c2830a223bfa141ceff015602c44dc835d1809098e01c8107076a003406a8257000a122c10f85af199a0a0c09181ef24e2149c1314123801a0014083848b0b5e048a141cccf19ba2cdc6518be11176328c0a18c7284af01bc7c68b128377122c1c7411786da03ae1b8885a801b041c34a86910d32122c01c80050cd616bc363861125a219ec1da84d3001a07bc08b8319072e263c1d780cd00de022c1ea8f67071e49c42fd86cf06ae06ec2b08ecb038603d4075881709860b446af40eb8d9e326407588c483df0c7410f91e2822f00e40068107091600142d786c70cf60ed41a981170bc2184426992d1019a087c93881bb03de2c9c59186cf16fe234469141ef8b5e1b1c3089271037623042f080fd85223bfa006c107091616bc00286c70cf6184401c8293076a134c96883af06fa10240f791db01fa00320f7cc39245503f624584d320f2144407e805120a20ad49de93b115da271453686d881fb122c2d7821f24e207b434a86910d3219ac2fd80fd029e07bc09981f5162608540e286cf077a095a07ec66b0bf6091458e8c370ac248a2006c3b525a2087c938861109a6149c74680cd04c62cdc6398be1199e1ee461e8cd7113a00c404d82b90fa603f4006426386e6411466a8b3b17ce40ec654424f88ba0312083c5af020e0ed4141905b173647ec131824e834b16bc1c783ad034a324c66e8ce1166e31cc6678053867a014a0d2d045119a332464c81a51909093e0028039076a16bc88e911f04ba3b541ba8e890c6e490471e909d01aa093c79185470aaa02dc0fb84950d5e0d5c41542638b5e416c5cd800500720ed49d0911d223e18dc9208e3d1d12151c2ab8555049e43b41ab81ff052e454435782630d9e0ba44124283800a00e408383b50cd6097476a9111248247ec49e819512f215241418e450fb124f600281072222447488f8e89248e00e41da91fb04ba0a949208ed50cd624f4357829726b225e61db83af22e524f68888ed504ba447c88e85af1eba105c30892d1074645cc9a191310e06230c174887f0e6924de5bf8e27119f0cf470041bb8b5e148c0dd42ef815602c458f8beb1806302c57a8c00837706ec27b82ef1abd2306460851085df06ec17748c1815602c45fb85b118151e6e2d784b10a4644c2158c495056104a638981290f361b7245fc66b054e07b414780d5126a06c245dc0ad0db1041e0838039092a0ed420382b186a60ac2445c4071f99178603f8b16875b) (q (ReplayFast.packedGroup 6 0x3bc34e869f0822015c18e879b04c6432c1a9871720a6002c02e805b04f22bdc0e089aa80af3df41da835300ba19ac10f83b7075e17ec02d805701a6103c00290cb014e11ac0bf8703047105fe7be8a4f06a6414c00285af02661b3c0bf81c9216e07d409b815b042e080c10082190a4e06ea0bfcd9b1be234b40bf8e1a81ff023c02e81f481fb092c4bb80ff01f9149e5d78527206625da0ddccab17d2086c64340ef8dfe122401e80051e4a04cc3a280ef20a61a5a077c0ef03751ee65e88c6519ea265c61a40ef8b5e103c1da83530e2e48bc04790b701dd06ee2d780051e4a1e6c09990cb076a3df41a9922f037601744d5479b863a14ac0ac91b88e8b12242d78fad242216b465f912501a6017481281ed102e41245234741903a20ec43e88548e630ca423047039db626aa37fc03d1e0e1182354c98f0d2f0ed41a9469380fe3dc2324c58b0335166e6de8d9b1c5e386c7058c35015a020c8af4527815602c4606427f876a09fa16bc547252900f601e852708b2166c22080051dc20b5a005c08f0015182e4228d7b066e365a296ced513fa14b2293c59b082e3f147e483b509ea001429345e9a0f213ea2d8c3510731166e0028411007a3b842cd417f82fe27722cdc5af071e212c422932710a9137e21988b089bb182434042d785ae214a075c0eb000d063604789ac81d7182c8fd81571fa100f626e803d000a19ac2d783b5076e0ebc075840f09be476c72992c90c6606347f785528b2b2184279885e89bf034c075848d075e0edc26e80050b5e137c7928633117e08e226fc03d01a603ac22c83b509ea001426f8f790d9e21141b689368aa707b476d82968a4f11848c5854d20f23e5427dc6cf1c5d13762d7803d09ea00142938f7909f60c7480a91e30a4600940a984dd1f9a0bac77c80110a9e162402f80690382205c43a44fb81d6123401e84f5000a2b7c29380051df2151c1da89fd1ef2029c235852d01a613ea296c66b04ba18dc4bc86a289f713dc1cc82b11182495427d9031119d149e01e80eb08b2137e14284de89f72df423e925489ef2d645c585b1170103ae002803d09ea3f2420b8fc5076a034c5be80eb10c2217c2798e2e84931f5412444f58632122420b44df908e21244298855108a18047aa42d7908e212442a8f77108900f62088005007a16bc1d784130c1a0ed4315866b031a11848c58f110fae15342aa832f065a134c35182d704e63e940da8655057a3c3a01ec5af007a12241c743ad90c620f4808881e807b029c3158005075a137c20c8b4123163c442aa87d70d4609cc06880d3007a0a5c0be8c63185e2e0404d905889bf0eb430684110c56001494882991c52137c77c8f7925a20a4c2b2837289bf10441a843ad882241e21ccce291b2e16c471d437b86320e621bacf0101750dce426880f0fde20ea0c3c905052238cc0c3837a86a32484178c74110c610d442c42e9a0f238a216bd2830bf50b1e417883710664ce441842b19cf2326a001c0ad00050a6e060846084ff034c1a941bf8d9e06fa13cce591dd6433415e42639f9a0b7c7e1421f8a9215641a842179d963c2409a41c7847a071a001c21b000503fe12580ff12ed082e058915e8413057474041ef8536154a086c00f021906762a4855b0339070e2a4855b033506fe174887b10f221a45098930832715347fb418b8a8e4a3a0c2c6010fb64f2a0a6c4f909e6258a099c30f05e101b60c5819280830104036410782ca448201cc8a1111a14bc4484005800a126401c864f13a900e601c86350812102c1d18595037e001424c85af076e0ed406780c702661a6434b810722a6039c75f86c7032a009404a80870c1e481c722936f0a5a15342a78047029a4cfc83d827f1f760ac41b9414d8b5e039c012852d012a3afc0678195076a0edc335823905da0b5c15482b106e904ce00280390816165424c85af026605340c241bb838615840b88175026904ce2d78005037e165401c840b0c6a0edc067813303760ed41d184990cd6039c75f86c71e4e0094043860f240e391406c90db0492087c1ba41bb89324c620c2c1ef248504ce29392708073001424c80390266491c34980e7004a104c2ca866b075e031c16380f5030a408c13f812e830b001424c80390266491c335869308260ebc16380f5018e16a43068239040a1bfc58784608267001424c86931cea1924209860d0bd200e42ca81bf076a039c04a808d06a60b4404380251d7e19ac2d782f1075e031c9b785fb1fa247ec13c8133042e09fc78284610376014c0c284f7119106ee1a988cd037638cc4a483ad09be082c104859b09f5085e07380251fa247ec04a808d06a6021c75f85af040a03dc16782ab04c6085c029897109e90b3e2d681c084c7039c04a8ebf04c509e61a985af20462c3c2309241059e014c13c8184859f0b3c14183ac8d27001424c8ff48bd3001424c80390b2a19ac1db83af076a033c86a89350bd219240738ebf0bf6009416281948b3725bc2cd89688bd34b440028499261d178693487f88b2f0a94814459581a200122a9c8d306ee2362293c3d520b512de7658fda837706ec2d884b689f70dc447544f7851a181444d88971446226227ac8c91292239a26fc28d06f5098e1da80cf06a6098a261c21711ba235c2cc88d4896f36b41ae8bb284730ebc11c428392e20a0a1e8c54d24b5) (ReplayFast.packedGroup 6 0x1c065916f021a002c7ee85af01fa06b425185b08253002c0a9810d819e00f202bc6cf021a366a01ec3b5000a001c7ee83f5007a331c1a98369026900f62d78005000e3f74005803d01fa0ed44228853109e13cc471403d876a002c00280071fba16bc8b680d100ae093c01e405780163fd423580c7000a45b405383b5000e3f74099839909ee2b7c02b817b02521b3c0188e0b067a459c37486ef0eaa1d4c164843b0572106c70b417b800a002c8b684f70732001c7fa840f076e029c1da8fdd026616bc91184d10a8e0fcc2968d2f02f6382c19e859a82f72df42ca40fd863a3f242da80fc81f30d5c2b080f91d95002e002800700163f740998f8b0b5e28bc075841121c2048a005c007000a002c7ee813320a616bc20884131996048a005c007000a06e47c485570a8e19ac2a8862b019a066c8018f8b25b60a641da83b7075e104416b85fb04ee002a086c17b039a04320dcc007000a3e242aa842d0a8e4b6c1da82d70b5e10441c781b586a20ba20d8c0ab15b506b618c8a56830f0c7472940ff8946228c07f417f86920d3c02e81ed0d4e06b48e8417b902620642cc881482a716bc00280071fba1e6c1fa84a305623df40df41359092213c2cc884682472d148578e18821b208c4138599104104162d786cf19ea2f445c5807303e503f61c984a281df0c6498340c381860df2075d3c10d4e3812061d0d50bd10266251840f260d015e03d8d7c80a701ec03e8d8a809f1a4c58a400b8b5e0e3c0dd40078016032c003804f076a2464354404f800e0ed400584110c56001416b86a30e620d5c2c1858b0aca0a6433583b70f1a0ebc2fd827706e5001e00580cb000e002c002804f1f1a3e7c0e2845925f203343e2404f800e13d4002804f08b2105c7e48fc500a612bc2f44053800e013c22c84171f8a3f241db83b509ea001402984d10bd1014e003804f08b2105c7e283af0016109c7ac88a3076a13d48a180050cd6014c31b8e7304be2df42ca80ee80a70ebc1db85fb01e2437a027c3b50b5e001c27a8005009e12d425884af0aa217ac87981ef0d4627f457480eb131627f2027c3b7076a16bc00384f5228600141fa804f0d3618cc31b869d0266014c18e852b1ca6093c2918b9b1f46054c2618fef16fa20442788bc680a7013c31981330d3a18dc2f783b7076a001c27a800b228600140d8846108d6123402984d10405014e739820321aa3e542a7827b024604248fe815703e9013e1d783b7076a16bc00384f50016001433585fb019a1184207804f00a63dac34f8277106a1fb40da91790faa25e48f192031fde394c0e44053875e19ac1db85fb076a16bc12780f1026a056479285a9098a487413b810c809f002c1d7866b076e17ec06680051dc20ed42d7804f09a2014c02b858d0d3e061a02bc3b7076a134400384f5000a3c94099820280a70edc1da84d10016001c27a80051dc2269c351829904ee1fb43ea923d02fd013e00583b7075e0ed400384f5228619ac2fd8461091a095c235800507e603c4636804f248e0ac409b81570266230407e40078016032c335800b0c56001c57d80cd076e0ebc2fd91ed076a00147c78f9f1e9e1f548b4803d832a015a003c5af020a19ac002800b0c560864003858d007a1a7c029865108260ebc1db841122860e3c23081df084e12c42898e770086158c01580c3018e06e407b8099163a05ea10cc0cd09b9077e1da800b082200f42308427075e04cc16080070b5e1a7c08283b70c5619ac2c6935f21be2b642fd41b1819a002a061c0c3036103be2d7838f20f20b1c6178d51043636d202bcb7d12f62042003c053076a0edc082866b0c560ebc00380ef098a002c00280cd0ca2104c20885af00ae393483c8d2480af002c063866b0c560ebc0038053000a194420885af071e026428d403d80a619440828413075e0edc1da84110c56002c8a180050cd616bc79280570d46151c2a885ad25b617ec06680ef1e1e04d42d7838f053600f469240ef8a3a3f4426940eb96fa4e7c537896280a7001431583b70caa04142d7805303da1f547d2405380160414002862b076e195433583b5075e03ac02980cd09ba16bc2c680ee830f17ec13b92fa81df002c34f80050c560edc32a84110cd616bc1c78461053627f43eb8ed712f24b82029c005001618ac1db8655019a137433583b5075e03ac1288105082216bc35185510b5a17ec87380c7053607b42d7838f05620e640c3805301de25c44648fe8820b002c00285af0432194411c869f020a077c2a4855b26c64d2c9a483590331077e002800b043216bc11c810508260ebc1db83b5082218ac33585fb04ee04d406684dd032a39340ae802b03be48f414c817e826b056416241058d3e002c1d783b7076a18ac33584af0a16001c2c28fef04ee010c08280c5084e04cc09a42398432194420983af076e104431591430cd63c9402b86a30a8e155c2a885fb04721a3c78790f484730edc1da8fef053645a210cc3af076e0ed4315866b21aa195406682190d4608e4887819c84732b1c4bc825a84332b1c2a889a7058a17ea101c6cf1c5e2f441ae8e1a83eb0ac4697852683df0c748f141c99a4a38cc305410da5f603142c2810c83770b440bfcb7d075903be46189491219015e7929313049100f601e82831c66358a01ec90503de2332005c0050b5e00f437f848d0912))) (q (q (ReplayFast.packedGroup 6 0x3ef22ccc047000d165e41488830c4e21022cace8b05d9076e09f81da8b1b01b462c458b87de0c2c1dd458582960514683457189c64e2a2b3c3d11ef915762ef85e507d9155e66d864119c1130e2228770822f130c08b892e8aa70c1436f454f9bd20f1c60c454784ba36da29dce0d078e30a2299c4f3066a3b0c0e442699d5a1cb43f285330f91079614f81e504d114b61b593348a57180432345278cc6167c0b18e4a8a370f0c1e58c14852f0e7414b451988a611544b945178c52246a289c60d200d14461c2857d06a9142e0f085a72589141e2bd86bb0cf90866254821889f7114481a44f78bfa190a27acdd91bae0f14608418583f6061225fc7b30c02159c27c84bf0fe908860fc822084db0a7c13644f18bde195a276c3251d624b2a272c3a71fe5137e27c901289a737ac60e83c51bdd037e2b580de89a3169c0f0921a84070a7c10187cc82df39540b7426da1423954136400380ea000a267c54d0aaa16fa264c13d028e34d2262c03300ee048c1b5914c8987045c1b58912896f1b3c49c8941128d04260ab810888eb215442388491eea2112239c80f051a215220bcac704c10f76724816921dd0f5e03d814700d50f4628c85170055060e0188033163101ae0c186e700d50ece0cf801123390b4616886c2812f025c2dd8a8e875b2154144883a873307c478543938c0a07ec36b43838b7a43821becb85170611d459c4373914e137c45743598bda0eea0b7c29f04e105ae2c581931dc60d5c0b7816b1e110d3e2e9918a864f360c81b832719250d26194838e864f11e464a42d991be0a7442042d785b20b5c23c847b19810ba67108ce119de11e467442d985ae37dc23e8cc285af37ec6fc847f19890a5e2c88ec9084909de13b82968583199c567427584ea0b02168c68313d61b12163d07910a10a0e1418e34858b18347ea417182e23a0a160cde7196a11fc6ef42b18bca17b4329429785620a5c23a84771c390ac66728ced08e6337213cc9750ca509de13c827685430e241c1802a84eb09d423d847d1bb90a6e0a28506852f389423f8e30852b10e442a4283a67a33ac23c8ce284f718347f9427784ee2784673427988da11c42378cda84ef11ec23e8e1e84eb32cc23c8cb084c718142e4425f92660a2447b4257928e094c46f4251905a276441d424f80a20cf419b89c4849715442a48ad30b7d00fe045803e849313f48668d2e848f0c648f0423980a20c0c17b8ae483cb1d4440541e383c607920f3c1e71e750866331861f1f663c5a083c0b7020d080e72a8aa0836f15c43f741919de619f209acebf0431011e0c8840b026a0a540238f790b5e10248ed90cb03da080c0db83d5213e045c27d41b7819a064420581352196011c2d7829503da3e0c12341b5a36a418c2a141918b5e102c363804704720f5c0c893c11e2a3e3c0db86a3001e03bc2324191808e080c11c83d908160e8c1de80cd1d7e3b542d786c7032241e46718bcb18c630bc28880330e1610640da41919cc211940c88696848f011c75f820322de086443781171c5908e60238ebf081616bc36382030432212a0dbc1b71c090866678821919c611c4716421988de11f467942038b5e4c1402341df8b22163c44341d79cca150a0d8c2a111ca232a0a9c2b905ee0b9a094c70f0e221bec7a5906d014101b604d910680b33d2c8cb4047808e080c20584af096216bc367910a808f034c02c81b10816011c02c8d390406034c86583d907ba0f4c1a98fb50766075c0ef80a5141a12dc14b40598b5e0e3c2d783191996102c02385af040634e40a983d3076a053416b80a5076e40bc5068297042e3b2c0368058808f04a402380d30363080c1da8b7d108904a613f80478b5e3c9c1c78319081616bc06983a3076a0edc0a680470432160c72c835724463b2c31c9284808f102c18c8f7d076e0ed41d180cd01a608e410185af072e30e43a6806f03621b3c0a682d70c72139c06c85fb09ca04a407a8297245a3b2c13a8046836330d467a8d9b171606c45e842398406432a10ccc392029080e205813483eb01cc06d41f380fa290a0f7c17105b1077e0ff8a16839b182432641c98ad24b020e2c4530d1504e609c9064837f18dc2cb41bb864e4a220dcc495099d062629d8188835f161426441ad80f206ba0c3c58f258505fe3378f1282f742a40524153a1960e3a0a6c54b0aba0d5a09ac5af000a1b12094c58b07a20d5a091c0331581043617e8976820b224c297888e8017053400540ffa19a3f4412340fd851a0a1c48340f9901e21344ff883a81df3b348c540eb921e13b448840c3812a454204ccec10b6d015e2b3856d113900f641d880f252e2132005d12912cd001e0758005000e00f404c85af02fe001c002800b0b5e00f402b80eb01fe02660028007007a015c1da85af1fba002c0c380ef0132030a075c3b50b5e00140038fdd001600f40c3805701fa026420784a321963df404b80eb216e04147ee85af01f2033492281ed1df61b3c8248df0820b055479940f99fba0b5c35085ef066616bc06a81050aa605542c580f881fb0ed42d78005000e3f74005803d030e263c0614057800a001c7ee800b007a04cc8b680eb024500f60058005000e3f741fa85af007a029c829810d019645bc07e879b00ba3df40948369131e11ac7ee805703421b3c3dc40fd876e001401e80d30d02) (ReplayFast.packedGroup 6 0x295c4e742d981b20a4488542d18e7a002c24a8a3f0016036439e849523a64d040ac8551278a17ac24486a110ae15642fa842908d6101c0e2801900a22b8c52d8a9905ee3b4a105c01900a22b9c1058a9c85371cf40058495160d002e39e84b1096619d416c829b00a20b0c10f873d0aa215240058a3d146a28cc19b82910b7e122c1ad8a3a85230364456400b85b20a6c028873d08d615442ac85f50a9200641ca84a30852101c207800b0b5e1ad42e1810b03c6215c9c28291066e0b42148c05105862b5c10f84af09620a44578845f14a90a4602882910ef61d54164841505722b92005c01900a2002c1278337006e2bbc56e8a151216029c500400b8ab217d4214805105862b5c10f80d9095e12c41c18af115de002c4a9844f12b10e0e06c84af09620e0c0058ae506b62c2a24dc41b1329117e25c93a912c5105642b85590bea10a402882c3095e105457193a508a6255a20ac0510572455c1ad8a5a872b006416c829b00a21cf424580e508d615442a485bf00a20b0c56b821f01b212bc2588b1115e6002c1c1c0d900a212bc2588337052225944b5877b276a1d5482f8ae485b30a6c028873d08d603642a884af0a9212c49cc8523063a171432385af22ba175c245813705b228d451d82ff05221dec36e85e9154a0d6c51942d98e7a12c425982d9080e4bfa16cc0d90e7a0c742eb81370aa212c425785230a924e642e286b510ae122c8ae85af0c8e0a6c23580510d1e101c16c833705221dec3aa86dd059202c415c8a9085b315642fa842905a30714577429b8e7a12c4259829b0cea2c0c576835b15c10a6e2458b0685230cdc1bf420781b24e020e1cacd01b2014416184af09624e440c68ab700162592075c28b0cf1039619b8af281b3039407580d9012a0c6424b8051058615640cbc0cf2271039607280d91e4e03aa072c0d901d617ac2f184910935036607580e51d7e03949af82910a9227ac39e80eb0386081c32580bd032e014416185eb0bea17c425785e3236e03620cbc5490aa2170c16880510586087c2ad84af032e05cc8248aab031a001419b8964840f0144161821f0a9227ac075855b040e065c0678b07049e25ec45741c38e7a194432780eb221e033c30540e5852215244f580bd01d61cf42f5855b0bc6105424c80e5135a0a6c103819703850a6e2a8854901d61cf424c841501ca17ac2f189ad0b8a12347c48857081a4d7c14880bd0ca209644fe82af05b21464564429181a203aa0d6c55b095e15240cc937d1139067653f8a6b034e27a20c6c051149612e455b40eb8e7a19340ce81ad01d60c641c140eb835a262c075854913d61cf40ce864b031a014405e8291126a189c8248a8d156e2aac2c289bd016207ca148c0eb035a1cf42a489eb017a01444c5864d033a192c0c6863f095e12d4259801500aa41245158a8d14962adc5558019016212e4148829a833b06b42f585e3031a195439e831d269603ac2a4867f03ce02f40e1418d8e7a1944327910f01d6178c0d685eb082606340ce8051095e2aec58889cf15ea297a0d6c1ad00a20b0c178ceb91d8d081e2f58551095e152425885e30b8a18cc32a41c3a0922aea0d6c0eb095e12d40e1873d01d615244f581ad0822192c2ad819702e64d7c178839482e7156c2a4819700a20b0c2578ab314fe2c1452c934d02e5070e08781c300aa3b1a0d6c73d0bd615442a485e3040e170432a910f0c9a06b418c8f2f0c1506b632680eb0bd6178c1038655221e1cf420585490bc619fc2a885c113fa156c0cb85f7095e2c1c30580cb1e220a0482481ad145611f4555420781d615242f1867f0e7a1934205820726be0d42103c2070e790e56257893312562c2444d42079472194c53f41ad92be266c4be89a3132222d480640eb80a20b0c34184b109661cf420592ff01d64d4402880d30d26193c32581b9047219340d6868b040e1aac1ca845f15de272c54c8b0b147645ac70842078e7a03ac349864d26a212c4259840b25fe034c327864b037208e40d6824f05e24d4414284af0962256c4ae894f12c225549ae8f530c4a19841ce93d10fee1bb43fa8a9b040e29720d6c0cd00a228e45768a9709fa272450c80b1067206b2349c64d0a924b6c0668f1106a22c1a347c05105ee0bfc56e40eb80a20b0c341864d0e7a03ac123c24726b91a0e069878c8ca7014425884b325fe2b8417b80190c7e194454b80b11e3208549d78a6b0152086c50240eb8c9a01441618551095e1524258821f0ca6170c34180d3049e244c486913101d643f2345c0cd1e211a0e329805105862b5c323873d0c7e12bc25a8a3914fe26245828149160e193c54b80b1053644148f58a588ca70144161821f0c9a12c439e8551095e152432585c5268a056458380d3049e194c51f847d15e5194e2ad854903322a14454464d88221cf2305c55b0a92066402882c3095e182a313c19d00a212bc3134647803228d40418a2488ef2c0c5768477147118ce0ac93448c4f288451589b115ea28f224dc49b0ca6396c32b461f861247ca305d39f150a22722f4c5e9144e02b44f845e9815602c44fb4105820a22e22f2c853108e0fdc42545338bfa14ca2e9c8df258e21022dbc82d259a20ea118c231055d16d63368e868993132469d40418082158a2d8c85304a620b22cdd0cb0b3516b66f68deb08f237922cdc6111ef2)) (q (ReplayFast.packedGroup 6 0xdce30886810cfa15341b980cd23150de647c88ff097a240a1b9c6110d020a4c8658f791fd64824208840706f2001c1b988f111ea23e447f88f30f2a240a1b9c407082248243088feb21961a041498379000e19f42b28f790cce0dec4a588a1122a247c493893b0b2205940fd83230c420e74253837286f73de44268407082248243088feb21961a041498379000e0dec44a8899114a1e5444b437b880e104490486111fd61a04149837909f207ec142806086f31a04142894711fa394444f8925123a07ec3008667094e04041ce861b0dc21ce410943738c0e17720e3c241038d0ce62fe8fae851723d41458898833b06744244335a2f2376a178c1c510d90bb603c8d0085b3082c7b18f2a8447187411142d18ad615dc44f429b89ea146c2a74297874649aa08ac84f105a045440e4125871618f4855812505d9002e00585b48083002c0204241801609020b8c00b02e10a4600583e0807f002c01f4289801641ba13dc00b146d093e00584028497002c99742478016398a11cc00b267d08a600593308087002c021421f80163a12105c00b2189081e00591f48077002c01d41e5801645ca0ecc00b20d1075600590168387002c3eb41b98016158a0d6c00b0bf506767688844824b04944a6417b80160e8c306817b15d50666005862f0cba27041f08fc107dd065e74a90ab014d061e78f83c3024105ce2fe83350fee1ecc3fc87c10ad23c7c26d8187246a494c09d837902e506362d490c0824318640904173816a154a090c58f2539043e2aa832f23de139a085c843053a20e207ec5e709e10396228829681b30a241c940d78b3e0792061c3a704f502f6114918480d710dc75e8ef70b960c8c2ea92790841014617f9070806b00d480240378c0e261a01ac5390a6d00662c192f48017002c39e801900a20b0c2ac8035012a0c640cb4035806a00dc00c800b0aa2152475f85c2806b002c2a485e300d600d4068868480d7002c39e80191e9900d69af8037006a00640058051058612bc25a821f01a2033c49a80bd049e22bc08780fd038500de005873d006a01440678037067a093c1f489ce806f014416185590a92006406c873d0016033c1ab80d1017a178c342893526be042c0ac9399006a22bc07e937e806b0064005873d006e2c1403585af01a2031c0678a191d7e00d2035c037160a002c02882c30ab2152458380cf06ae2724061829106722bb201bc00b01b212bc258852327320c742d78a7f22ba2a5c06880c7019e2acc50c83d7139100d64e48ab314fe075403d806a8033002c02885510a9200dc01a80190e7900d601a873c806f002c02882c3043e125c39e40198932125c00c85bf01ca0b6201ac00b09322c1a00cc0d9096212bc291800b0932125c18e824a8017014416182f1006a0064005935f0e7a15242f1824702e500660058035006e13ac06c80510586154425785490242093c14881d90b863b544c580192212243a00cc0510606006423e80d7138a2a4c05886d8824312d4259800b006a00dc00a935f09d601442a485e301a6015434280bd02420dcc0c68a3514560cdc07e418d8bc61524342847d20922aaa090c4b5095e043c2f185490d0a22d40c6899c806f00d439e800b00a212d425980370632066451e8019002a00b487589cd067a01343748f4b0eaa1c440ce81ad08e22c4458581b921e62a0411c81210db106b600c80e2833b014400f80ab0592282415c8aa515c906660058037040e4a7a01bc73d006a002c06c80510ab612bc2a484b1096a12cc01b8a3d146a4e6418e810b05fe0cdc323915d026e05645138a2126be00540ce89b1271a066436c82551155067600585490bc6034c02a8685272622ba01bc051058612c425a84b3006e2b5c578847d002a00b40ce89cd1e720ae433a8ae4833b15242f180d300aa1a1414d8ab6806f006406c8051095e12c49cc831d0216457409b8159033a093c0d6847d0e6a2a4c4e290f3016200da0d6c55b0a92066406c8051095e24c44ad88a926f60954080874314a906769af85490bc6034c0b9c68506a100de34786d8806b1cf400580d900a20b0c51c8019033a2c141818173043e1e3418c898f012200dc1de802b143204dc01a8a0501563e5c036403587b22a947638b0315c200d41b089e882e71cf40ce84af096a12cc10582d1035a034c00a817300aa043a168c1b9160d06b610580510e7a067458283031472006400584af096a29fc0ea81ad221e2a5c0588867004a0dec2d791eb1d5d06b602882c3269a06b214dc0bd1169082e028873d033a2c141818a39001612d42598aed002a00b4105847721e62b8415c8f39139219641ae89e8841701445828303003203642a88549269e170c4c58ed514b23b4c54b41d981b224c425784b112b613bc4ae419d9472006406c84af09624e642918207063a042c53f85af22ba2bdc09b8159152e02c41058eaf03b24df40d091250339082e02882f705fe2b848e98aec821703649c3400b8e7a002c24a8a3f05a20a6c2a8873d0016125424483190a92082c1c685c123a6042c85b85510bd61a8442b85590bea10a402882c3095e12c45868a6f273e114c4ca420b8ab2152425884b3070616541c1838700a20b0c3c68333092a12242ac85f508520c6425784b1006e0e0409b820b221e3a245868a6f143a4e7c24d4383892a0c6402882d9067a) (ReplayFast.packedGroup 6 0x365c6268d99083611ac3c48759087610f433880a51d2a033c0688b591ade0cf46bd820703fe0eb2029c00917fe03240638c4d1b2e11ac0538491077a362c18280cf07fa2d643c4833b00a64702064c3f500122ffc2358c9b094212941ca82a7077e031600480a717fd00b618d8af6801300b42358009018e365c0648d9100a2362c18280c480a3362c18280af189a0ef41e38d81019e2d64029803106760134377877f1f9a0dfc6bd903f00a20adc8cc8d9a81bb00a409b82eb056e3eda064cd97018e313404d80091b1612346cc841b07a6033c5ac400988d6124424b8d991b22365c05783c501ba35ec1808737189a287c00490d1067a03245ac40dd81ba0aec248809d1d42467431c8ee881bb031c2488d9908d6125c6c88d8105f60f14062ca0b1899017e0638c4c805b326c016805f091203746c88d7b018a0f2202fc05f094903760168c9b0156365c23584891b220c0406e8bb100e6036c68089770e220f1c09b83b71b022d6418680910055037601684891b22326c8f68c4d078204d2016cc9b0156365c2358d990942128c01680dd1762022c1da8d7b0196033471c8b59026e01e450d833d12ee1c4418182f71e96366c6c0900b22e225ea06ec0ab1b2e01cc0b687111e96032c5ac802f22ce0d846bd888b1b01017e64d80ab1b2e362c251871d0e223d2c02f8c4d01ba2ec48dd83a681bb02ac6cb871d0e2a1d9c3888759010211ac17c905316b20cec094837f077a001c23484190875017e64d80ab1b2e362c251844108d602dc1c1805f16b2107c20e83930102463c89e8629077a026c055871d0e221c84387870707ea2a1c541835d00661de46c083cd017216840b3830f1f9a0bac3c2878103fa35ec15b87c30fb60cdc17f84bb0595017e64d80ab1b2e00b46c5871d0e1e1c1c2358c4d07062d640918392805b313404d8c9b1b2e12246cc841b005a2d6450d803106e900b66cb8c4d0912366420d8c9b01ba00b486192a710e6001c178402d993631346cb84891b32037404880ab036a017c008802d22f229dc6c041b588d6326c62683190912366452b80dd01220e440da890b235636020dacc9b151201cc0da8bb0872315fc2448d99189a326c23583910266414c6c08bb100e6242a06ec46b077a037403643d380a600c4176c33b20ae01320bfc41b00624cb2062c457077a11ac5448491193602cc176801b06120bec15380db1b3636045ff870f05760f8c1ef918f0df6419c83b834b189a028c69a8043042a086c0628d6102fe4c5a176c4911936365c1768b5920a62ec4039914685db124464d846b05d90f266cb847b07922d640658c4d1f9a360417d83c714150f266cb847b00f23f346c083c385f60f1c68043c19b2e02cc23d807901b61c441db8d7b0e1e1bec1e08bff0136463c8a483bd20590f0615380a7077f0ef468043b7860245aa1d3c0cb16b10be618282f905fe36446c08d7b07aa3f321cac07900e62d641c9d05317610e0623d8d96854f0c0417d8d7b1b020aec83942a1951202cc05880ab1b2235845ff828f814a07d6053823704560edc1e981ac836b44947b1820b0d9905de0af8e7a82db11c40fa4135a0a62d62078c3bd014d003e00782b31095003e96882b3051e0e4c0bb800f01e249cc15386c281e30a3c7f6839302ee41ec159800f234a01741508353076a031c13b400f80ba0a3c7f6839302ee003c772866f1e2a0acc0b687b701e206d41508353070204d434e82068703119409a41b580ba0ccc0d082a708ca21dc5c481b5179d0a86159828f02da1edc772815505422cc2159c39302da0a3c3db80f1051e05b43db8ee502aa0174159900107020b6c1a942b3a5aa0a3c0b687b71dca055402e866f07020d4c16d83b5040e07740f3849f094a1a4435f863105650e4e0b6828f00ba40643d8430b8b4e25340f185c483d329a420683870d7a07a430683a307260c2c0cc85cc872718342068fbe870f0e4c28f85210d7a40041c3439387261af41c284cf019e14421c9c6bd070f0e149734383867649521b9c01b01b50a2e1458909050e22c2195c3c9077e30c2168ce130782309a13dc3a30c2209ea151c5a52181095612a855284b7148412d41bb8ad649420a6c3a30c260b7c2c18f7d218e3efc18e802b07aa016c0dd814d06ae0cac123429f80e602041b340419fc2010213fc62f0c1a0e8c0d64189894e13e43d641278c0a395c146902a820f1be42a14057a41221441c38373091618447f58411080e0fd40838eab00ae226444b88a109f6227202bc3730916041c75586111fd6015c1c386630822101c093891f1276249c31084a702024a641ce8451100e2014992872f0f82145c47f88e105260a8c90388c7122a0624293412786e6122c0838eab070e1abc20383f5109a0bc481a410786e61abc20889e704a2183c142858113ce0e1c1b9848b092a18447f58411080e09fc09388a1122a247c47f81fb0c421914463810709523a444a1410782ca15b42c887e9124e1e4c8b7831f020d049e1b984950c1e09fc2c089e70c22049c27581c5876a39a2093c3870c2e18447f5920907ea049c47882d10c020e0a093c3870c2e0fd409388050f6618043214127870e185c1b9848b080e3aec94d8299053e07141d287930862485c2b08555024e20721c3c3730d5e215a1c1c6430fd61f04928437b8c421d24228839d1c85)))) (q (q (q (ReplayFast.packedGroup 6 0xcac16841ef818211a20f6cd43043636820ecc29312a1075670e82c5014e3f3429d41c78b264aea0cbc4451db1043e3c983ab22de331c03280c7014a09dc31e8197071e16e40879204837b18ac355900e836b18ac355901a83331ab48e7419188b210b421585550bda426208bc4610a69042e1c78944820b0a4c36340f7888e1e5c403886b084103161de80a71f9a0a6a032c3eb0aba0e8c9578fbe800b0e8c30886690c6a06440028fbf24d60fb4052824120b63a82020cfad018900e601c89e7007600e402b861105263f8c90391cd0bde010201cc03b0c22015c7df82c308b6141c22083a30cd201947d68f5723ee161c16f84e5091e0a1407b819925a2034c7e9907506aa32fc123831f022e185431c8593007214bc08284bd11b5041629781fb11da041450188ee8073215c344810b100e150495b8038833300ec03280f700763eb4220861100ae3efc16182df08b60de208bc2af04ba06b459e90d9245207b40d881b480cb00ec062806501ef18442838850818b184402b8fbf074619a435c819880cb00ec30880571f7e0b0c22d819510a6215c03280c508824a6c402873b100e1f043b784bd0ada015c2358845109221340fd8601050e0c8c1b687dd24a23de41078213068601ec2758501091e124c7698556818b4b444074065888200ec22d88572536201c3e0877500ca4b4444840658ada23c44e3922124a20b8c45e84eb09e6427c47d403b832a11940ca83a30c2219a431a927d00761a0490393290c1e46943558065037a0a440ec9201167a148c25b838f022e0ad2032c03b0c2249f4340800510a100ee308927d04f618d40ea803b0d32432c7bc804108160f5420485991f86184414c867d0b123de472888fd113e12dc94b4041818a06f201dc2850c2249f413d8635074619a44b6867b0d561a5407b8a0d03fe16647df80d103fa019411e83ef1e523a848339283049a00ec02081c7071e0b7c8e4881d101e2134818904e838f18447df83a307de3a8490f81bd25a24a1a032c84b0c223efc31a896d0d5619a413d83a3141a49f4122920125a208140328239099a07bc01281b91eb6071a11cc5230d9e0ba2032c38f06260e5c87080650731081642581ed102e0c9c1c78c3905be14a43678d951b1e11ec64c41ff8c2249f442841fd852202f488883ef09ce3a8207bc6110c6a25b435586950cf60a1493e827b03aa065433492d103fa03dc0ff884a81ef095c1ea88df186e081486c80f7245213a42cb41ff986e24a47df80d1040a436407b92290372174c198834705ad07f661b89290b323efc068820521b203dc91481b903da0cc41a3884b102e0c9a0eac1d50c220a4c73386990d01075630881d5052647320eac2390c2217bc14992070c1e02940de840b1e0506f61d1858a836b0abc2d8803916b634240c08d54832b0e8c217832d0cd20cbc308916f08ba091c2aa8195069e0a4c12841959e0e0e8c317827f08164a0c7df80a507de03bc7508fc101ea3e8209ac40b000d02863568ea880bf132c7cc40538bbe0d62028c4911e4d013618280b50db50026004804d193606540268c9b018e31346cb805f1b22014c5ff836908f201446b3405f9b2e013464d80091e4e013464d8009026a02846c5846f1b32017c1ea8bc7009a326c004874680bf362c0268c9b0012039c050846f1b32013464d805317fe0024043917b1762131402f40a1809a326c00480a1032b3c9c6c540a186d200240268c9b0142216c19d8135a3122d62050c04d193600248c48696809b04d40ca8d9106320024544803f176202845ac802f00f20a840da910d009906d66cb80a116b206546c8833d076a35ea09acd9700123fa442540a18142032c62640a1872a06546c88d970012212c7f48319032a364405b83b51af60ebc6cb8135176200cc00484711fd2366405080a717fe45ec091870d08c21bac730916721d62d62050cd9708e236640ca8d91076a35ec09a8bb100660a841de83d907aa2ffc6c0809b01421c2c15c82f70dfa10cc7ce4135836a362c1508d971fd20e0c09a41b5832a36440048a89063200fa0cac0090702212a0c9c7050df61e3c387837307f9062e10d816d815641020b5c2f712ed03260ca818b03260f72029c009018e31340298747176203446b780c51ae20994052823d03fe34d40de81ab1179031611d80a480a7014c6b08a89018a029474a80cf049e08fc5ac8d911b2e132405a800901ce3c9c03780871b162ec42f991ba818b365c6b880c7189a002406780d11ade09f4770826504be4124480816b08721dca029ca89018e313400491c31ae2029414780d1045636446cb8d6f04fa09940298d990522039c306911e80a711b441f400980122ffc053800917fe014c0648d910166326c05a8d61018a3134544816d092247141488d8b1b020ee40678d7b1a662d620b6cd97018a31346cc841b018a1ccc42440c980120bbc5ff40c5818a031c64d40c58542014e0298d91019203140048bff09124ab405340c9818a014c6c8800917fe450c25140c580a6364424b8d8b091a36640048bff018a0f6c1ad8d8080a700245ff80a700122ffc06480c707ea0ef46cb8c4d00a6366420d849d08d605b41fe82f506120c0417d899f1b3635ec6c0815907620ee41f382bb0b3600245ff80c70e66029406780d103aa06541458d6e82db00245ff8a89018e) (ReplayFast.packedGroup 6 0xc140018aa3003e020c4fc408b895612a41e382e681073404026c3bd078e0132001c003155a129c2558083046502268a4876b02a5000e04184ab094e000c55a83030599000e04184ab094e0b3425684a70042006c17f82f715522a9c0228a73000628a408d80950e4645c438c8a49020606041574003863a007400189df011602a4371870f01c22ae4235811c80070114539831d003e27e4044918d15ee2a2c0018a62811312b425480911376022453181a7020e0462044c0911376007c4fc801d09c6419c0998013077a467c2b882150342075c05140838ebe1d5c39486f101060bd401082ff06060bdc5548ab5154e022453980a9011602444ef89bb0a8606840d38a6320ce004c2b840a9803e27e425684a9231a2bdc545932b14c502260418303156a0bfc0228aa8810703cc51487570df6007c4fc811f155a020c03f8081015207cc5398aa914c6283c79a818b1515020e3b0811f155a00740118137010629cc0a3814915162ad432882608107007c4fc801d0ec2008c09b811f155a03cc51487570df61c847998aa90106277c0448e81063a2ad49df814514c629247c681b3211a283c10a816c8107047c55687550dd20d745538083011e1efc4dd4153878e054a0f9c079019626ea08fc757023e283c0798a290eaa1e7c39087890e22007c4fc801d0a7e14c42ec80cb156226ec23d833d143610fc21d865f1d4e452a08fc01f13f212b4255809b0d9200cc01889df20a626ea041c7610ebe007425484a7061e46ac09b802300ee020c4ef8a73041242dc7a38155156a298c54587271491046e00f89f909520bfc18182f715522ad45538095005a393c8b88a63151604e452440f38eae03c600f89f9095a12ac06780c71376283c018809b0d91007e00f80a481c70aec83b834b233e138c0799205037101367e68aa6803f007c551804d046e08ac4d48206803f01341178a9f03e6298c00f8aad042a12b425584a9094e0c0411e813f02762ad453982cd0ebe1d5c3948763023e06ac4ef820906222a9c07882e6809b007c5568a8b042a12b425481f314c604f408d872b0f4607d455a86e30e1e1c8c7a5823d15460c5c55880e31452031c0678a0f137601340ae815914e64f3c524404d842a12b425481f314c604f408d8729003e2ab4015899f00de013455440e3803a11ec1a680e314e601bc0ae87c6847b085425684a903e6298c08d87230e42007c55684ab094e08ce18082cc83e7007c55689a90956129c119823d04862a2c1038aa306020b343af879d03ea2ad40f99145035a0e8c05341f3803e2ab41198a8b094e12ac11e82431352081c5518301059a1d7c3ce81f5156a1c843b0801d1492050c0f98a29049e01bc011424f805a1eec55441f3803a033c55889bb0db207cc037802d155107d625484a70c82052c1848504829f053c7a140a9810201fc5548a73029e3cca00fc1f5003e2a2c4d4813d0152298a0fac215135212b425484a7076a2a8c0548a6302361c8c39087d320fa2a9a054c23d0486093a00fc9a9051d00764d4801d145202cc05880ab155a2a2c4fc81f5003a28a405589f901662ab400f84ab0952129c05490d3077a0ed45538765154500760638a0f003a005c25684ab019e2ac44dd8031014a27e4057809b05962ab200ec017003a12b4254821505422ab405780b513f22a2c063822b046608dc5078a6302361c8c7a589a9019e2ac44dd803122ce081c55142a1854227e400b84ad0956031c0678ab1141e26ec04d803105971b243729167056b0ed455142af819e26ea153c0c7141d0a8600f801d135212ac25480a720fa3a541de8aa705ce1da439482a114c608f412742a1895a12a408d829b842a0292146c84b109210d442a428b8c1a0a4432e428783c215fc2d385351ea21ac475282a909a243943f3831b1ec90a0e86582df00ae278c36241ff889a10e40ff85cb1ec109f63558e7504361664141427b810211f41838eb31ed909a6018807d05d909962bf840f092a079c2e1425f80ba4ac474f81e102d24a2a12bc665064a2b0a0dec1350379085e304829323ed0806306898105e6080410b42539eee110c42542458c221a040668b408483101c05287b4847f17f41fb84491ec108461ce8451043105be0b7821084430a64110423b8f16215a11cc5a30716143a112c43306460ddc72e421b8d561372109c50d0c5a23a2108c59f0d19080e1438202841f18b406f4191886a17f4134411593860642089c0b32039043e089810f06a1044e08981a10c7e085412e825304261fdc3f887b31c8e14ac9068edd09d621142f2820f10ae045491d83a30435043e422863f1096085412e825308723fe46dd87f70d821ecc29583f50bca11740874113908a18fc4258ff90fee1ecc29585e5074608444258ff90fee1ecc90684eb04a610e440e884d1f52213c31c81132551084631f884b1ff21fdc3d9920d09d61cec10a825d03f2094c3008613041e46fc07d8210841f18fc42588510d8e0ddc1c78db4822b212c31a8215087204541d1820e84271804109421b8c6a044e089820f8c02083c1fa852b0fca1b4c109cf7f1089083e0fc884b04260a341078844842718040fc902b0ced083e30e85731ff20c841b587f90fee1dbc3ba873f068a089404e83ed07de1104171836306ca168438f40998b220262102c03b08cd07fe735868883fb)) (q (ReplayFast.packedGroup 6 0x37ac1de8001019e37b45b6833d13661d744da402f8046374c0008407081237b401783d51bb6031c0678c5916da00c419e80830206459a017c00100a237bc6f680231ba60ef4000801d183a033c5b6833d0062026c20d914e80470ed4000811b003a008c6f78deb077a000460e80c718b205fc6f64023803a30746f580af077a00040018b6d004611ac2488de5060a0ff43c48f4b003e0142011c00316da37ac1de8001109616b40288313003a30740578abf013626cc37e8f4b007e37b45de8dff257d00860638000803f00c42488de5232a37b2001c0cf000332ec0398021077a000c6f280011ba60ed46f58f69015100060018de5004232ec0008073003a3074055801f1bd60f546f68ddb08fa0cdc15c804c800700841de8cbb000201cc024801d183a02ac04880031ba6007c0118deb081200ac09b86d10df6032c2c640038092000c682402386020bdc6f583d51bb500860248001197600bc6f583b51ba637b4010847d1bca0244011830305ee37c44fa8dda804700bc6f58049197637b4010847d1bca024418c802b026e0ed46e9800100e6007460e80ab00461d8402a8333235e0b246ed82b722c501560178deb197637b4010847d1bca0c64024800321d500860178deb1bda0ed46e98cbb00e6012400e8c1d0156036c06587110e2a3164390876700aa04dc010806d1bb61d3c6f280911e6101b60108137003a3074055830f235602140478091177a00246f28779066e073c1bf40559976007460e80ab00e6036c38786fb0092032c62c816d005e37ac1da8dd302d625dc025c06d1bb500be65d8ded08f600ba00fccbb00e6012400e8c1d01560b0c00f8d6f011e012c02a8da100fe05dc9788ddb1bca0f1c15c83ff1bd901fe6f88145027e34641f98d4280ab01240a1813d1a32350c0c790cc803f32ec03f804b028e007c6d0404b997603cc00e8c1d197602ac89b91a6803f012455f8149028204ec6f88d191a86451400f80ed017a43340d6805503e1012665d80031bda01246f5847b109501261da8dd3005e32ec6f6847d1bca2db419e80d5197601e400e8c1d015647b415f8bbc805f212c001c001003a307465d80ab08d601cc6f6804916da000c1da84891ba646046f240039bda32ec039846b0882007460e80ab1bd612941b4800323da31648c79255077a0f1c19e8ddb1f9a374a001c01d183a32ec0558abd00062ef4557802f01b61c447a591b500960c842d0833f02c615143bb83c306c5012665d807308d6007460e80ab1bda01246f284a5076a101c6e98337009a0adc15c8334809b0bfc164872122ed012665d807308d6007460e804d231e0122026c001091237ac048801d183a0ef41e38ddb1f9a0c346e98301197601cc235801d183a02ac84b8976800332ec6f780e1000101260658c588003212c65d8073003a30746f780ab01b61c3c38886fb1e9601341de83cb1bb6012489e809f18b200040658ded09462db48b389f31ba50126024804d077a37bc00e8c1d0796376c65d80ab00e6036c388806d12ee04dc8d583b51ba637b4251916b01222db2036c215003a30741da8dd3060637c473f91a103d9013600e8c1d197602ac03980db0e223d2c38786fb0092463c8838c590002032c6f68b6d22ce0202024c4a1003a134c6f58cbb1bde007460e80ab0092064c6f289b300da000462c80cb1bda2db450d80790e2204a46808f4b06660cf4184804d0096374c6f8915b012e25ea040c3b51ba5012604080a8803b012465d801d1bde03840538049003a4ab442540a981660c144bf4049809201460638c588093007405380b71d3237b400e8f1b1bdd00768a180e3003a01245b6807d00a23792024c0cf01c50076071811b01e20074054811918b2038c05383bd009102a608c8c59006200746d08147029602a46b78df1020e01146f240499bda37ac17d80491b4202d451886df0db24074374846b0b5a374c9408c8d012a438c3e3815912f500768c38d432386372414d801d177a038c55f82910212046e0678b6c821306ac38f854302fa1bd43928a071a323e6c08484c701d237c409f90808233031c071401d803a029a083c55f1ba500760718abf0522414c1458613082e09847cd801c81c7038c05340a99b42050c0548d1882071ba43aa91ae81c70f646f583e51bb632ec03980f31bd60bec1df8cba80e701e403980e316d903ce23d8dec81e347146ed40ad815a00ac6d081570039038e8298bbc81c311c46f640a99b4204f40a58d4320d637c2045cfcd1bb5020e55f807d00e2379401f8bbc803b34640a88d4302be37c401487cb001204dc06380cf18b22db44bd807b279a1ba438d91f11ba60ee400e8c1d076a187c6f5401d957e0ec400e404d85f60c046ed82bb1ba5007e11a84e0803b0a24052401b8c6a3ba2001c00315460ed4556804d0106000c551801f13f200744d484a91562006c4dd80a9145211ec03c808b1a0224fc06d8aa706120854387871302520aec55a80e30dc62934199915b14c60fec52481390c7e4c5c54540a9803626ec153804d003e27e425684ab013600c436586fd1365028e248803e80372ac4026801f13f2032c507801b019e28a200dc47b231e006c505408b85f61d6c045408381062ab400182b481072aa40418a29009a2ac4182801d08f203c43c3404d80062a8c00f804d13f1020e554847f0102) (ReplayFast.packedGroup 6 0x21347a98671210a0eb2038c573002a214c3388857116e16744258009108e11548e58043850a0152004c40708ae1ccc1d58009018e0294092849e802b4bb442a860d10ae19b400a884500e63f54021820704fe18b4423884f0a5a01c2039c59d07ea1044425836b03fd010e2fc82c3008601c6008884a80870c842b9836b08721784038401590ae19b46638f070afa0e1c2208467016e102c13f80c31e1a07dc41d816f103a05c42d38043002901c63028f8080df0a8c3a0406d909e2a5482d82211059019e0b0826e80b305940b3880f043e2072026d241105900f614c803c8057123424982c31f5a2154330838710a2110430682df01862134253860300b24c0432d8a610cba00ac30a862d0c6213ac42b8847014e213c0ef882d03fa013202cc2df0922124c3e580cf20ea0344324880f1f3625ea028c44108b2116c4248f77108d013e0b4819b0a960322015d1610cad004635e801100564b9a008c01100b20e341c58f4680570164008815b0822183435e809325ae09e2008c01100a200ac02c801108224bb435e81e911d2402415885c725563cb42f78491129a10a40ab80c701a2033c14082f1046243a48248b690fc237146b581a9177100ae02c80110822183435e8387010e25d413c85c700a60e2c036922505c1004602c82130822183497686bd070e07a423584a509420e341c590b104b201b48c6802b04f23a2480482b11e5a014c1708011009e169c0cf81c0809f4aac033804f019a10bc234404f826e43a4737804f01aa07bc82481b1055a371c6568dbf1b8602cc086406d8c1a15e489d802a80b31af47c38521129a01b435e8f870a3e0164973406d8d7a3e1c2dd92e7012625d2032c0c125c2002a02cd0010a4227ea02acfed0759014628f85212001013684487af1c8e1df410e86e080973df416f85831dd60d5c18d8cca80931ad4962404582ba294c98481eb2002017418b92f2807f0ef423584610a6a212401f8889086a011201fc04910920ef423584610a6a1674025803f125a0b8c1bd404b8b3a0b941bd404990920c941de846b08c214d422480491112012c01f82e513b6218c2be82f31c2a11e484a404b8b3a18841928449125a0b8c7dc930308f2424a024c849077a11ac2308535086a098c022d2cb0f321fec022803f125a3f345208fe51101011621a92cb0f321fec3cb877504c614944328fe5211e220201fc88710e2098c442403389d24664273402f853a09aa00dc613003500b6300820c804715ec05040218f4212fa00fc6670309007633284ec80370b741e8928c802f19ac13f86b11ea2089c07e401388b6006a004c40700c9000e18e8af680030004028801d183a026c00480130006374a009c01f003a30741da8deb2292022a001c001019e2db40188ded0012007460e809b0006379404a801f067a004c37486e50e0e02ec20d8def0922005c6f583190056020c056813722be027c02586dc802f000c6f280010922033c5b68ded067a025400f801d183a02bc8a483011bb60c34015808301b9004e19e80031bca007c00e8c1d22ce46d400b807b177a027c6b780131bd645241d98dda8027000c6f28001003a307418c8f35029e07b2004c0031bca000437e8f4b001237ac24b8319076a374c6f680cf16da00c402440098dfa1c2400e8c1d015e00245de80131ba60c04382878f0e42026c0018de500420c6c1868df11bb60f1c04487d309de1002010c6fd0e12007460e80af00122ef40098dd30602008c38080010006379404a802b004204dc720402380063794000801d183a11ac24887371bdd008600080830235004e00e8c1d0136000c6f28001157e0c4c0678b6d006237b405d841b014637ba004c001001201c408d40098066007460e80af0e021bdc37e809b0002000c6f28095226a06840048d6f008a37c489f8d1902aa00ac189830d1ba6376c15c808903b61b2c26a8d4301d204c2004c01d183a02bc37b80010006379404a8fcb1a8600b46f883090292446408d4003803e000400e8c1d00423164001806f0126021c0468009177a2db40118deb015e0c141ae8ddb1f9a374c00986fd0e023d2c37b911922aa072c89a4013803e008462c800300de00040498009010e2ef40118deb004e0d746ed82eb0026007460e80af004a026c04f8215005e44d47e581a1025e350a017c001000602345b6801f004231640438bbd06ba376c7e68dd3030601643794023804231640008003010e02340c18b6d177a007c1da8dd306ba40fc6ed82b722f1000e0178bbd00060d7c6f740039bda00bc5de8077004231640198023003a30741da8dd3007e000c5b6916720aa048a01fc4190002008c246801f08c100be011802f000212343a3402f9bda007460e802118b2026c0008def0836033c1348b6c804737ac182801d183a02bc0108c5906d237b42d6800316da0cec03e91910dd21bbc52686dd0efe04dc1bf802b07fa10141e385031bb60c446f8401f8002031c0118dd3005e37ac180801d183a316400f8def0e6e00bc6f5801f1bde11b46f6401f98b2008c6e9802f1bd60c0400e8c1d015e0ef4000803f08d60ff4001878916da3d2c00f403f803a307462c809b005e008c6e983bd000200fc6ed80cf16da00c46f68deb0602007460e89b3143e1bf42d68f4b061a01260419166807f316400e802f0046374c15c8c1d0136))) (q (q (ReplayFast.packedGroup 6 0x213c42685db0532416c4f680511089007e006883b000600243f8800b0fee1cfc3fc87bd10aa15a4009845b052e02741718121109e416c14c90110446013440e400d88d6000c00487f1001621540008849001a211421b8051003e0ef40098173109e0634052401f8002212442a8845086e00243fc87bd0fee211c23a818700d9003600180090fe2002c3fb873b0ff2274431f82b3101e11cc26f884d0c260b7c72c8f910b06431c07d80a704c200b40df882c801321542fe856900022124990931d0ce621141468005875a0acc2394003801a002442980031096001442b86170b221804968880f0ada184400088490f5e1f3c3f184df109a279c41d825121ba07ec14c823b003e213c7908e3f025a05d47949282803f185c300856d09e6084491a92532572190c0e981d104a9003600488530006212c002800b90ae185c00088491c8e4c0a002d2d1101e15b400088490d5e4b24770884d0526129c26f883b0f5e059412b40038012214c968880f0ada184400088490016211419187a508660ddc4238fbf0586000c1a088570eda00143c884411ff600e2005c5af001211ac968880f0c22432c9038105050a20ec0fd800b109a40c4030400b88d6214c000884905be3df40258fbf077613ac2228731108e17941cd861b15f2007a004d2d1101e000442480092196481c7d6821701861aac142884b1076215c0fd845301ae14f440e882d0c62002c40193250e96213484882df1cb23df428e81cd053203fa005c5870c2219a49758f17108e213c1d18a0d048e16ac765817503710026968880f000221240048847073a002c425806312a21ae40ec884d050a20ec01b81fb00c2213c275862d0a25002e004884700022124422832325a2203c2b6861108660ddc7c287970f321dbc404834125d60b0c42b805304361aac0da896d05263de4275803c80132114968880f0ada1844334800110920e8c7df862f05860024425800310ae086c35581bd036a25b41498f7903ca2bfa004c9510d72010406892ac80070c8c219837724d203da000c0010012002c00180cd0435000e00188510002002c09a800d10aa15a4425862b038607dc00480b70182031c066883b075a181436b827500b20e3a006c4590d660452005c001000621442c9800b24ee21141b680230c261844818885500860032011c3a9065e11741d59275074a19b4123800504821b1a005c009000621440008847000e002c22c92a300463f5406080cd075a0312011c3a50002000c428800b1fbe21141b692a310aa00242c98613206203041d6800c8017000c428884710a6002442581a3109a3e64422823f23062152004c00310a200041d2866d22de462c783844108b2117418f8349108a0b1c4258847000e002442985e5047e13647118855109e1a4430882bd035a03d407740098002000c428916f08ba001c423845910963c1c163884523160d2413e829503a9000e00083a50006116422e800910760094306862b09963d44358884d0532002c8c58f07161e0cbc19682ab050e06dc407400b80020094001800b005e2112005c003084e02dc000802310aa0094265884d0c0615bc253862b038607dc7a88299001220ec22c884b0cc216943368321087203ac407857f0416002c40e81610b421ffc138402f817e18ac0e1845d0b4a15f41008064804b002441d80010006117442384591096008c42a8853047e2114783805f00b202dc426856f01b10026000800308ba211c22c884b004621540048f5110a608fc842884480130e947e7800300021a74152882d08b2008c42a8329084e043c782885304e6070a001c001004621541d28535198e1e4c2158853108a0cbc0048847047e212c77a86b50c6e1eac08a840f26221ad42b0854d0616078c01292ab00d2000c1674009998e2114000853510a6008c42a85a5001242cc42582990872043c416924100dd0056938884e80030054033885510a2000442586c3005e42140858844805f000400a885110960dc44f780670d8621542b488570b220eb4302800d0896472c27588471382214a000c01510a2019c42a856910ae01c403980b7000210441628fed1076032c05f80550ba200bc30281fb01b220744168fc702ca092c14c880f2506013c16981dc8003005403386bf00aa0002039c071002a214442b916f23163c1c3998f0508821554422884706da3b1499a8807109e037c316863b04a101c600a885100ce21542b488570b220a14066916f23163c1c39984410aaa211442391cb06da3b144299335100e083c427406780ce01c435c824480e305e403880b7019a183c96780f880e308148b7406780ce211478380cd240d019e00a885110ae214c30b817904a220ec30885910cc615ac1b6832125a2203c86e81650476062442685811ef21b14755844108ae02644238e91197a213a00ac07110aa15ec7228285002a4824425861110ae214c30b83a50cda27bc97188030e9601cc0ca80b702f220ec128826d141a20742d381fb242a019c005407380e6211403888552412212c4f788570b3a005442992e3100e1dd485382e306d60e944238467266a0eac3c9842b109e437c2aa817902560942039c07110aa18449048015074a19b46638f070652421428a80bf04a20b54123846680e30054038884510a6215c663844125c6200c36983a50bfa185c40287b31fae) (ReplayFast.packedGroup 6 0x1c0008849070e214c7f388471f2221342b78e5e8013002442a800b109a15bc003800310a20004146801110a6185c2fe8849086e21142ce8453260642ec403828508e62744260400b800221240048855086e21141468007000621447be908b1f2213ac4278a51108d00260038687000621440008849241218449768f0325a2212c2298853050a0a4c40784330c2e20ec0b28601108a07ec981880510061d2c137841d04320b04427908b1099001e42b800310a2001c0cc8854800f000c42880010ce2001c4248847089e11d4004838710a6169435a90bd009200142be8a53008a078c00d87d50a1608e442685b1101e3f6442740098002001c423800310a2212c08b800910a5001e302800110920c94338800310a23bc4425828d088a001c4228ecf0ae60dac2e7932121721e9c3fc87f107420e7c242876f0f2202cc1a291d723ba108c03c8e9700621c3c38887071e961c8405c8c8d137e0b32003c0050006214400386b11382005c12d865c800f001c000867100062144778828d109619ac005800d105a16c412e81f91b4a049c407800f00ba16dc12f81e105b206ba006c001109211141928665029a21347f287f90fe21e4421180b7001a20ec0079021101e200440e400d8ff221342b784a7000621440008849137e2844407825f1039002e0008671051a0a648d2800b054a1f543a0400b8b6209746dd40078002212400188511de2212c2228671051a18d429a927b000e16c42a34007853219c4001800710a10026000800b1091001e15182a90e810016001885100022124004800d10964824203841110aa211c42985fd0026215c35a8005000e4ba44224013801a212c20388470002212400188512412215420888530bfa4b94422861b07ea1674762837b100a200c17287b30da6213c27b85a3211613ac42690bd1ea60994239400d80022124235800d10ae114c0098855051a098c232884708160fc2009c00d10ae000c428801325da214c30b92070002212422983f525a20a4c407883b04a21804101881d1036201c40289d10f66190c2758f7d049a2134933884e80270004424800d10ae0fd40018851108a10cc00986b71166214a009c003239e2142006c00310a20664006400b801613ac0c8400d80262134006885507ea000c428800110923b3c42283890acd004e0068369000211ac146885507ea21247f287fb0daa1114240400d90aa00044248013109a15bc301800d1446211a006c00110922154009884d1fca1fc43c8856f001a13ac235828d07ea102c42983390baa065a009c00d09d60004235828d10aa00241fa800310a2132c2848853109e186419c85730aea0f44422880f00b6079c0d7400d80062144006884d0c2615e40e2400d90aa0034423840b10a617f4000846b051a0fd4424856f1fca1fdc3fd87b30daa111485c8483090217544f2836f067213fc7fe400d90aa000c4288001001600fc429400b88d60004424819104a621147be884d1fca13bc3fb884f0f06410c9384009800621440008849004e10242078319063a104c00d88471096214c42680091f8a2b14427885509de0642004c41310a6000c4288027003621342ff840f109600044248409108e110c0738315063a0c64014885708c6172442a92d1101e069408881011a4e34446908d2b18ee10cc058827a800f000c42885a50002212496290bd03ce078c0ae880f103a07ac2ba8163011e00642d0884d094e0072002c00310a2169420788550002212421b8845258a0e1485e81e703c605740f5805b0d2d000e00183f500022124002884b088a001c423840b10a6002442a828d0fe500260028003000e211c023840b10960dc40008849088a164c1fa9207108a15ac2198a7d090240c411287a8800f00144258371000221242228593064a000c1fa85af0cca0ef41ce800710ae1d241318621090e4bbc0728807100a215421987750f06211414f83cf0506135c28b884c800b000c000884900ae101c2088847000e214c30d885700123ad498140038002212400188550ad2003400987f1000a002c42b82f100d6211472b9087101e0acc41d400b80261f3c006800b10a6000c42a856920121acc2758593037616cc4228369094a1274067835305b600aa002c0130fe2000c42a898500261fc4006800b10a6183400188550002212421b8fbf108a0b7c42680051ea5004e006800b10a6000c42a8569000221243c88e47002610dc4228015108e3e444268325094e095c00f88572606114c76f85d50c4610944168267045220ea00fd00914c21acc22d8e5a802b000c0058853001a004c000884910aa10dc42286050c1a13943be8e470cca0ef41ce929910ae40243158a610d6613ac3ef884f0b523dec7928033109a08b425390b51059004e3c880011092004c96588468027003400588530c1a000c42a8569000221241d18e5f10ae19ac53086b30026116c90c82890d4a05ec155400d8016000c42a80011092212c146800d0ff21fc43fd87750f821e4436a8569064a164c22281c906e2071c965836706c61204242814900ea0bf4089400d80020a344c288548017000c42a800100121fe43f887c100160034425828d0bfa000442484c3039214cc17184eb00290036006883b000600243f8800b1cda1fdc39d88550bfa00044248665075a07ec00f8847073a186c89180210dc2)) (q (ReplayFast.packedGroup 2 0xd41cd839d108e034406980cd007618f4676837d1c6209dc1f680b300f20fe42de85b90512092477f400d800e0004424800b10961a1c001885110aa003c360800d211e21342b7898c801f001c00088490016114c004868725a5002e005800310a24824006c855000e00040ce400b8006214490488550012) (ReplayFast.packedGroup 1 0x9000e1a1c002800310a20004424800b1096114c00686690c2215ec8e792d11c8a1adc14988530c0220ec128861703f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27661 : (runProg 6 (evenMask 217) (s27661,get4 s27661 0) p27661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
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
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h74 h78 h79 h96 h103 h106 h110
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4069 u15 15) u32 32) u79 79) u96 96)
  have u66 := (R (R (R (R Z4070 u15 15) u32 32) u79 79) u96 96)
  have u3 := (R (R (R (R Z4071 u15 15) u32 32) u79 79) u96 96)
  have u67 := (R (R (R (R Z4072 u15 15) u32 32) u79 79) u96 96)
  have u26 := (R (R (R (R (R Z4939 u15 15) u32 32) u79 79) u90 90) u96 96)
  have u39 := (R (R (R (R (R Z4980 u15 15) u32 32) u79 79) u96 96) u103 103)
  have good : Claims4 f s27661 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1276 121),Z6210,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2266 u42 42),Z7238,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 (R u26 Z2950 26) 57),Z7806,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z5046 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1498,Z6486,Z1498,Z1498⟩,⟨(R Z2475 u64 64),Z7415,(R Z2475 u64 64),(R Z2475 u64 64)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u26 Z882 26),(R (R Z5519 u32 32) u96 96),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u4 Z1833 4),(R Z6688 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,Z7509,Z2683,Z2683⟩,Z3427⟩,⟨⟨Z1088,Z5802,Z1088,Z1088⟩,⟨Z2067,(R Z6873 u64 64),Z2067,Z2067⟩,⟨(R u117 Z2784 117),(R Z7672 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4928 u15 15) u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1363,Z6294,Z1363,Z1363⟩,⟨Z2316,Z7266,Z2316,Z2316⟩,⟨(R u57 Z3011 57),Z7835,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5124 u32 32) u96 96),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1571,Z6534,Z1571,Z1571⟩,⟨(R Z2503 u110 110),Z7436,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3258⟩,⟨⟨Z948,(R (R Z5625 u32 32) u96 96),Z948,Z948⟩,⟨(R u53 (R u39 Z1874 39) 53),Z6758,(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨Z2710,Z7554,Z2710,Z2710⟩,Z3498⟩,⟨⟨Z1129,Z5843,Z1129,Z1129⟩,⟨(R u57 Z2102 57),Z6944,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 (R u39 Z2822 39) 53),(R Z7696 u64 64),(R u53 (R u39 Z2822 39) 53),(R u53 (R u39 Z2822 39) 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4975 u15 15) u79 79),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1386,(R Z6348 u64 64),Z1386,Z1386⟩,⟨Z2401,Z7312,Z2401,Z2401⟩,Z3072⟩,⟨⟨(R u78 Z635 78),(R (R Z5239 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1706,Z6574,Z1706,Z1706⟩,⟨Z2585,Z7455,Z2585,Z2585⟩,(R Z3313 u96 96)⟩,⟨⟨(R u4 Z982 4),(R (R Z5643 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1945,Z6803,Z1945,Z1945⟩,⟨(R u53 Z2732 53),(R Z7593 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3582⟩,⟨⟨Z1178,Z5998,Z1178,Z1178⟩,⟨Z2193,(R Z7012 u110 110),Z2193,Z2193⟩,⟨Z2907,Z7735,Z2907,Z2907⟩,Z3799⟩⟩,⟨⟨⟨Z281,(R (R Z4999 u15 15) u79 79),Z281,Z281⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6406,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7386,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5440 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1761 u66 66),(R Z6638 u110 110),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2648,Z7477,Z2648,Z2648⟩,Z3357⟩,⟨⟨Z1023,Z5691,Z1023,Z1023⟩,⟨(R u39 Z1995 39),Z6833,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u117 Z2751 117),(R Z7642 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3641⟩,⟨⟨Z1212,Z6070,Z1212,Z1212⟩,⟨Z2228,Z7196,Z2228,Z2228⟩,⟨(R u121 Z2931 121),Z7756,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z1299 26),Z6226,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u106 Z2270 106),(R Z7244 u110 110),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2973 121),(R (R Z7814 u64 64) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z5056 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u26 Z1507 26),(R Z6492 u64 64),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2485,Z7423,Z2485,Z2485⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z5564,(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,⟨(R u4 Z1838 4),(R (R Z6700 u64 64) u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,Z7513,Z2693,Z2693⟩,Z3443⟩,⟨⟨Z1099,Z5808,Z1099,Z1099⟩,⟨Z2072,(R Z6882 u64 64),Z2072,Z2072⟩,⟨(R u117 Z2788 117),Z7676,(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4933 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1369,Z6309,Z1369,Z1369⟩,⟨(R Z2342 u110 110),(R Z7279 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u57 Z3015 57),(R (R Z7839 u64 64) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5131,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1597,Z6545,Z1597,Z1597⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7442,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3263⟩,⟨⟨Z956,(R (R Z5630 u32 32) u96 96),Z956,Z956⟩,⟨(R u117 Z1905 117),Z6779,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2716,(R Z7562 u110 110),Z2716,Z2716⟩,Z3505⟩,⟨⟨Z1137,Z5914,Z1137,Z1137⟩,⟨(R u121 Z2121 121),Z6965,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2843 117),(R Z7708 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3761⟩⟩,⟨⟨⟨Z228,(R (R (R (R Z4983 u15 15) u32 32) u79 79) u96 96),Z228,Z228⟩,⟨Z1390,Z6361,Z1390,Z1390⟩,⟨(R u39 Z2406 39),Z7337,(R u39 Z2406 39),(R u39 Z2406 39)⟩,Z3084⟩,⟨⟨(R u78 Z680 78),(R (R Z5245 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1734 u2 2) u42 42),Z6590,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨Z2602,Z7459,Z2602,Z2602⟩,Z3317⟩,⟨⟨(R u4 Z989 4),(R (R Z5648 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1954,Z6816,Z1954,Z1954⟩,⟨(R u117 Z2738 117),(R Z7608 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3589⟩,⟨⟨Z1182,(R Z6014 u110 110),Z1182,Z1182⟩,⟨Z2204,Z7025,Z2204,Z2204⟩,⟨Z2911,(R Z7740 u64 64),Z2911,Z2911⟩,Z3806⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),(R (R Z5022 u15 15) u79 79),(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,⟨Z1469,Z6430,Z1469,Z1469⟩,⟨(R (R Z2453 u79 79) u103 103),Z7399,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z811,Z5475,Z811,Z811⟩,⟨Z1805,(R Z6652 u64 64),Z1805,Z1805⟩,⟨Z2665,Z7481,Z2665,Z2665⟩,Z3375⟩,⟨⟨(R u117 Z1053 117),Z5696,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2030,Z6845,Z2030,Z2030⟩,⟨(R u53 Z2755 53),Z7646,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3649⟩,⟨⟨Z1224,(R Z6086 u110 110),Z1224,Z1224⟩,⟨Z2236,(R Z7201 u64 64),Z2236,Z2236⟩,⟨(R u121 Z2935 121),Z7760,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4909 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 (R Z1312 u10 10) 26),Z6254,(R u26 (R Z1312 u10 10) 26),(R u26 (R Z1312 u10 10) 26)⟩,⟨(R u106 Z2280 106),Z7250,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7822 u64 64),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z5102 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1535,Z6506,Z1535,Z1535⟩,⟨Z2489,Z7427,Z2489,Z2489⟩,Z3243⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R (R Z5593 u32 32) u96 96),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,⟨(R u68 Z1854 68),(R Z6710 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2699,Z7519,Z2699,Z2699⟩,Z3470⟩,⟨⟨Z1116,Z5819,Z1116,Z1116⟩,⟨(R Z2078 u103 103),Z6907,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2808 53),(R Z7681 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4957 u15 15) u79 79),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1374,Z6318,Z1374,Z1374⟩,⟨Z2347,(R Z7286 u64 64),Z2347,Z2347⟩,⟨(R u121 Z3029 121),(R Z7843 u110 110),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z563 4),Z5170,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6553 u110 110),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7447,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3295⟩,⟨⟨(R Z966 u67 67),(R (R Z5635 u32 32) u96 96),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z1919 u103 103),Z6784,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2722 53),Z7572,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3534⟩,⟨⟨Z1160,Z5970,Z1160,Z1160⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6981 u64 64),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z2878,Z7720,Z2878,Z2878⟩,Z3776⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),(R (R (R (R Z4987 u15 15) u32 32) u79 79) u96 96),(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨Z1394,Z6370,Z1394,Z1394⟩,⟨Z2413,Z7347,Z2413,Z2413⟩,Z3098⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R (R Z5418 u32 32) u96 96),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R (R Z1738 u2 2) u42 42),Z6610,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,⟨Z2610,(R Z7464 u110 110),Z2610,Z2610⟩,Z3327⟩,⟨⟨(R u68 Z1004 68),Z5675,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1971 u110 110),Z6823,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2742 117),(R Z7622 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3596⟩,⟨⟨Z1195,(R Z6028 u64 64),Z1195,Z1195⟩,⟨Z2216,(R Z7036 u64 64),Z2216,Z2216⟩,⟨(R u57 Z2918 57),Z7746,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5031 u15 15) u79 79),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1473,Z6450,Z1473,Z1473⟩,⟨Z2458,Z7404,Z2458,Z2458⟩,Z3158⟩,⟨⟨(R u65 Z845 65),(R (R Z5509 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6666,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2670,(R (R Z7485 u64 64) u110 110),Z2670,Z2670⟩,Z3382⟩,⟨⟨(R u117 Z1062 117),Z5789,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u39 Z2038 39),Z6854,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u53 Z2760 53),(R Z7659 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3680⟩,⟨⟨(R Z1232 u96 96),Z6174,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2240,(R Z7211 u110 110),Z2240,Z2240⟩,⟨(R u121 Z2939 121),(R Z7768 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z4916 u15 15) u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1347,(R Z6278 u110 110),Z1347,Z1347⟩,⟨Z2295,Z7254,Z2295,Z2295⟩,⟨(R u57 Z3001 57),(R Z7831 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z384,(R (R Z5119 u32 32) u96 96),Z384,Z384⟩,⟨Z1553,Z6522,Z1553,Z1553⟩,⟨Z2499,Z7432,Z2499,Z2499⟩,Z3247⟩,⟨⟨(R Z940 u3 3),(R (R Z5617 u32 32) u96 96),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u68 Z1862 68),(R Z6730 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2705,(R Z7530 u64 64),Z2705,Z2705⟩,Z3489⟩,⟨⟨Z1125,Z5838,Z1125,Z1125⟩,⟨Z2082,Z6936,Z2082,Z2082⟩,⟨(R u53 (R u39 Z2818 39) 53),(R Z7686 u64 64),(R u53 (R u39 Z2818 39) 53),(R u53 (R u39 Z2818 39) 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4963 u15 15) u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1378,(R Z6334 u110 110),Z1378,Z1378⟩,⟨Z2362,Z7298,Z2362,Z2362⟩,⟨(R u121 Z3039 121),(R (R Z7850 u64 64) u110 110),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5191,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),(R Z6565 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z7451,Z2576,Z2576⟩,Z3302⟩,⟨⟨(R u4 Z973 4),(R (R Z5639 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1937,(R Z6789 u110 110),Z1937,Z1937⟩,⟨(R u53 Z2727 53),Z7586,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3563⟩,⟨⟨Z1166,Z5986,Z1166,Z1166⟩,⟨(R u106 (R u74 Z2182 74) 106),Z6998,(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨Z2902,(R Z7728 u110 110),Z2902,Z2902⟩,Z3786⟩⟩,⟨⟨⟨Z264,(R (R Z4994 u15 15) u79 79),Z264,Z264⟩,⟨Z1429,(R Z6386 u110 110),Z1429,Z1429⟩,⟨Z2430,(R Z7361 u64 64),Z2430,Z2430⟩,Z3102⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5436 u32 32) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u106 Z1746 106),(R Z6626 u64 64),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2634,Z7472,Z2634,Z2634⟩,Z3351⟩,⟨⟨(R u68 Z1012 68),Z5683,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1976 u110 110),(R Z6828 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2747 117),Z7637,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3633⟩,⟨⟨(R Z1207 u32 32),Z6050,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2222,Z7192,Z2222,Z2222⟩,⟨(R u57 Z2926 57),Z7751,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5036 u15 15) u79 79),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1487,Z6466,Z1487,Z1487⟩,⟨Z2465,Z7409,Z2465,Z2465⟩,Z3183⟩,⟨⟨Z859,(R (R Z5515 u32 32) u96 96),Z859,Z859⟩,⟨(R u4 Z1825 4),Z6677,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,Z7495,Z2677,Z2677⟩,Z3388⟩,⟨⟨(R u117 Z1069 117),Z5796,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2046,Z6860,Z2046,Z2046⟩,⟨(R u117 Z2780 117),Z7665,(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3690⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),Z6193,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2259,Z7230,Z2259,Z2259⟩,⟨(R u121 Z2944 121),(R Z7783 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 Z1279 121),Z6214,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2267,Z7240,Z2267,Z2267⟩,⟨(R u57 Z2951 57),(R Z7807 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z5047 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1499,(R Z6489 u64 64),Z1499,Z1499⟩,⟨(R Z2477 u64 64),Z7417,(R Z2477 u64 64),(R Z2477 u64 64)⟩,(R Z3208 u110 110)⟩,⟨⟨(R Z887 u2 2),(R (R Z5520 u32 32) u96 96),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u4 Z1834 4),(R Z6690 u110 110),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,Z7510,Z2684,Z2684⟩,Z3428⟩,⟨⟨Z1090,Z5804,Z1090,Z1090⟩,⟨Z2068,(R Z6874 u110 110),Z2068,Z2068⟩,⟨(R u117 Z2785 117),Z7673,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z4929 u15 15) u79 79),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1364,Z6298,Z1364,Z1364⟩,⟨Z2319,(R Z7268 u110 110),Z2319,Z2319⟩,⟨(R u57 Z3012 57),(R Z7836 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z5125 u32 32) u96 96),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨Z1590,Z6537,Z1590,Z1590⟩,⟨(R Z2504 u110 110),Z7438,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3259⟩,⟨⟨Z950,(R (R Z5626 u32 32) u96 96),Z950,Z950⟩,⟨(R u53 Z1879 53),(R Z6760 u110 110),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2713,Z7555,Z2713,Z2713⟩,Z3500⟩,⟨⟨Z1132,Z5848,Z1132,Z1132⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6951,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2833 117),Z7699,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4976 u15 15) u79 79),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1387,Z6350,Z1387,Z1387⟩,⟨Z2402,Z7314,Z2402,Z2402⟩,(R Z3073 u64 64)⟩,⟨⟨Z645,(R (R Z5240 u32 32) u96 96),Z645,Z645⟩,⟨Z1712,Z6577,Z1712,Z1712⟩,⟨Z2598,Z7456,Z2598,Z2598⟩,(R Z3314 u96 96)⟩,⟨⟨(R u4 Z984 4),(R (R Z5644 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1947,Z6804,Z1947,Z1947⟩,⟨(R u53 Z2735 53),(R Z7596 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3583⟩,⟨⟨Z1179,Z6002,Z1179,Z1179⟩,⟨Z2194,Z7014,Z2194,Z2194⟩,⟨Z2908,Z7736,Z2908,Z2908⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),(R (R Z5000 u15 15) u79 79),(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1447,Z6409,Z1447,Z1447⟩,⟨(R Z2450 u79 79),(R Z7387 u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5441 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1765,Z6642,Z1765,Z1765⟩,⟨Z2649,(R Z7478 u64 64),Z2649,Z2649⟩,Z3359⟩,⟨⟨(R u53 Z1027 53),Z5693,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u39 Z1998 39),(R Z6835 u110 110),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u117 Z2752 117),Z7643,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3642⟩,⟨⟨Z1215,Z6074,Z1215,Z1215⟩,⟨Z2232,(R Z7198 u110 110),Z2232,Z2232⟩,⟨(R u121 Z2932 121),Z7757,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z1301 26),Z6234,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u106 Z2271 106),Z7246,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2974 121),(R Z7817 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z5060 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1509,Z6493,Z1509,Z1509⟩,⟨Z2486,Z7424,Z2486,Z2486⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z913 u66 66),(R (R Z5590 u32 32) u96 96),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u68 Z1848 68),Z6702,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2694,Z7514,Z2694,Z2694⟩,Z3445⟩,⟨⟨Z1107,Z5811,Z1107,Z1107⟩,⟨Z2073,(R Z6883 u64 64),Z2073,Z2073⟩,⟨(R u117 Z2789 117),(R Z7677 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3727⟩⟩,⟨⟨⟨(R (R u68 (R (R Z174 u66 66) u67 67) 68) u76 76),(R (R Z4952 u15 15) u79 79),(R (R u68 (R (R Z174 u66 66) u67 67) 68) u76 76),(R (R u68 (R (R Z174 u66 66) u67 67) 68) u76 76)⟩,⟨Z1370,Z6310,Z1370,Z1370⟩,⟨(R Z2344 u110 110),Z7280,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 Z3026 121),Z7840,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z551 4),Z5135,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6546,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7443 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3291⟩,⟨⟨Z958,(R (R Z5632 u32 32) u96 96),Z958,Z958⟩,⟨(R u117 Z1907 117),Z6780,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2717,Z7564,Z2717,Z2717⟩,Z3506⟩,⟨⟨Z1146,Z5954,Z1146,Z1146⟩,⟨(R u121 Z2126 121),Z6971,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2845 117),Z7710,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R (R (R Z4984 u15 15) u32 32) u79 79) u96 96),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1391,Z6362,Z1391,Z1391⟩,⟨Z2407,Z7341,Z2407,Z2407⟩,Z3095⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R (R Z5246 u32 32) u96 96),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R Z1735 u2 2),(R Z6600 u64 64),(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2607,(R Z7460 u64 64),Z2607,Z2607⟩,Z3319⟩,⟨⟨(R u4 Z990 4),(R (R Z5651 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1962,Z6818,Z1962,Z1962⟩,⟨(R u117 Z2739 117),(R Z7619 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3591⟩,⟨⟨Z1183,Z6018,Z1183,Z1183⟩,⟨Z2207,(R Z7026 u64 64),Z2207,Z2207⟩,⟨(R u57 Z2914 57),Z7742,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3808⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u103 103),(R (R Z5023 u15 15) u79 79),(R (R (R Z332 u67 67) u79 79) u103 103),(R (R (R Z332 u67 67) u79 79) u103 103)⟩,⟨Z1470,(R Z6434 u110 110),Z1470,Z1470⟩,⟨Z2454,Z7400,Z2454,Z2454⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u1 Z814 1),Z5492,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6654,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2666,(R Z7482 u64 64),Z2666,Z2666⟩,Z3376⟩,⟨⟨(R u117 Z1056 117),Z5698,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u39 Z2032 39),Z6846,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u53 Z2756 53),Z7649,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3651⟩,⟨⟨(R Z1229 u96 96),Z6094,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2237,Z7204,Z2237,Z2237⟩,⟨(R u121 Z2936 121),(R Z7762 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4912 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 (R Z1313 u10 10) 26),Z6262,(R u26 (R Z1313 u10 10) 26),(R u26 (R Z1313 u10 10) 26)⟩,⟨(R u106 Z2282 106),Z7251,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7826 u64 64),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z5114,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u78 Z1536 78),Z6510,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2490,Z7428,Z2490,Z2490⟩,Z3244⟩,⟨⟨Z917,(R (R Z5594 u32 32) u96 96),Z917,Z917⟩,⟨(R u68 Z1857 68),Z6716,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2701,Z7520,Z2701,Z2701⟩,Z3471⟩,⟨⟨Z1120,Z5822,Z1120,Z1120⟩,⟨(R Z2079 u103 103),Z6932,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 (R u39 Z2809 39) 53),(R Z7682 u110 110),(R u53 (R u39 Z2809 39) 53),(R u53 (R u39 Z2809 39) 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4959 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1375,Z6322,Z1375,Z1375⟩,⟨Z2350,(R Z7288 u110 110),Z2350,Z2350⟩,⟨(R u121 Z3036 121),(R Z7844 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z564 4),Z5174,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6554 u110 110),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7448,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3296⟩,⟨⟨(R Z967 u67 67),(R (R Z5636 u32 32) u96 96),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1924,Z6785,Z1924,Z1924⟩,⟨(R u53 Z2724 53),Z7576,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3546⟩,⟨⟨Z1161,Z5974,Z1161,Z1161⟩,⟨(R u106 Z2176 106),Z6990,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2880 u64 64),Z7721,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R (R (R (R Z4988 u15 15) u32 32) u79 79) u96 96),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u26 Z1398 26),Z6374,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u39 Z2415 39),Z7354,(R u39 Z2415 39),(R u39 Z2415 39)⟩,Z3099⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R Z5431 u32 32) u96 96),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R u106 Z1740 106),(R Z6614 u110 110),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2611,Z7465,Z2611,Z2611⟩,Z3331⟩,⟨⟨(R u68 Z1006 68),Z5676,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1972 u110 110),(R Z6825 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2743 117),Z7633,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3613⟩,⟨⟨Z1198,Z6034,Z1198,Z1198⟩,⟨Z2219,Z7188,Z2219,Z2219⟩,⟨(R u57 Z2920 57),(R Z7747 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5032 u15 15) u79 79),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1474,Z6453,Z1474,Z1474⟩,⟨Z2459,Z7405,Z2459,Z2459⟩,(R Z3179 u64 64)⟩,⟨⟨(R u65 Z849 65),(R (R Z5512 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6670 u64 64),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2671,(R Z7487 u64 64),Z2671,Z2671⟩,Z3384⟩,⟨⟨(R u117 Z1064 117),Z5792,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u39 Z2040 39),Z6856,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u53 Z2761 53),Z7660,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3683⟩,⟨⟨(R Z1233 u96 96),Z6178,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2241,Z7213,Z2241,Z2241⟩,⟨(R u121 Z2940 121),Z7770,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z4919 u15 15) u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1349,Z6286,Z1349,Z1349⟩,⟨Z2299,Z7255,Z2299,Z2299⟩,⟨(R u57 Z3002 57),(R Z7832 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5120 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1564,Z6526,Z1564,Z1564⟩,⟨Z2500,(R Z7433 u64 64),Z2500,Z2500⟩,Z3254⟩,⟨⟨(R Z941 u3 3),(R (R Z5618 u32 32) u96 96),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u68 Z1863 68),Z6749,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2706,Z7540,Z2706,Z2706⟩,Z3491⟩,⟨⟨Z1126,Z5839,Z1126,Z1126⟩,⟨Z2083,Z6937,Z2083,Z2083⟩,⟨(R u53 Z2819 53),(R Z7687 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R (R Z4966 u15 15) u32 32) u79 79) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1379,Z6338,Z1379,Z1379⟩,⟨(R (R Z2370 u14 14) u42 42),Z7299,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u121 Z3040 121),(R (R Z7851 u64 64) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5209 u32 32) u96 96),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),(R Z6566 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2577,(R Z7452 u64 64),Z2577,Z2577⟩,Z3304⟩,⟨⟨(R u4 Z976 4),(R (R Z5640 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1939,Z6791,Z1939,Z1939⟩,⟨(R u53 Z2728 53),(R Z7587 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3566⟩,⟨⟨Z1172,Z5989,Z1172,Z1172⟩,⟨(R (R u106 Z2183 106) u110 110),Z6999,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z2904,(R (R Z7729 u64 64) u110 110),Z2904,Z2904⟩,Z3787⟩⟩,⟨⟨⟨(R u78 Z269 78),(R (R Z4995 u15 15) u79 79),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6390,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2433,Z7371,Z2433,Z2433⟩,Z3103⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5437 u32 32) u96 96),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u106 Z1749 106),(R Z6628 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2635,Z7474,Z2635,Z2635⟩,Z3352⟩,⟨⟨(R u68 Z1013 68),Z5687,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u39 Z1982 39),Z6830,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u117 Z2748 117),(R Z7639 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3635⟩,⟨⟨(R Z1208 u32 32),Z6054,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2224,Z7193,Z2224,Z2224⟩,⟨(R u57 Z2927 57),(R Z7753 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5037 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1495,Z6470,Z1495,Z1495⟩,⟨Z2467,Z7412,Z2467,Z2467⟩,Z3199⟩,⟨⟨Z864,(R (R Z5516 u32 32) u96 96),Z864,Z864⟩,⟨(R u4 Z1827 4),Z6678,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,Z7501,Z2678,Z2678⟩,Z3422⟩,⟨⟨Z1070,Z5797,Z1070,Z1070⟩,⟨Z2047,Z6861,Z2047,Z2047⟩,⟨(R u117 Z2781 117),(R Z7666 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3691⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),Z6194,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2263 u42 42),Z7232,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z2945 121),(R Z7787 u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1282 u73 73) u90 90),(R Z6218 u110 110),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R Z2268 u42 42),Z7241,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 (R u26 Z2953 26) 57),(R Z7812 u110 110),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z5049 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1500,(R Z6490 u64 64),Z1500,Z1500⟩,⟨(R Z2478 u64 64),Z7421,(R Z2478 u64 64),(R Z2478 u64 64)⟩,(R Z3209 u110 110)⟩,⟨⟨Z897,Z5525,Z897,Z897⟩,⟨(R u4 Z1836 4),(R Z6694 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2690,(R Z7511 u64 64),Z2690,Z2690⟩,Z3430⟩,⟨⟨Z1093,Z5805,Z1093,Z1093⟩,⟨Z2070,(R Z6878 u110 110),Z2070,Z2070⟩,⟨(R u117 Z2786 117),(R Z7674 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4930 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1365,Z6302,Z1365,Z1365⟩,⟨Z2321,Z7270,Z2321,Z2321⟩,⟨(R u57 Z3013 57),(R Z7837 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R Z5126 u32 32) u96 96),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,⟨Z1592,Z6538,Z1592,Z1592⟩,⟨(R Z2506 u110 110),(R Z7440 u110 110),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3260⟩,⟨⟨Z952,(R (R Z5628 u32 32) u96 96),Z952,Z952⟩,⟨(R u53 (R u39 Z1885 39) 53),Z6762,(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨Z2714,(R Z7556 u64 64),Z2714,Z2714⟩,Z3501⟩,⟨⟨Z1134,Z5854,Z1134,Z1134⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6955 u110 110),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2834 117),(R Z7701 u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R (R Z4979 u15 15) u32 32) u79 79) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1388,Z6354,Z1388,Z1388⟩,⟨(R u39 Z2403 39),Z7326,(R u39 Z2403 39),(R u39 Z2403 39)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z651 u73 73) u79 79),(R (R Z5241 u32 32) u96 96),(R (R Z651 u73 73) u79 79),(R (R Z651 u73 73) u79 79)⟩,⟨Z1715,Z6582,Z1715,Z1715⟩,⟨Z2599,(R Z7457 u110 110),Z2599,Z2599⟩,(R Z3315 u96 96)⟩,⟨⟨(R u4 Z986 4),(R (R Z5645 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1948,(R Z6805 u64 64),Z1948,Z1948⟩,⟨(R u53 Z2736 53),Z7599,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3585⟩,⟨⟨Z1180,Z6006,Z1180,Z1180⟩,⟨Z2196,Z7020,Z2196,Z2196⟩,⟨Z2909,Z7738,Z2909,Z2909⟩,Z3801⟩⟩,⟨⟨⟨Z310,(R (R Z5001 u15 15) u79 79),Z310,Z310⟩,⟨Z1450,Z6418,Z1450,Z1450⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7397 u64 64),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z799 78),(R (R Z5442 u32 32) u96 96),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u39 Z1782 39),Z6646,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2660,(R Z7479 u110 110),Z2660,Z2660⟩,Z3372⟩,⟨⟨(R u53 Z1032 53),Z5694,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u39 Z1999 39),Z6837,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2753,Z7644,Z2753,Z2753⟩,Z3644⟩,⟨⟨Z1218,Z6078,Z1218,Z1218⟩,⟨Z2233,Z7199,Z2233,Z2233⟩,⟨(R u121 Z2933 121),(R Z7758 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z4906 u15 15) u79 79),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u26 Z1310 26),Z6250,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2274,(R Z7247 u64 64),Z2274,Z2274⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7819 u110 110),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z5089 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u26 Z1518 26),Z6494,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2487,Z7425,Z2487,Z2487⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R Z5591 u32 32) u96 96),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u68 Z1851 68),(R Z6706 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2697,Z7516,Z2697,Z2697⟩,Z3446⟩,⟨⟨Z1113,Z5816,Z1113,Z1113⟩,⟨Z2076,Z6902,Z2076,Z2076⟩,⟨Z2805,(R Z7678 u110 110),Z2805,Z2805⟩,Z3729⟩⟩,⟨⟨⟨Z175,(R (R (R (R Z4953 u15 15) u32 32) u79 79) u96 96),Z175,Z175⟩,⟨Z1372,Z6314,Z1372,Z1372⟩,⟨(R Z2345 u110 110),Z7281,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 Z3027 121),(R Z7841 u64 64),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z554 4),Z5136,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1601 u96 96),Z6549,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7444,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3292⟩,⟨⟨Z961,(R (R Z5633 u32 32) u96 96),Z961,Z961⟩,⟨(R u117 Z1914 117),Z6781,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2718,(R Z7566 u64 64),Z2718,Z2718⟩,Z3530⟩,⟨⟨Z1157,Z5962,Z1157,Z1157⟩,⟨(R u106 Z2164 106),Z6972,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2847 117),Z7716,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R (R (R Z4985 u15 15) u32 32) u79 79) u96 96),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1392,Z6364,Z1392,Z1392⟩,⟨(R u39 Z2409 39),(R Z7342 u64 64),(R u39 Z2409 39),(R u39 Z2409 39)⟩,Z3096⟩,⟨⟨(R u78 (R u74 Z684 74) 78),Z5251,(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨(R (R Z1736 u2 2) u42 42),Z6602,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨Z2608,Z7461,Z2608,Z2608⟩,Z3321⟩,⟨⟨(R u68 Z999 68),(R (R Z5652 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,Z6821,Z1963,Z1963⟩,⟨(R u117 Z2740 117),Z7620,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3593⟩,⟨⟨Z1186,Z6022,Z1186,Z1186⟩,⟨Z2210,(R Z7032 u110 110),Z2210,Z2210⟩,⟨(R u57 Z2916 57),(R Z7744 u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3823⟩⟩,⟨⟨⟨(R (R (R Z333 u67 67) u79 79) u103 103),(R (R Z5028 u15 15) u79 79),(R (R (R Z333 u67 67) u79 79) u103 103),(R (R (R Z333 u67 67) u79 79) u103 103)⟩,⟨Z1471,Z6442,Z1471,Z1471⟩,⟨Z2455,Z7402,Z2455,Z2455⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u65 Z840 65),Z5498,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6658 u110 110),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2667,(R Z7483 u110 110),Z2667,Z2667⟩,Z3378⟩,⟨⟨(R u117 Z1058 117),Z5699,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u39 Z2033 39),(R Z6847 u64 64),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u53 Z2757 53),Z7650,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3671⟩,⟨⟨(R Z1230 u96 96),(R Z6098 u64 64),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2238,Z7208,Z2238,Z2238⟩,⟨(R u121 Z2937 121),(R (R Z7765 u64 64) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R Z4913 u15 15) u79 79),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨Z1341,Z6270,Z1341,Z1341⟩,⟨Z2285,Z7252,Z2285,Z2285⟩,⟨Z2999,(R Z7827 u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z5115 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u78 Z1546 78),Z6514,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2497,Z7429,Z2497,Z2497⟩,Z3245⟩,⟨⟨Z935,(R (R Z5595 u32 32) u96 96),Z935,Z935⟩,⟨(R u68 Z1859 68),Z6719,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2703,Z7525,Z2703,Z2703⟩,Z3472⟩,⟨⟨Z1123,Z5823,Z1123,Z1123⟩,⟨(R Z2080 u103 103),Z6934,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2810 53),(R Z7683 u110 110),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4960 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1376,Z6326,Z1376,Z1376⟩,⟨Z2351,(R Z7292 u64 64),Z2351,Z2351⟩,⟨(R u121 Z3037 121),(R (R Z7845 u64 64) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z566 4),Z5179,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1605 u79 79),Z6561,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7449 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3298⟩,⟨⟨(R Z969 u67 67),(R (R Z5637 u32 32) u96 96),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1928,Z6786,Z1928,Z1928⟩,⟨(R u53 Z2725 53),(R Z7577 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3548⟩,⟨⟨Z1163,Z5978,Z1163,Z1163⟩,⟨(R u106 (R u74 Z2177 74) 106),Z6993,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R Z2881 u64 64),(R Z7722 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3780⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R (R (R Z4989 u15 15) u32 32) u79 79) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u26 Z1410 26),Z6378,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u39 Z2418 39),Z7356,(R u39 Z2418 39),(R u39 Z2418 39)⟩,Z3100⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5434 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u106 Z1743 106),Z6618,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2613,Z7466,Z2613,Z2613⟩,Z3337⟩,⟨⟨(R u68 Z1008 68),Z5680,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1974 u110 110),Z6826,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2744 117),Z7634,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3620⟩,⟨⟨(R Z1203 u32 32),Z6042,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2220,Z7190,Z2220,Z2220⟩,⟨(R u57 Z2921 57),Z7748,(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5034 u15 15) u79 79),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1478,Z6454,Z1478,Z1478⟩,⟨Z2461,(R Z7407 u110 110),Z2461,Z2461⟩,(R Z3180 u64 64)⟩,⟨⟨(R u65 Z851 65),(R (R Z5513 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z6672 u64 64),Z1818,Z1818⟩,⟨Z2672,(R Z7488 u64 64),Z2672,Z2672⟩,Z3385⟩,⟨⟨(R u117 Z1065 117),Z5794,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2042,Z6857,Z2042,Z2042⟩,⟨(R u53 Z2762 53),Z7661,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3684⟩,⟨⟨(R Z1234 u96 96),Z6182,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2242,Z7221,Z2242,Z2242⟩,⟨(R u121 Z2942 121),Z7776,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u4 Z155 4),(R (R (R (R Z4924 u15 15) u32 32) u79 79) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1352,(R Z6290 u64 64),Z1352,Z1352⟩,⟨Z2302,(R Z7256 u64 64),Z2302,Z2302⟩,⟨(R u57 Z3003 57),(R Z7833 u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z493,(R (R Z5121 u32 32) u96 96),Z493,Z493⟩,⟨Z1566,(R Z6530 u64 64),Z1566,Z1566⟩,⟨(R Z2501 u110 110),Z7434,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3256⟩,⟨⟨(R Z942 u3 3),(R (R Z5621 u32 32) u96 96),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u68 Z1864 68),Z6750,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2707,Z7544,Z2707,Z2707⟩,Z3495⟩,⟨⟨Z1127,Z5841,Z1127,Z1127⟩,⟨(R u57 Z2095 57),Z6938,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 (R u39 Z2820 39) 53),Z7689,(R u53 (R u39 Z2820 39) 53),(R u53 (R u39 Z2820 39) 53)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4967 u15 15) u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1381,Z6342,Z1381,Z1381⟩,⟨(R (R Z2371 u14 14) u42 42),Z7301,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u78 Z633 78),(R (R Z5222 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1698 65),(R Z6567 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2581,Z7453,Z2581,Z2581⟩,Z3307⟩,⟨⟨(R u4 Z978 4),(R (R Z5641 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1942,Z6795,Z1942,Z1942⟩,⟨(R u53 Z2729 53),Z7589,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3568⟩,⟨⟨Z1176,Z5990,Z1176,Z1176⟩,⟨Z2189,(R Z7000 u64 64),Z2189,Z2189⟩,⟨Z2905,(R Z7732 u64 64),Z2905,Z2905⟩,Z3789⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R Z4996 u15 15) u79 79),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6394,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2439,(R Z7384 u110 110),Z2439,Z2439⟩,Z3104⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z5438 u32 32) u96 96),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u106 Z1752 106),Z6630,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2645,(R Z7475 u110 110),Z2645,Z2645⟩,Z3353⟩,⟨⟨(R u68 Z1015 68),Z5688,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u39 Z1984 39),Z6831,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u117 Z2749 117),Z7640,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3637⟩,⟨⟨Z1209,Z6058,Z1209,Z1209⟩,⟨Z2225,Z7194,Z2225,Z2225⟩,⟨(R u57 Z2929 57),Z7754,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z5041 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1496,Z6474,Z1496,Z1496⟩,⟨Z2469,Z7413,Z2469,Z2469⟩,(R Z3205 u110 110)⟩,⟨⟨(R u26 Z869 26),(R (R Z5517 u32 32) u96 96),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u4 Z1828 4),Z6682,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2679,Z7504,Z2679,Z2679⟩,Z3424⟩,⟨⟨Z1076,Z5798,Z1076,Z1076⟩,⟨Z2050,(R Z6862 u64 64),Z2050,Z2050⟩,⟨(R u117 Z2782 117),Z7667,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3692⟩,⟨⟨(R u57 Z1248 57),Z6202,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u42 42),Z7236,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z2947 57),Z7797,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z1290 26),Z6222,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u106 Z2269 106),Z7242,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 (R u26 Z2955 26) 57),(R Z7813 u110 110),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z5050 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u26 Z1505 26),(R Z6491 u64 64),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R Z2479 u64 64),(R Z7422 u64 64),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3211⟩,⟨⟨Z903,Z5530,Z903,Z903⟩,⟨(R u4 Z1837 4),(R (R Z6698 u64 64) u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2692,Z7512,Z2692,Z2692⟩,Z3441⟩,⟨⟨Z1098,Z5807,Z1098,Z1098⟩,⟨Z2071,(R (R Z6880 u64 64) u110 110),Z2071,Z2071⟩,⟨(R u117 Z2787 117),Z7675,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4932 u15 15) u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1368,Z6306,Z1368,Z1368⟩,⟨Z2336,(R Z7277 u64 64),Z2336,Z2336⟩,⟨(R u57 Z3014 57),(R Z7838 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),Z5130,(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79)⟩,⟨Z1594,Z6541,Z1594,Z1594⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7441,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3261⟩,⟨⟨Z954,(R (R Z5629 u32 32) u96 96),Z954,Z954⟩,⟨(R u117 Z1903 117),Z6773,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2715,(R Z7561 u110 110),Z2715,Z2715⟩,Z3503⟩,⟨⟨Z1135,Z5866,Z1135,Z1135⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6957,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2836 117),Z7706,(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z3759⟩⟩,⟨⟨⟨Z225,(R (R (R (R Z4982 u15 15) u32 32) u79 79) u96 96),Z225,Z225⟩,⟨Z1389,Z6358,Z1389,Z1389⟩,⟨Z2404,Z7335,Z2404,Z2404⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z5244 u32 32) u96 96),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1724,Z6589,Z1724,Z1724⟩,⟨Z2601,Z7458,Z2601,Z2601⟩,(R Z3316 u96 96)⟩,⟨⟨(R u4 Z987 4),(R (R Z5647 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1951,Z6812,Z1951,Z1951⟩,⟨(R u117 Z2737 117),Z7606,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3586⟩,⟨⟨Z1181,Z6010,Z1181,Z1181⟩,⟨Z2198,(R Z7021 u64 64),Z2198,Z2198⟩,⟨Z2910,Z7739,Z2910,Z2910⟩,Z3803⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R Z5021 u15 15) u79 79),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1461,Z6426,Z1461,Z1461⟩,⟨(R (R Z2452 u79 79) u103 103),Z7398,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z5452,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨(R Z1789 u3 3),(R Z6650 u64 64),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2661,Z7480,Z2661,Z2661⟩,Z3373⟩,⟨⟨(R u53 Z1038 53),Z5695,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u39 Z2001 39),Z6842,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u53 Z2754 53),Z7645,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3647⟩,⟨⟨Z1221,Z6082,Z1221,Z1221⟩,⟨Z2235,Z7200,Z2235,Z2235⟩,⟨(R u121 Z2934 121),(R Z7759 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z4908 u15 15) u32 32) u79 79) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 (R Z1311 u10 10) 26),Z6253,(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨(R u106 Z2279 106),Z7249,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2977 121),Z7821,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z372 68),Z5101,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u78 Z1534 78),Z6498,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2488,Z7426,Z2488,Z2488⟩,Z3237⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R Z5592 u32 32) u96 96),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u68 Z1853 68),(R Z6708 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2698,(R Z7518 u110 110),Z2698,Z2698⟩,Z3469⟩,⟨⟨Z1114,Z5817,Z1114,Z1114⟩,⟨(R Z2077 u103 103),Z6906,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2807 53),Z7680,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4954 u15 15) u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1373,Z6316,Z1373,Z1373⟩,⟨(R Z2346 u110 110),(R Z7282 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z3028 121),(R Z7842 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z555 4),Z5165,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1602 u79 79) u96 96),Z6550,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7445,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3293⟩,⟨⟨(R Z964 u67 67),(R (R Z5634 u32 32) u96 96),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R u117 Z1917 117),Z6782,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2721 53),Z7567,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3531⟩,⟨⟨Z1158,Z5966,Z1158,Z1158⟩,⟨(R u106 (R u74 Z2166 74) 106),Z6976,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨Z2859,(R Z7719 u110 110),Z2859,Z2859⟩,Z3775⟩⟩,⟨⟨⟨(R Z251 u2 2),(R (R (R (R Z4986 u15 15) u32 32) u79 79) u96 96),(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1393,Z6366,Z1393,Z1393⟩,⟨(R u39 Z2412 39),Z7345,(R u39 Z2412 39),(R u39 Z2412 39)⟩,Z3097⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z5294,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R (R Z1737 u2 2) u42 42),Z6606,(R (R Z1737 u2 2) u42 42),(R (R Z1737 u2 2) u42 42)⟩,⟨Z2609,Z7462,Z2609,Z2609⟩,Z3325⟩,⟨⟨(R u68 Z1002 68),Z5673,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,Z6822,Z1966,Z1966⟩,⟨(R u117 Z2741 117),Z7621,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3594⟩,⟨⟨Z1189,(R Z6026 u64 64),Z1189,Z1189⟩,⟨Z2212,(R Z7035 u64 64),Z2212,Z2212⟩,⟨(R u57 Z2917 57),Z7745,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3826⟩⟩,⟨⟨⟨Z334,(R (R Z5029 u15 15) u79 79),Z334,Z334⟩,⟨Z1472,(R Z6446 u64 64),Z1472,Z1472⟩,⟨Z2456,Z7403,Z2456,Z2456⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u65 Z843 65),Z5502,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1815 u67 67),Z6662,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2668,(R Z7484 u110 110),Z2668,Z2668⟩,Z3380⟩,⟨⟨(R u117 Z1059 117),Z5700,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u39 Z2035 39),Z6850,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u53 Z2758 53),(R Z7651 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3675⟩,⟨⟨Z1231,(R Z6100 u64 64),Z1231,Z1231⟩,⟨Z2239,Z7209,Z2239,Z2239⟩,⟨(R u121 Z2938 121),(R Z7767 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z4914 u15 15) u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1346,Z6274,Z1346,Z1346⟩,⟨(R Z2293 u76 76),(R Z7253 u110 110),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u57 Z3000 57),Z7830,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z5118 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6518 u110 110),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2498,(R Z7430 u110 110),Z2498,Z2498⟩,Z3246⟩,⟨⟨(R Z938 u3 3),(R (R Z5596 u32 32) u96 96),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u68 Z1860 68),Z6725,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2704,Z7528,Z2704,Z2704⟩,Z3488⟩,⟨⟨Z1124,Z5837,Z1124,Z1124⟩,⟨(R Z2081 u103 103),Z6935,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2817 53),(R (R Z7684 u64 64) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4961 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1377,Z6330,Z1377,Z1377⟩,⟨Z2356,Z7297,Z2356,Z2356⟩,⟨(R u121 Z3038 121),(R Z7849 u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z599,Z5183,Z599,Z599⟩,⟨Z1659,Z6562,Z1659,Z1659⟩,⟨Z2560,Z7450,Z2560,Z2560⟩,Z3301⟩,⟨⟨Z970,(R (R Z5638 u32 32) u96 96),Z970,Z970⟩,⟨Z1935,Z6787,Z1935,Z1935⟩,⟨(R u53 Z2726 53),Z7582,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3550⟩,⟨⟨Z1165,Z5982,Z1165,Z1165⟩,⟨(R u106 (R u74 Z2178 74) 106),Z6995,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R Z2883 u64 64),(R Z7727 u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3784⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R (R (R Z4990 u15 15) u32 32) u79 79) u96 96),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R Z1419 u32 32),Z6382,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2428,(R Z7358 u110 110),Z2428,Z2428⟩,Z3101⟩,⟨⟨Z758,(R (R Z5435 u32 32) u96 96),Z758,Z758⟩,⟨Z1744,Z6622,Z1744,Z1744⟩,⟨Z2623,Z7468,Z2623,Z2623⟩,Z3341⟩,⟨⟨(R u68 Z1010 68),Z5681,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1975 u110 110),Z6827,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2745 117),Z7635,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3632⟩,⟨⟨Z1205,Z6046,Z1205,Z1205⟩,⟨Z2221,Z7191,Z2221,Z2221⟩,⟨(R u57 Z2922 57),Z7749,(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5035 u15 15) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1485,Z6462,Z1485,Z1485⟩,⟨Z2463,Z7408,Z2463,Z2463⟩,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z854 65),(R (R Z5514 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),(R Z6674 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2673,Z7493,Z2673,Z2673⟩,Z3386⟩,⟨⟨(R u117 Z1067 117),Z5795,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2044,(R Z6859 u110 110),Z2044,Z2044⟩,⟨(R u53 Z2763 53),(R Z7663 u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3686⟩,⟨⟨Z1235,Z6190,Z1235,Z1235⟩,⟨Z2248,Z7227,Z2248,Z2248⟩,⟨(R u121 Z2943 121),Z7782,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R (R Z4925 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1358,(R Z6292 u64 64),Z1358,Z1358⟩,⟨Z2304,Z7259,Z2304,Z2304⟩,⟨(R u57 Z3010 57),Z7834,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z5123 u32 32) u96 96),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨Z1568,Z6533,Z1568,Z1568⟩,⟨(R Z2502 u110 110),Z7435,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3257⟩,⟨⟨(R Z943 u3 3),(R (R Z5622 u32 32) u96 96),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1871,Z6753,Z1871,Z1871⟩,⟨Z2709,(R Z7553 u110 110),Z2709,Z2709⟩,Z3496⟩,⟨⟨Z1128,Z5842,Z1128,Z1128⟩,⟨(R u57 Z2100 57),Z6940,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2821 53),Z7691,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4972 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1384,(R Z6346 u64 64),Z1384,Z1384⟩,⟨(R (R Z2374 u14 14) u42 42),Z7305,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,Z3052⟩,⟨⟨(R u78 Z634 78),(R (R Z5235 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1700 65),(R Z6568 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2582,Z7454,Z2582,Z2582⟩,(R Z3312 u96 96)⟩,⟨⟨(R u4 Z980 4),(R (R Z5642 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1944,Z6800,Z1944,Z1944⟩,⟨(R u53 Z2731 53),Z7591,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3575⟩,⟨⟨Z1177,Z5994,Z1177,Z1177⟩,⟨Z2191,Z7010,Z2191,Z2191⟩,⟨Z2906,Z7734,Z2906,Z2906⟩,Z3794⟩⟩,⟨⟨⟨(R Z277 u66 66),(R (R Z4997 u15 15) u79 79),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6398 u64 64),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2448 u103 103),Z7385,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3105⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5439 u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u106 Z1755 106),Z6634,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2647,Z7476,Z2647,Z2647⟩,Z3355⟩,⟨⟨(R u68 Z1016 68),Z5689,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u39 Z1986 39),Z6832,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u117 Z2750 117),Z7641,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3639⟩,⟨⟨Z1211,Z6061,Z1211,Z1211⟩,⟨Z2226,Z7195,Z2226,Z2226⟩,⟨(R u121 Z2930 121),(R Z7755 u110 110),(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z351 4),(R (R Z5044 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1497,(R Z6478 u110 110),Z1497,Z1497⟩,⟨Z2472,Z7414,Z2472,Z2472⟩,Z3206⟩,⟨⟨(R u26 Z879 26),(R (R Z5518 u32 32) u96 96),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u4 Z1831 4),(R Z6686 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,Z7506,Z2681,Z2681⟩,Z3425⟩,⟨⟨Z1087,Z5801,Z1087,Z1087⟩,⟨Z2056,Z6872,Z2056,Z2056⟩,⟨(R u117 Z2783 117),Z7671,(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3696⟩,⟨⟨(R u121 Z1274 121),Z6206,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2265 u42 42),(R Z7237 u64 64),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u57 Z2948 57),Z7801,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27661 ok27661)
