import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s15597 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126451891093558) (lf 90117) (lf 90117)) (node (lf 11745452171) (lf 1153022670682914852) (lf 11745452171) (lf 11745452171)) (lf 139652339712158) (lf 3482023)) (node (node (lf 42334217805837) (lf 936839988602601510) (lf 42334217805837) (lf 42334217805837)) (lf 33538930286629) (lf 8389501005) (lf 1089590)) (node (node (lf 1677910037) (lf 6493974567954688507918) (lf 1677910037) (lf 1677910037)) (lf 69823216672799) (lf 1040507) (lf 94564040146972)) (node (node (lf 53328528793617) (lf 7674566193072293806102) (lf 53328528793617) (lf 53328528793617)) (lf 1062963875027697804) (lf 3440941) (lf 918821193455861790))) (node (node (node (lf 1597603) (lf 131955086458956) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 1153022671488221232) (lf 103915728511117) (lf 103915728511117)) (lf 13134568224772871192612) (lf 3539325)) (node (node (lf 7600770206283894702214) (lf 5903633720499123699724) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 31339772813353) (lf 16175194343) (lf 1089656)) (node (node (lf 50029859676187) (lf 1153025967741452302) (lf 50029859676187) (lf 50029859676187)) (lf 11953940559313576148996) (lf 140754603065534) (lf 15435874332)) (node (node (lf 55528894341157) (lf 6493974574551758274586) (lf 55528894341157) (lf 55528894341157)) (lf 13893165199) (lf 3350935) (lf 11543740460))) (node (node (node (lf 335889) (lf 131955757547606) (lf 335889) (lf 335889)) (node (lf 34637770711055) (lf 103359999148092) (lf 34637770711055) (lf 34637770711055)) (lf 66528037642343) (lf 8926461980)) (node (node (lf 10805715087) (lf 6936768482219049484300) (lf 10805715087) (lf 10805715087)) (lf 94905178124557991190806554) (lf 141303419347177) (lf 1008919575154917454)) (node (node (lf 18143888187405) (lf 140747823333396) (lf 18143888187405) (lf 18143888187405)) (lf 7047028807) (lf 3244301) (lf 117653784674332)) (node (node (lf 1035923583015338118) (lf 1153024869035114522) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 48934106488855) (lf 3424599) (lf 1008901980485795886))) (node (node (node (lf 7379454317793767374980) (lf 131956831289446) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695688749) (lf 1044949469739286608) (lf 62125695688749) (lf 62125695688749)) (lf 811083) (lf 11677319173)) (node (node (lf 29139004497941) (lf 5903633721598635327502) (lf 29139004497941) (lf 29139004497941)) (lf 68723570810925) (lf 8523817079) (lf 8926462052)) (node (node (lf 10551816850933027127318) (lf 101160975794196) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 13758980235) (lf 3277079) (lf 10603642910)) (node (node (lf 11879653541) (lf 1153022670414479392) (lf 11879653541) (lf 11879653541)) (lf 1835212) (lf 3408225) (lf 17046683700)))) (node (node (node (node (lf 286731) (lf 123157785346106) (lf 286731) (lf 286731)) (node (lf 33538393350181) (lf 1153049058962374692) (lf 33538393350181) (lf 33538393350181)) (lf 193520556769312) (lf 3375481)) (node (node (lf 774698310208405636) (lf 6493893502061884063756) (lf 774698310208405636) (lf 774698310208405636)) (lf 11363464596172608782372) (lf 16175177901) (lf 8926462006)) (node (node (lf 2214797333) (lf 7674566188674247294990) (lf 2214797333) (lf 2214797333)) (lf 140200551866527) (lf 1711436586065690684) (lf 117653515976732)) (node (node (lf 10625756950164884619280) (lf 1153011674626949142) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 100949364581849158054887438) (lf 3178801) (lf 963857189729648670))) (node (node (node (lf 303109) (lf 117661569302606) (lf 303109) (lf 303109)) (node (lf 130304812884109) (lf 1153030368069730352) (lf 130304812884109) (lf 130304812884109)) (lf 108203214782563847118798886) (lf 3441023)) (node (node (lf 1187857) (lf 7010456379322219577356) (lf 1187857) (lf 1187857)) (lf 11511308765289750265880) (lf 17114718439) (lf 17046683653)) (node (node (lf 102815008776339) (lf 1153049057485979662) (lf 102815008776339) (lf 102815008776339)) (lf 98530627489893313900199942) (lf 141304291786976) (lf 17046683676)) (node (node (lf 774711505958748292) (lf 720660607338283034) (lf 774711505958748292) (lf 774711505958748292)) (lf 44535523155985) (lf 3227973) (lf 11677384750))) (node (node (node (lf 1187975) (lf 15033172058) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 1153035866433257532) (lf 97318524477583) (lf 97318524477583)) (lf 66527500738601) (lf 86868129726469)) (node (node (lf 11879456909) (lf 828739303156154380) (lf 11879456909) (lf 11879456909)) (lf 104466222637226) (lf 141303419314353) (lf 113258624155726)) (node (node (lf 10478020867438799962124) (lf 846764694902669332) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 5973352521) (lf 3211535) (lf 126450683035676)) (node (node (lf 3825541159) (lf 6125057710773940551712) (lf 3825541159) (lf 3825541159)) (lf 14430036119) (lf 3211609) (lf 123151745204276))) (node (node (node (lf 1812062219) (lf 139654083887216) (lf 1812062219) (lf 1812062219)) (lf 11216124826914660876304) (lf 1941707) (lf 927837189676056622)) (node (node (lf 47832447049751) (lf 675618013994729486) (lf 47832447049751) (lf 47832447049751)) (lf 1548474) (lf 8523800679) (lf 126452763689062)) (node (node (lf 10805829787) (lf 103359999082516) (lf 10805829787) (lf 10805829787)) (lf 1679437) (lf 3490077) (lf 113260301500446)) (node (node (lf 15637815465) (lf 8560136014899087638560) (lf 15637815465) (lf 15637815465)) (lf 17114603727) (lf 3457381) (lf 123153624596532)))) (node (node (node (node (lf 1335429) (lf 139650460008506) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 6936804525309719674918) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1843361) (lf 3187075)) (node (node (lf 918828891648401540) (lf 693631310173995020) (lf 918828891648401540) (lf 918828891648401540)) (lf 34638441930775) (lf 7584211023) (lf 13691297868)) (node (node (lf 5972959257) (lf 7674593210272011567118) (lf 5972959257) (lf 5972959257)) (lf 139650795946142) (lf 2089087) (lf 963872580610506780)) (node (node (lf 123156108132504) (lf 6936804516513626652694) (lf 123156108132504) (lf 123156108132504)) (lf 14027448519) (lf 3424565) (lf 95669054717996))) (node (node (node (lf 122887) (lf 131955220676686) (lf 122887) (lf 122887)) (node (lf 8707709974640019669132) (lf 7010609525898806263864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 128108608413863) (lf 94566925828124)) (node (node (lf 5435957263) (lf 7010483400919983849484) (lf 5435957263) (lf 5435957263)) (lf 12416516248) (lf 17114718383) (lf 963882479369502796)) (node (node (lf 102265185853586) (lf 1044917583901540372) (lf 102265185853586) (lf 102265185853586)) (lf 127008023109831) (lf 3383707) (lf 112156897542172)) (node (node (lf 56628540203047) (lf 6936768489915630878746) (lf 56628540203047) (lf 56628540203047)) (lf 8855446076609906966728) (lf 3211591) (lf 117659421818926))) (node (node (node (lf 1384581) (lf 983130) (lf 1384581) (lf 1384581)) (node (lf 131403384938639) (lf 1153035866567475262) (lf 131403384938639) (lf 131403384938639)) (lf 128108541313192) (lf 94566925910060)) (node (node (lf 14027202705) (lf 8560136003903971360780) (lf 14027202705) (lf 14027202705)) (lf 104466155389082) (lf 9445818464107210014896) (lf 117656670634070)) (node (node (lf 34636831121435) (lf 1044923081459761172) (lf 34636831121435) (lf 34636831121435)) (lf 15638012103) (lf 3178773) (lf 139646433181724)) (node (node (lf 7046766629) (lf 8560036935707285307424) (lf 7046766629) (lf 7046766629)) (lf 12691792317210438467608) (lf 3359067) (lf 14362001460))) (node (node (node (lf 13624254603) (lf 7896134317226884448332) (lf 13624254603) (lf 13624254603)) (lf 797232803100295312) (lf 1663147) (lf 95666438078510)) (node (node (lf 84023517546408279848181766) (lf 5903651735997144842254) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 34638576148527) (lf 7986798647) (lf 10603446300)) (node (node (lf 10671579287) (lf 693636810550755350) (lf 10671579287) (lf 10671579287)) (lf 12249124497688531386380) (lf 3244321) (lf 10604019742)) (node (node (lf 3959791659) (lf 1153025968949411872) (lf 3959791659) (lf 3959791659)) (lf 14430101663) (lf 3457383) (lf 14362001462)))) (node (node (node (node (lf 1335435) (lf 113263388508236) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 7010609516003201613862) (lf 95119232770189) (lf 95119232770189)) (lf 827491) (lf 3416479)) (node (node (lf 81605370651179753903570950) (lf 855760899175251980) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 93696104730989123407855638) (lf 7449927727) (lf 1089636)) (node (node (lf 12416458905) (lf 7010591488410552565774) (lf 12416458905) (lf 12416458905)) (lf 13624729795) (lf 14093884496544902529086) (lf 14362001436)) (node (node (lf 2617548835) (lf 1153024868766679062) (lf 2617548835) (lf 2617548835)) (lf 131405666967695) (lf 3359035) (lf 112161729380396))) (node (node (node (lf 1171591) (lf 14362034262) (lf 1171591) (lf 1171591)) (node (lf 26941189349391) (lf 140749836943416) (lf 26941189349391) (lf 26941189349391)) (lf 1908841) (lf 1089564)) (node (node (lf 3288604689) (lf 6789140486433576091660) (lf 3288604689) (lf 3288604689)) (lf 94905178124558541550665770) (lf 13577312605488510992432) (lf 112159112495180)) (node (node (lf 33537319477275) (lf 828746997589819412) (lf 33537319477275) (lf 33537319477275)) (lf 8486466157489772093574) (lf 3260681) (lf 963883575726948380)) (node (node (lf 783718705347707014) (lf 1153022670011826202) (lf 783718705347707014) (lf 783718705347707014)) (lf 8855446076609906933904) (lf 3440975) (lf 131953073193006))) (node (node (node (lf 1646737) (lf 15033368672) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715651726) (lf 1044949469739221060) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 893003) (lf 94566926286892)) (node (node (lf 1812127763) (lf 720654007852498958) (lf 1812127763) (lf 1812127763)) (lf 33539064438813) (lf 9445818463007429755056) (lf 8926462042)) (node (node (lf 17044242358287) (lf 140748494503956) (lf 17044242358287) (lf 17044242358287)) (lf 6107537483) (lf 3326229) (lf 139646433460252)) (node (node (lf 11342766245) (lf 6936804522011184791584) (lf 11342766245) (lf 11342766245)) (lf 1558312547387064346) (lf 3490139) (lf 15435874356))) (node (node (node (lf 11476885643) (lf 9371909871923351961676) (lf 11476885643) (lf 11476885643)) (lf 3691421747) (lf 7584194637) (lf 8926298164)) (node (node (lf 7895918115861830975622) (lf 7305604285601620901902) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 69823216705583) (lf 1693419988264484920) (lf 86869740339228)) (node (node (lf 12819095703) (lf 6051252714582900473878) (lf 12819095703) (lf 12819095703)) (lf 15906513101) (lf 3309861) (lf 10604216350)) (node (node (lf 12550774955) (lf 1153049058693939232) (lf 12550774955) (lf 12550774955)) (lf 123159665295518) (lf 3457387) (lf 16107044918))))) (node (node (node (node (node (lf 155653) (lf 113262180548666) (lf 155653) (lf 155653)) (node (lf 12550758563) (lf 1153024869706203172) (lf 12550758563) (lf 12550758563)) (lf 1843297) (lf 3359091)) (node (node (lf 80999653353768227677749252) (lf 5534662810227242549260) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 33538930286613) (lf 8389500973) (lf 113258623778870)) (node (node (lf 2214797335) (lf 6789122473134578204686) (lf 2214797335) (lf 2214797335)) (lf 69823216607263) (lf 1007707) (lf 11677319196)) (node (node (lf 53328528777241) (lf 720658409657204758) (lf 53328528777241) (lf 53328528777241)) (lf 1695823) (lf 3457325) (lf 9371864810638310735902))) (node (node (node (lf 7158066364012550996100) (lf 13691191372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 1153024870511509552) (lf 130304007577741) (lf 130304007577741)) (lf 1892455) (lf 3359103)) (node (node (lf 7600842263877932630150) (lf 8559964867118130970636) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 66524279136309) (lf 17114734831) (lf 1015813)) (node (node (lf 50031738724379) (lf 1153030365788028942) (lf 50031738724379) (lf 50031738724379)) (lf 11953940561512800755716) (lf 141304358904033) (lf 16107044892)) (node (node (lf 88253503491431971867082756) (lf 6789122479731647971354) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16040714383) (lf 3547567) (lf 139649520484396))) (node (node (node (lf 335897) (lf 14362280022) (lf 335897) (lf 335897)) (node (lf 91277957943849737030778894) (lf 1044938474622844988) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 66527500754985) (lf 8926494748)) (node (node (lf 11879456911) (lf 1153018271025725452) (lf 11879456911) (lf 11879456911)) (lf 105016045559963) (lf 132507057856689) (lf 113258623959118)) (node (node (lf 33537319477269) (lf 747685501624123412) (lf 33537319477269) (lf 33537319477269)) (lf 5436416069) (lf 3260685) (lf 1080981565829988380)) (node (node (lf 1384489) (lf 7674701303260138422298) (lf 1384489) (lf 1384489)) (lf 12618104419557713788998) (lf 3473751) (lf 8855473078959908634670))) (node (node (node (lf 1138699) (lf 15436054630) (lf 1138699) (lf 1138699)) (node (lf 11215841098488869093392) (lf 1153049061915164752) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 614443) (lf 11678031918)) (node (node (lf 10182728842672787832836) (lf 6124994650483552600078) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 68723570810909) (lf 8121147495) (lf 8926494820)) (node (node (lf 10551816850933027127310) (lf 140749836845076) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 13893198019) (lf 3293463) (lf 102265185058846)) (node (node (lf 12416524453) (lf 7010609512704666730528) (lf 12416524453) (lf 12416524453)) (lf 15101255887) (lf 3490145) (lf 123151745499188)))) (node (node (node (node (lf 286739) (lf 131953878499386) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 6789194543922755797030) (lf 26941055082509) (lf 26941055082509)) (lf 193520556703776) (lf 3408249)) (node (node (lf 918813498284261508) (lf 6789041407241773760524) (lf 918813498284261508) (lf 918813498284261508)) (lf 11363464596172608782356) (lf 15906480301) (lf 8926494774)) (node (node (lf 3825410069) (lf 8560009904213916385294) (lf 3825410069) (lf 3825410069)) (lf 105015844126878) (lf 208915598884924) (lf 6040240156)) (node (node (lf 10625756950164750401552) (lf 6936723451720333836310) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 12322920481182758551566) (lf 3211569) (lf 9371909846634584522782))) (node (node (node (lf 565253) (lf 13825163342) (lf 565253) (lf 565253)) (node (lf 6936768500368374268044) (lf 1153035865627951152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 108203214782563297027211302) (lf 3473791)) (node (node (lf 1140973581) (lf 1153006176397639692) (lf 1140973581) (lf 1140973581)) (lf 12416516248) (lf 16040911055) (lf 17046741118)) (node (node (lf 102815008776331) (lf 720658405899026452) (lf 102815008776331) (lf 102815008776331)) (lf 98531217785703672605851654) (lf 17248944352) (lf 927853678659469340)) (node (node (lf 92370051022980) (lf 7674566195271317061658) (lf 92370051022980) (lf 92370051022980)) (lf 62128917192783) (lf 3260741) (lf 102266258800686))) (node (node (node (lf 1253511) (lf 819290) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 140750105542716) (lf 105015240155279) (lf 105015240155279)) (lf 132506789404873) (lf 86869740339205)) (node (node (lf 14026940557) (lf 1153022669072302092) (lf 14026940557) (lf 14026940557)) (lf 104466222637210) (lf 132506789224625) (lf 1008923973201428566)) (node (node (lf 1302559) (lf 855771894291628052) (lf 1302559) (lf 1302559)) (lf 7047094345) (lf 3244303) (lf 131948912263196)) (node (node (lf 7046766631) (lf 6936714450018637217824) (lf 7046766631) (lf 7046766631)) (lf 14430027926) (lf 3227993) (lf 12482723892))) (node (node (node (lf 9597722763) (lf 1015928) (lf 9597722763) (lf 9597722763)) (lf 132503030849709) (lf 1941675) (lf 95666437832750)) (node (node (lf 84022336846697872777953286) (lf 7305586271203111387150) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12685099180) (lf 8523800663) (lf 131950321827952)) (node (node (lf 10805829783) (lf 1044938474622779412) (lf 10805829783) (lf 10805829783)) (lf 42336231399437) (lf 3522847) (lf 117658348077086)) (node (node (lf 15637881001) (lf 1153024869437767712) (lf 15637881001) (lf 15637881001)) (lf 15101190303) (lf 3359079) (lf 12482723894)))) (node (node (node (node (lf 1138823) (lf 9371873833230728282170) (lf 1138823) (lf 1138823)) (node (lf 90673421238057828838834188) (lf 828753595465138214) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 15101206689) (lf 3219847)) (node (node (lf 1171471) (lf 720652908340871180) (lf 1171471) (lf 1171471)) (lf 31339772698647) (lf 7584210991) (lf 13825515598)) (node (node (lf 5973155865) (lf 1153012773601722382) (lf 5973155865) (lf 5973155865)) (lf 1597507) (lf 1720444884832141422) (lf 102260621656092)) (node (node (lf 123156108132496) (lf 7010591492808599076886) (lf 123156108132496) (lf 123156108132496)) (lf 114912858267791) (lf 3424567) (lf 11543150636))) (node (node (node (lf 188423) (lf 13825409102) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 1153024871048380472) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 130857454854342) (lf 95666437472284)) (node (node (lf 2214731789) (lf 7674566187574735667212) (lf 2214731789) (lf 2214731789)) (lf 12416516248) (lf 16040714415) (lf 112159112249420)) (node (node (lf 102265185853578) (lf 140747554865172) (lf 102265185853578) (lf 102265185853578)) (lf 7896134315035445444742) (lf 3178761) (lf 112158239719452)) (node (node (lf 88858040197222780681601030) (lf 1153018271965249562) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8265082710607389065360) (lf 3342663) (lf 11677679662))) (node (node (node (lf 1646725) (lf 1015898) (lf 1646725) (lf 1646725)) (node (lf 131404458745999) (lf 140750239760446) (lf 131404458745999) (lf 131404458745999)) (lf 1080992019110232232) (lf 11543814188)) (node (node (lf 1204243) (lf 1153024868095590412) (lf 1204243) (lf 1204243)) (lf 1548349) (lf 8892402629997261095088) (lf 123154228576346)) (node (node (lf 18144022421519) (lf 140748226035732) (lf 18144022421519) (lf 18144022421519)) (lf 15638077641) (lf 3195157) (lf 131949717749788)) (node (node (lf 3825606697) (lf 6936768493214165762080) (lf 3825606697) (lf 3825606697)) (lf 12691900403601495359512) (lf 3391835) (lf 737332))) (node (node (node (lf 10403045515) (lf 9371873843126332932172) (lf 10403045515) (lf 10403045515)) (lf 1080961229026328744) (lf 130857723052202) (lf 8925921332)) (node (node (lf 118208171548823) (lf 6789095451536813932558) (lf 118208171548823) (lf 118208171548823)) (lf 34638576148511) (lf 7986667575) (lf 918821190502694940)) (node (node (lf 10671579279) (lf 7305604289999667413014) (lf 10671579279) (lf 10671579279)) (lf 14027432139) (lf 3277089) (lf 126454441230366)) (node (node (lf 3959808043) (lf 140748226330656) (lf 3959808043) (lf 3959808043)) (lf 17114521759) (lf 3506535) (lf 737334)))) (node (node (node (node (lf 1597579) (lf 117661435084876) (lf 1597579) (lf 1597579)) (node (lf 103915728511141) (lf 1153024869840420902) (lf 103915728511141) (lf 103915728511141)) (lf 843875) (lf 3441021)) (node (node (lf 81605370723237347941498886) (lf 76970377510924) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 93696104703966975552176150) (lf 8523735119) (lf 15436128358)) (node (node (lf 101165808427158) (lf 1153022669206519822) (lf 101165808427158) (lf 101165808427158)) (lf 13557612739) (lf 17249067247) (lf 737308)) (node (node (lf 11208532131) (lf 7674701301061115166742) (lf 11208532131) (lf 11208532131)) (lf 13893198023) (lf 3391803) (lf 113261241024556))) (node (node (node (lf 1237127) (lf 123159664394326) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 1153035866164822072) (lf 34637904994343) (lf 34637904994343)) (lf 62129454243941) (lf 229383)) (node (node (lf 5436088337) (lf 6936714439023520940044) (lf 5436088337) (lf 5436088337)) (lf 94905178124558541550665754) (lf 13577312605488510795824) (lf 112159112527948)) (node (node (lf 15944730714125) (lf 846761396367736852) (lf 15944730714125) (lf 15944730714125)) (lf 8486466157489704943750) (lf 3293449) (lf 113255738097692)) (node (node (lf 8486285992611741450374) (lf 7010609509406131847194) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8855446076609772716176) (lf 3457359) (lf 11677925422))) (node (node (node (lf 1384601) (lf 15033401440) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715618958) (lf 140751447654468) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 892971) (lf 1080958477495304236)) (node (node (lf 3422740499) (lf 828740400520003598) (lf 3422740499) (lf 3422740499)) (lf 68723570860077) (lf 974931) (lf 123154228609120)) (node (node (lf 34636696870935) (lf 846773490995822612) (lf 34636696870935) (lf 34636696870935)) (lf 6107553867) (lf 3162391) (lf 94568603549726)) (node (node (lf 11879653543) (lf 7010591498306157215776) (lf 11879653543) (lf 11879653543)) (lf 1558312547386998810) (lf 3539291) (lf 16107044916))) (node (node (node (lf 13624369291) (lf 8855473100950141190230) (lf 13624369291) (lf 13624369291)) (lf 3959857203) (lf 7584194605) (lf 131950321729588)) (node (node (lf 963853893275631750) (lf 7674539167076483022862) (lf 963853893275631750) (lf 963853893275631750)) (lf 69823216705567) (lf 1693419988264353848) (lf 1144001175226662940)) (node (node (lf 12819095695) (lf 6125039690877872898070) (lf 12819095695) (lf 12819095695)) (lf 14027432077) (lf 3227943) (lf 139648580960286)) (node (node (lf 11611234443) (lf 6789149506826970382372) (lf 11611234443) (lf 11611234443)) (lf 139653010866334) (lf 3285391) (lf 983094))))) (node (node (node (node (node (lf 548871) (lf 117660227125306) (lf 548871) (lf 548871)) (node (lf 12550758539) (lf 1153025969217847332) (lf 12550758539) (lf 12550758539)) (lf 53332287299617) (lf 3424627)) (node (node (lf 81000833945388945089052676) (lf 5682236762817187397644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 31339638464533) (lf 7315497005) (lf 8926298166)) (node (node (lf 3825410071) (lf 6936696425724523053070) (lf 3825410071) (lf 3825410071)) (lf 105015911243935) (lf 1007675) (lf 426012)) (node (node (lf 10625473221738958618640) (lf 8560009908611962896406) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 44535523106831) (lf 3522861) (lf 7896134291938117009438))) (node (node (node (lf 106501) (lf 13691224140) (lf 106501) (lf 106501)) (node (lf 103915460010125) (lf 1153025970023153712) (lf 103915460010125) (lf 103915460010125)) (lf 57731273252903) (lf 3383707)) (node (node (lf 7600842271574581174406) (lf 5903651734897633214476) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 66524279136297) (lf 16175194319) (lf 1089660)) (node (node (lf 50031738740763) (lf 1153035863346249742) (lf 50031738740763) (lf 50031738740763)) (lf 1630279) (lf 17249059056) (lf 983068)) (node (node (lf 88255274378863047984037892) (lf 6936696432321592819738) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 53331750412365) (lf 3178821) (lf 11677368366))) (node (node (node (lf 598057) (lf 14362312790) (lf 598057) (lf 598057)) (node (lf 97318524510375) (lf 140750105378876) (lf 97318524510375) (lf 97318524510375)) (lf 66528037642341) (lf 10604290078)) (node (node (lf 14026940559) (lf 6936804511016068513804) (lf 14026940559) (lf 14026940559)) (lf 103916399583387) (lf 132507057660081) (lf 1080977169192976462)) (node (node (lf 33537319477261) (lf 792721498568917012) (lf 33537319477261) (lf 33537319477261)) (lf 5973286981) (lf 3326221) (lf 117656066375708)) (node (node (lf 2751782949) (lf 1153025968546758682) (lf 2751782949) (lf 2751782949)) (lf 12618104419557713788950) (lf 3490135) (lf 442420))) (node (node (node (lf 1006739467) (lf 16107110512) (lf 1006739467) (lf 1006739467)) (lf 91882494582086001678942224) (lf 109412288176133264657432618) (lf 11677319175)) (node (node (lf 10182836929063844724740) (lf 6789077437138304417806) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 68723570745373) (lf 8121147479) (lf 1080990363332509798)) (node (node (lf 10551816850382935736334) (lf 855787287454646292) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 13893197963) (lf 3326231) (lf 7896044219945569435678)) (node (node (lf 15637749925) (lf 7674692299359418548256) (lf 15637749925) (lf 15637749925)) (lf 17114603735) (lf 3514795) (lf 123152013983796)))) (node (node (node (node (lf 1138821) (lf 12483231802) (lf 1138821) (lf 1138821)) (node (lf 33538393350157) (lf 8560081975002093977638) (lf 33538393350157) (lf 33538393350157)) (lf 1843409) (lf 3424633)) (node (node (lf 7527046280383705464964) (lf 7674485122781442850828) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 31339772796951) (lf 7584211047) (lf 12483338298)) (node (node (lf 5972893717) (lf 1153009475066789902) (lf 5972893717) (lf 5972893717)) (lf 139650796044446) (lf 1711436586065690684) (lf 8053506076)) (node (node (lf 88521290481808) (lf 1153012774138593302) (lf 88521290481808) (lf 88521290481808)) (lf 12322920480632667160590) (lf 3244337) (lf 1144001175227154462))) (node (node (node (lf 1155205) (lf 123159127523406) (lf 1155205) (lf 1155205)) (node (lf 8707709976289488486564) (lf 140749300236336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 131407277777095) (lf 3506559)) (node (node (lf 2214731791) (lf 6493974566855176880140) (lf 2214731791) (lf 2214731791)) (lf 1515688) (lf 16040911023) (lf 17046683655)) (node (node (lf 837756402512576650) (lf 828744798566531092) (lf 837756402512576650) (lf 837756402512576650)) (lf 98531217821732469624815622) (lf 3416479) (lf 963882476215304220)) (node (node (lf 94569275629700) (lf 1153009475872096282) (lf 94569275629700) (lf 94569275629700)) (lf 101553901283135817486237712) (lf 3342661) (lf 112161863598126))) (node (node (node (lf 1187973) (lf 15435874394) (lf 1187973) (lf 1187973)) (node (lf 131403519221903) (lf 1153049060572987452) (lf 131403519221903) (lf 131403519221903)) (lf 131957033582792) (lf 783720902088310828)) (node (node (lf 11879587985) (lf 7674692288364302270476) (lf 11879587985) (lf 11879587985)) (lf 855787295844155546) (lf 141303419117745) (lf 117656670470230)) (node (node (lf 18144022454295) (lf 936836688792256532) (lf 18144022454295) (lf 18144022454295)) (lf 7047159881) (lf 3260687) (lf 8053800988)) (node (node (lf 3288670245) (lf 8560027928508030550048) (lf 3288670245) (lf 3288670245)) (lf 53332287348809) (lf 3277145) (lf 13690830900))) (node (node (node (lf 10403029131) (lf 17046683768) (lf 10403029131) (lf 10403029131)) (lf 132503030833321) (lf 1958091) (lf 95666437914670)) (node (node (lf 84023517438318590189256710) (lf 7674521152677973508110) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1548460) (lf 8523800631) (lf 8926494840)) (node (node (lf 10805829775) (lf 140750105313300) (lf 10805829775) (lf 10805829775)) (lf 44535388872717) (lf 3178785) (lf 10603937822)) (node (node (lf 1400875) (lf 7674701306558673305632) (lf 1400875) (lf 1400875)) (lf 17114603679) (lf 3408231) (lf 13690830902)))) (node (node (node (node (lf 1204359) (lf 9371909862027747311674) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 8560118003799113007142) (lf 97318390292645) (lf 97318390292645)) (lf 17248821409) (lf 3375485)) (node (node (lf 43433863667727) (lf 792710503452540940) (lf 43433863667727) (lf 43433863667727)) (lf 34638307581975) (lf 8523735143) (lf 14362386518)) (node (node (lf 10805780631) (lf 7674638246268285353998) (lf 10805780631) (lf 10805780631)) (lf 4765294659) (lf 14093884496544902529086) (lf 13690830876)) (node (node (lf 1008894837821472912) (lf 1153022669743390742) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 16040730831) (lf 3473719) (lf 11543167020))) (node (node (node (lf 319495) (lf 13825441870) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1153025970560024632) (lf 1433647) (lf 1433647)) (lf 130857454854310) (lf 8925904924)) (node (node (lf 3288473613) (lf 8560009903114404757516) (lf 3288473613) (lf 3288473613)) (lf 12416516248) (lf 1974385) (lf 112159112331340)) (node (node (lf 18143888236565) (lf 720660604922314772) (lf 18143888236565) (lf 18143888236565)) (lf 8486430125394151096454) (lf 3211529) (lf 112158508154908)) (node (node (lf 88859811120685952419553286) (lf 6936804518712649908250) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 8855378520966094717072) (lf 3457357) (lf 123156980039726))) (node (node (node (lf 1253521) (lf 17046683738) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715651750) (lf 1153049060707205182) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 131957033337000) (lf 927836090164428844)) (node (node (lf 1543675923) (lf 1153049057351761932) (lf 1543675923) (lf 1543675923)) (lf 33539064504349) (lf 9445818464107209818288) (lf 8926298202)) (node (node (lf 34636831121431) (lf 846766893925957652) (lf 34636831121431) (lf 34636831121431)) (lf 127557309112518) (lf 3227925) (lf 1144046255204073500)) (node (node (lf 7046832169) (lf 7674638256163890004000) (lf 7046832169) (lf 7046832169)) (lf 12691900407449987383320) (lf 3440987) (lf 15033172020))) (node (node (node (lf 11476787339) (lf 8855401037858544992332) (lf 11476787339) (lf 11476787339)) (lf 1080961229026328720) (lf 7584194661) (lf 1089588)) (node (node (lf 118208171532435) (lf 6936669404126758780942) (lf 118208171532435) (lf 118208171532435)) (lf 69823216705591) (lf 66527500640313) (lf 963857187447488540)) (node (node (lf 12819095707) (lf 7674539171474529533974) (lf 12819095707) (lf 12819095707)) (lf 114912724082829) (lf 3195173) (lf 131951999451166)) (node (node (lf 11745468587) (lf 1153030366995988512) (lf 11745468587) (lf 11745468587)) (lf 17114456223) (lf 3359083) (lf 15033172022)))) (node (node (node (node (lf 1335443) (lf 13690945612) (lf 1335443) (lf 1335443)) (node (lf 97318390243469) (lf 1153025969352065062) (lf 97318390243469) (lf 97318390243469)) (lf 57731139018789) (lf 3473789)) (node (node (lf 113811198828687) (lf 1044912086343385100) (lf 113811198828687) (lf 113811198828687)) (lf 93696104730988573316399126) (lf 8523735087) (lf 16107217008)) (node (node (lf 1269787) (lf 7674692289463813898254) (lf 1269787) (lf 1269787)) (lf 11953832472922519257092) (lf 17249067199) (lf 15033171996)) (node (node (lf 11476967587) (lf 1153025968278323222) (lf 11476967587) (lf 11476967587)) (lf 13893197967) (lf 3506491) (lf 117659287601196))) (node (node (node (lf 1368199) (lf 14362116182) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 140749837107256) (lf 26941189316623) (lf 26941189316623)) (lf 66527500755045) (lf 1105948)) (node (node (lf 5436219409) (lf 7010501415318493364236) (lf 5436219409) (lf 5436219409)) (lf 94905178124558541550600218) (lf 132507192074417) (lf 963883578881130574)) (node (node (lf 33537051025429) (lf 855768595756695572) (lf 33537051025429) (lf 33537051025429)) (lf 4899528773) (lf 3326217) (lf 113257751363612)) (node (node (lf 1035920284480454790) (lf 846761396904886298) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 6107619411) (lf 3490127) (lf 11677958190))) (node (node (node (lf 1646745) (lf 139653010145376) (lf 1646745) (lf 1646745)) (node (lf 8781505959233624260750) (lf 127550328864836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 909387) (lf 94566926483500)) (node (node (lf 10403111059) (lf 846754799297921038) (lf 10403111059) (lf 10403111059)) (lf 68723570860061) (lf 679987) (lf 126452763508836)) (node (node (lf 34636696870927) (lf 140749299908628) (lf 34636696870927) (lf 34636696870927)) (lf 13893214411) (lf 3211543) (lf 95668115193886)) (node (node (lf 12416524455) (lf 828750298272432160) (lf 12416524455) (lf 12416524455)) (lf 12765696388194831515674) (lf 3318163) (lf 983092))) (node (node (node (lf 1155085) (lf 117656066654294) (lf 1155085) (lf 1155085)) (lf 3557187603) (lf 8389501029) (lf 8053489671)) (node (node (lf 963857191877664902) (lf 1153006176531857422) (lf 963857191877664902) (lf 963857191877664902)) (lf 34638307647519) (lf 13872496543862660726840) (lf 11543085084)) (node (node (lf 1318945) (lf 6789122477532624715798) (lf 1318945) (lf 1318945)) (lf 130306155323533) (lf 3260711) (lf 7600977379558972555294)) (node (node (lf 11745452195) (lf 1153018272636338212) (lf 11745452195) (lf 11745452195)) (lf 139653010800798) (lf 3408241) (lf 1015862))))) (node (node (node (node (node (lf 155659) (lf 12482986042) (lf 155659) (lf 155659)) (node (lf 1417261) (lf 1153035864822644772) (lf 1417261) (lf 1417261)) (lf 193520556769360) (lf 3252619)) (node (node (lf 81000834017446539126980612) (lf 5903597691702104670220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 33538661720085) (lf 16175177933) (lf 131950321729590)) (node (node (lf 5972893719) (lf 720654010268516366) (lf 5972893719) (lf 5972893719)) (lf 140200551866543) (lf 208915598884972) (lf 442396)) (node (node (lf 87046200935750735069642768) (lf 1153009475603660822) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12322920481182758551622) (lf 3457327) (lf 9371873817837565493278))) (node (node (node (lf 172037) (lf 139651667968076) (lf 172037) (lf 172037)) (node (lf 130303739076749) (lf 140749300072496) (lf 130303739076749) (lf 130303739076749)) (lf 108203214782563847118798918) (lf 3408255)) (node (node (lf 7600842271574514024582) (lf 6936669403027247153164) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11511025036863824265240) (lf 16175194287) (lf 1015815)) (node (node (lf 85231410240267290920763402) (lf 140747018534926) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 56630687948871) (lf 17249059040) (lf 1015836)) (node (node (lf 774711505958748292) (lf 7010483408616565243930) (lf 774711505958748292) (lf 774711505958748292)) (lf 62127843434573) (lf 3195205) (lf 1008901980485484590))) (node (node (node (lf 79791760605869320014184452) (lf 139652339056726) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510351) (lf 1153030368875036732) (lf 97318524510351) (lf 97318524510351)) (lf 66527500738633) (lf 10604306462)) (node (node (lf 10805715085) (lf 7010591487311040937996) (lf 10805715085) (lf 10805715085)) (lf 105015911211163) (lf 141303419314385) (lf 113258624122958)) (node (node (lf 33537050976269) (lf 828750296124751892) (lf 33537050976269) (lf 33537050976269)) (lf 7047028805) (lf 3162383) (lf 1144031961552699420)) (node (node (lf 3288670247) (lf 1153049058291286042) (lf 3288670247) (lf 3288670247)) (lf 12618104419007622332438) (lf 3178841) (lf 6040240180))) (node (node (node (lf 1812045835) (lf 16107143280) (lf 1812045835) (lf 1812045835)) (lf 11216124826914795094032) (lf 1958125) (lf 918829990421299246)) (node (node (lf 10182836931263069331460) (lf 6936651389728249266190) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 12685099180) (lf 8121147447) (lf 126452763656294)) (node (node (lf 88521357615255) (lf 936852081955274772) (lf 88521357615255) (lf 88521357615255)) (lf 927853687049044106) (lf 3195163) (lf 112160789856286)) (node (node (lf 12416589993) (lf 846764696781946912) (lf 12416589993) (lf 12416589993)) (lf 15101255839) (lf 3424613) (lf 1035951066443415604)))) (node (node (node (node (lf 1204357) (lf 12483264570) (lf 1204357) (lf 1204357)) (node (lf 33538124849165) (lf 1153018272770555942) (lf 33538124849165) (lf 33538124849165)) (lf 2105569) (lf 3449251)) (node (node (lf 918828891447050372) (lf 1152999579327774732) (lf 918828891447050372) (lf 918828891447050372)) (lf 34638441930791) (lf 8523751535) (lf 1080966174076698682)) (node (node (lf 3825475609) (lf 1153011674090078222) (lf 3825475609) (lf 3825475609)) (lf 1144019321196232862) (lf 1711436586065690684) (lf 12482723868)) (node (node (lf 1008894837821472912) (lf 1153018271696814102) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 114912858300559) (lf 3309873) (lf 1144001175227432990))) (node (node (node (lf 1351813) (lf 126457662455886) (lf 1351813) (lf 1351813)) (node (lf 8707655931444491223180) (lf 1153049059767681072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 131407277777063) (lf 3539327)) (node (node (lf 3288473615) (lf 6936696424625011425292) (lf 3288473615) (lf 3288473615)) (lf 1515672) (lf 17114718415) (lf 927853682350473292)) (node (node (lf 86871821664394) (lf 82469277843476) (lf 86871821664394) (lf 86871821664394)) (lf 127008023044291) (lf 3514795) (lf 112156226453532)) (node (node (lf 1368103) (lf 6936714446720102334490) (lf 1368103) (lf 1368103)) (lf 132505178595533) (lf 3162439) (lf 113261375242286))) (node (node (node (lf 1253509) (lf 16107044954) (lf 1253509) (lf 1253509)) (node (lf 105015105872015) (lf 140750239596606) (lf 105015105872015) (lf 105015105872015)) (lf 131957033582760) (lf 94566925893676)) (node (node (lf 14027071633) (lf 846753701665669132) (lf 14027071633) (lf 14027071633)) (lf 103366643761306) (lf 9445818464107210014928) (lf 1080981567239487574)) (node (node (lf 18144022454287) (lf 87966836064276) (lf 18144022454287) (lf 18144022454287)) (lf 14027399367) (lf 3293455) (lf 8322236444)) (node (node (lf 3825541157) (lf 6789149504627947126816) (lf 3825541157) (lf 3825541157)) (lf 66526963769431) (lf 3342681) (lf 13825065012))) (node (node (node (lf 11476770955) (lf 17046683772) (lf 11476770955) (lf 11476770955)) (lf 132503030833297) (lf 1958059) (lf 1080959577006932014)) (node (node (lf 84023517546404981246148614) (lf 1153003977508569102) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1564735) (lf 7986798679) (lf 86865042718748)) (node (node (lf 12819112095) (lf 140753058463764) (lf 12819112095) (lf 12819112095)) (lf 12249124497688531386436) (lf 3211553) (lf 123155906297886)) (node (node (lf 3154485291) (lf 8560145022098342395936) (lf 3154485291) (lf 3154485291)) (lf 17114521807) (lf 3424615) (lf 13825065014)))) (node (node (node (node (lf 1204363) (lf 1144016568389943354) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 1153022670817132582) (lf 97318390292621) (lf 97318390292621)) (lf 15101206689) (lf 3391869)) (node (node (lf 81604190059559036492267526) (lf 846753699786293260) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 93696104730989123407855654) (lf 7449927759) (lf 1089626)) (node (node (lf 12416393367) (lf 1153018271159943182) (lf 12416393367) (lf 12416393367)) (lf 5033746499) (lf 1720444884832141374) (lf 13825064988)) (node (node (lf 123156108083344) (lf 7010609507207108591638) (lf 123156108083344) (lf 123156108083344)) (lf 14027448463) (lf 3309881) (lf 102266124582956))) (node (node (node (lf 581639) (lf 139651802185806) (lf 581639) (lf 581639)) (node (lf 26941189349415) (lf 936849882932084792) (lf 26941189349415) (lf 26941189349415)) (lf 130857387475110) (lf 9060122652)) (node (node (lf 5435957261) (lf 1153009474932572172) (lf 5435957261) (lf 5435957261)) (lf 1531963) (lf 13577312605488510992464) (lf 1080976069681348684)) (node (node (lf 18143888236557) (lf 792718200033984532) (lf 18143888236557) (lf 18143888236557)) (lf 8486466154191170060422) (lf 3227913) (lf 1144026463994478620)) (node (node (lf 127005338427555) (lf 7010591495007622332442) (lf 127005338427555) (lf 127005338427555)) (lf 8855446076609906966672) (lf 3408207) (lf 126455514972206))) (node (node (node (lf 1384593) (lf 131956428636256) (lf 1384593) (lf 1384593)) (node (lf 8781442908838841073806) (lf 114355115524164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 909421) (lf 963864887183458348)) (node (node (lf 1812111379) (lf 693632409685622798) (lf 1812111379) (lf 1812111379)) (lf 68723570860085) (lf 9445818464106941382832) (lf 131950321729626)) (node (node (lf 34636831121423) (lf 90164517175316) (lf 34636831121423) (lf 34636831121423)) (lf 5302231115) (lf 3277077) (lf 139646433427484)) (node (node (lf 7046897705) (lf 1153018272367902752) (lf 7046897705) (lf 7046897705)) (lf 1558312547387064394) (lf 3473755) (lf 819252))) (node (node (node (lf 13624270987) (lf 963882478765523020) (lf 13624270987) (lf 13624270987)) (lf 1080961229026295952) (lf 8389533805) (lf 113258623778868)) (node (node (lf 711652314142883974) (lf 693632412504244238) (lf 711652314142883974) (lf 711652314142883974)) (lf 34638576082975) (lf 1693419988264484952) (lf 86867458637852)) (node (node (lf 10671546511) (lf 1153006177068728342) (lf 10671546511) (lf 10671546511)) (lf 13758980237) (lf 3227941) (lf 10604183582)) (node (node (lf 11611234467) (lf 1153035864554209312) (lf 11611234467) (lf 11611234467)) (lf 139653010866382) (lf 3391851) (lf 15435874358)))) (node (node (node (node (lf 1597587) (lf 126457528238156) (lf 1597587) (lf 1597587)) (node (lf 130304007577765) (lf 8560118009296671146032) (lf 130304007577765) (lf 130304007577765)) (lf 13134568226422340206628) (lf 3506557)) (node (node (lf 6420178585566483398790) (lf 140746883760140) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1515577) (lf 7449731119) (lf 983045)) (node (node (lf 32437673631771) (lf 1153024868229808142) (lf 32437673631771) (lf 32437673631771)) (lf 97926681079912863791333380) (lf 17114718399) (lf 819228)) (node (node (lf 93469629776035) (lf 140747555242006) (lf 93469629776035) (lf 93469629776035)) (lf 16040714439) (lf 3522875) (lf 11543461932))) (node (node (node (lf 1630343) (lf 126458199326806) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 1153025970828460092) (lf 34637904994319) (lf 34637904994319)) (lf 57731273498665) (lf 131950321729564)) (node (node (lf 9731956877) (lf 1153011673955860492) (lf 9731956877) (lf 9731956877)) (lf 94905178115550791936065562) (lf 132507191877809) (lf 113258623877198)) (node (node (lf 33537051025421) (lf 936833390257324052) (lf 33537051025421) (lf 33537051025421)) (lf 5973286983) (lf 3195149) (lf 1144027563506122780)) (node (node (lf 1035923583082487942) (lf 7674692296060883664922) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1761367) (lf 3244369) (lf 139649654702126))) (node (node (node (lf 1646761) (lf 17046683748) (lf 1646761) (lf 1646761)) (node (lf 1450033) (lf 140753058463812) (lf 1450033) (lf 1450033)) (lf 909355) (lf 95666437521454)) (node (node (lf 29139004465171) (lf 140747017977870) (lf 29139004465171) (lf 29139004465171)) (lf 33538661785629) (lf 13651140118577370775602) (lf 131950321729636)) (node (node (lf 34636696838159) (lf 846777889042399252) (lf 34636696838159) (lf 34636696838159)) (lf 13758980291) (lf 3227927) (lf 10603626526)) (node (node (lf 15637749927) (lf 8560118000500578123808) (lf 15637749927) (lf 15637749927)) (lf 1843405) (lf 3375457) (lf 1015860))) (node (node (node (lf 42333143965709) (lf 936826794463068174) (lf 42333143965709) (lf 42333143965709)) (lf 3959873587) (lf 7315693613) (lf 8926494772)) (node (node (lf 963857191810515078) (lf 6051252710184853962766) (lf 963857191810515078) (lf 963857191810515078)) (lf 69823216672815) (lf 1024123) (lf 963864884028997660)) (node (node (lf 53328528793629) (lf 720658408315027478) (lf 53328528793629) (lf 53328528793629)) (lf 15906480269) (lf 3309863) (lf 7896125284738862252062)) (node (node (lf 12550791339) (lf 6936804524210208047140) (lf 12550791339) (lf 12550791339)) (lf 1144037465017401502) (lf 3457393) (lf 17046683702))))))
set_option maxRecDepth 524288 in
private def p15597 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x15ea2afc6070abd155630385548b0b168c2c2456b8b4615aa2e2c5e50b8915a62f2856888cb180423245dd8c0217fa2e7c60f0c19164630785908b5b183c2f345a18b4216b22d9c5a10b9d169e2d085b28b1f17742c7457f8bba15fa2bcc5dd0af1159e30985a68a7b184c2b344df8c06137a023c53d008d14ee29d80468a6b14d402345338a66011a15cc50505710b0628282c08577141415d42bf8a0a0afa283c4ff0a0d0f6e28183da87af140c1eb43d98a060f621eec50307b9107e20c841e884310642104b1380722c4a56ac03915a92c262438b0895d307d45744a9f83b22a7a550c03d1541022606480888a1b00ec2864a9189362ae2227c03f089d0e6e01f839a835307640d44a6f83be2a420dcc03d037106ee01e81ba837b00f40de41c1807a070219bc03f066d0cee01f833a866b00fc19a4333807e0cca19cc03f067106fe01e81be811f00b4047408b805a022a051c0390145029e01c80a681f300ec07c40fb807603ea07fc03b01fd03f601d80fc814b00e4052409f8072027a050c03901410236016808c812300b404840f7807603da0d3c02f034d06b601781ac835700bc0d54a6789fe29ba509c039162922fe2448a12841b0b6c0928a7f14cd08261068209117d2c6604f807500ef01dc2394b1790ce1ef413087a08b7b27ac52484051495146600f801706cd064e280849b071614640c985bc962b03141c78b1380ee0282108c47f0342084250ec921047a2872588c9b3026e230a587c963026a26e2478c863064e211246cc8f1110e04ec46c49a9920e25fc0ac89a8961b004c00a812e96171de442d817f0e4d2c2625283af09a9143e27f850e8c33106c24c84f11611185e30c8616961306c42144b0788fa142627f8508960b07e41174b03915e24ea2c1c6010b052c06501896d050a28ca0cac4110329142e27f850a94d707cc5354aff92a622dc09d89ac95fb0ef41ec45bb8c0216ea457c599115e04ec4d24599826a0504453450f8a1e1662509c02d005e09ac0fa822e8b0308442f3860f0b0127ee25185208bdf00bc4fd8a15083a284a2efc4a1086917462e886250bbe101a2dcc5ef0c1e16e22f4c6010bd115de18087ea8a6f181c29b80468aeb15dc02341a3808e15d40d14afb8bce183c30d46118b8e156e308855a8bb304642ec4af9808e14dc303858d04cd2bde0c38aeb95d6157a57ac5c90aa7184c2a945cb8b96181c579c5710315153e2c785dd0a9d2bc606a80ec8b27183c2c946058c1e181426f4aef8ada151e308854695db172c575c6070ae114fe309853e8bb3033403045758aea14d22dfc40307c114e602385390b9915de29b86070b7d0af63038576826713ac1de83d90bb217942ce862d057a117c28c41318266005c0984ae984d6129c12c4ac789622b1a2cfc59f0b46176a573c4a90a412b962058a7594ea174214ec4f305392b8e2ea83c70b83183c2e04ae18bca16f256fc5a30b3d17c630085f095bb141413f82f3057129de53b861495b70ef41eb4ad98a0a04941ed4ad782d2064230cc6190bc12b5606180a0853b03a414e4ad3864e109a55dc51515752b462b98acf8a72011a2cbc5dd0b2d2aa61de83c48c47121c26745318a62144a2fcc48f0a2511962fc84648a5b14b430b45318c4614c430a8aa8959b07fc2394aaf8a06145455d8aaf0ba12b2e31285d09577140c1ed83d908ba2aea2f1c05900ba063a2e9c4ed0a2d145627f86230c4e14c429686150ba61452297c52f0bc514561ed84590a0d143606e80fe84eb120c286851284e709d402b827286cb127428084ed05fe14521b1c36506c6008a215c41b08552b261ae8ab28a1b2a8c2864ac7860e14822fac5310bea1192562c4650c2a18942fa4ac38a5e1762560c481157f14042838a718c2a14c42e8862314e10d8630c85d286bf0d841af8022876f0edc2e94abd803e04ba55dc4db0a252ae627585128b6b18042da4ab789722ad630b86190bf92ace2458a94956314043118aaf8a6218542834aad8a021452555c1ff04b12a8e5518622855f0abc2324aa98a06142a553c1f304fe0b02289c5010a252a962e88aa38c4a18522c3c6010b0d2a860dc84ad03792a7e01e81b9095a2a1229cc5fb0a712a7601781d9033606aa54dc0cd032d0226016822101112a662a986130add2a5e0598184952310c41a88a908353066c0d4439b87360c64199444f8736113a54ac1f908e52736255835d08e527264e489d1038a27324e4c1cb03a22722548c03d15212a4e01e81dd00c100060048001039e068a548c1bd00420cda547c11903192a361a7839107712a2e01f835100c12a2601680888aeb184c2ba4a8583b22a12543c11903292a1601e819b03792a0e01e81db037d16be30885ae950313fc1ed85d10a1f14c430a850e94ff13fc2cc859d0a6214bc30a85d907b611642874a7d83f208c411682cf00da03240454a7b8a0213b4180851894f30d4c0304a778c4a166253ac6250bbd0ede296862687630ec402c83b694d3106423f8a6894e7157c303854a94e3140424d835b0a26136c1eb4a6f89060b842844a6d8c4e166e30c859a94d709ec15c4a69834210822fbc5010ba2174c298852d0c2a189c28384570a250abe30c85f6855b0abc02d82ac94cf140c09282bc94cb189431141938a5e18b20c8c19100aa064a227c31906751136226805f089d) (q (ReplayFast.packedGroup 6 0xdec04541a38332068a073c5350aa6039a5f1c55701c92f8603580a297bf10ec432461181da18441e84bdd8a8e025a5edc56d0ab603aa5ecc2a30e0d2f5e15187f49757040c0764ba788c60f72595c397171518de1de83d884df09bc26a46358c6a18dc03044d184da07ac2684323808e16841914a8581962e9a494cb2b04c509f606583b281bf037c13e828a9247015c0cb490f86b60f6a46fc353099619f606883b883bb00cc0ee88ee8a7314e41e841dd806e248c01a891303ba10c44948bab153a246c487867d124d077601b8923006a244c0ee8927150a243c5d5891b0cfa24a41a8845083bb00d44898a85121e249c01a891303ba246c0ef89290cfb13d433e828511bd17362d485cc970f0ef45c34bd584060b225e9c437167210ca5b2cb650c512f462768aac969313ac1de8b48979f2b0c3168a9090f721ec5694bcd9682144a26cc3bd1549135e26c846709ad180e20d8602954b141c5528a6a979713941e78507165e13da56dc3ab06b6124423b85070c3a185430f85bb159614bc1c58adb07b52f2608b80fc978f2cbc27d45ab8b561852579c53715e52f160f281ac96472c8c5354bc38c3e14225e0c4770a112efe16b8508977b11dc2834bbb815a053c0c24bb980d602fc544808b1716027c5dbc35d096620c25dac0d501c92ece233846d07012ec61bf837708e52ebe10182ce975b0cf418a80e317420c72128c25110612eae08b81dd0561172e06b813501c5010e02280430082169e2e583d08acb169c2b24ba98a76163c1324545863a16842a242b380be01741594ba786f60eea005c0eb001606ca5d2c35106712e8e02c81969063122c4184ba18b4215625cfc05f00ae0ee25cec0cd04ee016c0cb4ab788ee2ada5cdc0d107722e6602f827686fb0dd41be8472972f073c0148033020a2b3a5cac39301452e4e06a80e283b307640dc4b9181ae04ec0714b8f87220f241994b8d80da022a04dc06501352e2e03580bf014129b65568a6d05712e260f081aa956f2adc2834b8789ca0f3c1e149d5815e02b44ea4b8580d202625c1c0bb016224025c0c05700aa0aca5bfc2e30df92dbe2768b6e96fb0b94241850896f707e41664b79870a0f1a5bbc0c101492dd62a9855c96e701b40974b71817e02425b6c49d15592d6e0e88ace82c305844274ae3959e17341e944ab81ba03e214cc279053105864338161095621a228ac4e116dd12ae39181210a2a174c3fc433189560cc421948758342107a2e9c3010ba5202e18185168bff0b5c2ff41618ff20584405827f05e6219c5b6872290af07d412c483183ea11ca3dcc125057d13c60d0828882c305840b1c40f0a5505863fc816107ca0fa40b182ef15ce1c8c4308841106213c4090832701d20ef41ad8ae307b5058e1ef81630ff221d42ed856b158e1ee442080e902ca0254418416182c20bbc17e8b5b0f7105860b0816382421c8a0b0c163158e05820b1c3db06b60f641de8b7282c3215c3dc85db0ad62dc40b080e902c62dce42083ef10612dc60bf872286c70d8c2394b6f8a0e2a8c28b4b6d85ba048c15d43d788c20f5a3e1c49d0f8504ce091813296d7126c53d487b89022c8a278c4f109e621ea5b4c5f71575119624f846490eb0f6c1ec8359077a21d20b1c2fd02c52d9e171850a95bb07c416d8adc96cb173c27d4b6388b6141a26fc4df0c292b46568818496c309fc14e4b5f954a2b4a5aec35b012a127c1c542bb94fe0aea0b1c35b012a0f6c0b1856b0bb52d6e258852096b304641594b57858604c207bc11501ed2d5625984728aeb07e416443ad8696075c2ba83ac96a713845a44b518c4e2d3e2968506969b11f42834b4b80ea029a2b4c06f1511052630f856902912d262fb83d708b211742838b479546144a304c60b0c120d845a2ca6507ae11742894b4388720c942194b419546142259fc09512352cf60a6899c967727dc4fa838512190c7e2d88567063d2ce60ef81b8966f0d841eb4b3585c61422599c31d0b42011a598c073013d2cbe296860a95c30374155c11701ed079e0f382aa8be70d6c1de85ed0be60d8457085c507ba0e340ac83c684b7096412d81fd03792cb61e185c10ba92cae2c7853a965307fc1644b2780e6029a592c58f04cd2c8e552850894eb05fc0908a74964303bc2ad8532963f01cc0504a7587b229d42044b1d8902141a58dcaa50a152c662408ad3162b2a942834afd818a0292578c5bb0bad2b6e0a7840a95a70ef4558c35907ad2a9e486815511dd29ae1ad83d68c4b037407b461386b20f6a307c3cf09ed183606180a488cb07bc232420d83e20832303c039163109d627f827482671414099460389de2b4a300c477156116660a185988bff141453545fb80662bc22ecc1e70bb117ae2808afc8a07140c56d45e7822e0aaa2f2c2f1154d174e28085d2884f106c21341a58052069218fc02b063d0c76015831c864300ac1904087804a021a041c02501050216012808481df00cc07740ed806603b2078c03301e103ae01980ea81cb009c07240978062025a04dc031013502660188098836700d40d940e7804e039a191c02b064506d601a81b481c7009c071432b806e0caa196c03706590ca601b83288a2f140428b4429883610a226fc62509bd16ae31285ea8b5317ec2d5457d8bf615f22a1c5fb0a8515362fd854c8b47181c2d4457b8c0e) (ReplayFast.packedGroup 6 0x2ac220fc35317ed0ebe24d8b3687530eac23b84070c2e141a1b8c4e10a2507162dd838c834707140d1400b8abe15ec005436f80ca025a14dc221151101fe437807f0e510a2e1d784a50c450a260ff8b5481c30ef453540df883e2bec5a6407f89ce0ab464487e104f20b8c03f85270a16186c2c885cf051213e442f841d147101fe3f082e307be209c24085090c3a16d442a835910f6211c06f807f06e20ea41f1883681bf139c64487e107be209c17184810a1218742da861b0b9e09e42c8828b0512038442a836f01be164c20186ad0d5213f429c81c505361844090862089fb139c64487e107be209c1718481178e14221b7cc8f09fa0d2c1a3836e991f0d141a4836e8c272b0c3094c8d8246243a5ddc139177531de2758c7698af121c62b487588fe21d2645c10917d10956135825499130a8c3f04add89062b72643c3610a05321617982c0990712441d584b6987b2d342d58c3c8f4b0a8c3d246138246184a640c2d705ba1c1263fcb4d0e3d2e9e2cd8361174d31f615187de98f70eac25d4731890211f43984363894a0d8a308c1070c2116762ce87268c5f0d3429b459d8246214a22ecadf0c5e167456183bd155a11741ee4c7988be2ab2430c33110c131de24d8aac8be317c430c429985460a6263ac1f904e131ce28e852698ab09fc1604add85b6143c56e4c49895231521ebc3d717792d0e1ab84b716860e1a1ebc61b0c2a181456583d68b8731242e14c7186a60eca5d3cba7058131be27085f8957317ac1db8ab894db123c55c41f385f212740f98a6c98db127428945f5893e0d5c2fa4c6b8a4212bc1fc4c6995d603c25e6c49d1799319e244822e98cb126c2894c638c3e2d9a124c1db0491318606080a088cb11942eb4c5f9496293427a8a32959b129c5664c5d80ca02ac0434bbf894e2efa62dc4b115992e6602c8b988afb15f41684c59858a11ca62bc3af16f30d741c048a5828e229201fc03f17a510ce254843284ab07d442b82551716066c117457d83f20bb229ec0e909e62de40b244e383fe0c1416641b3836615f42b041278a7a049a246c35906e110a6246844109c610a2617c4a1185d180e25484348be70c9c2f98602845700bc016822a98ab06bc21a4c5380b601541384c5181920232627c13d134531361ad83dc913b050c0a2889c97e301bc045423197e201b41184abd81920242197c01b157900fe01f832f00452b56066818c84ab095456a825c9897006c050442b892e0c9c2f9842a989317c42154c4783fe0c141684b3795720ef459b8626988b01b40474c43891213522c3c5870b29107e23e841e9883048455d422d83f208b261fc01d175d30f621e8618977f07d4244847291770d44199401d80320074097462186b22a022c2c08105be22ea108c2e103de098453382110b0a188253bcb41155917fe5df8a770bfd30ce15184e709f12a660848a9895eb043457a45cb867a172a2e6c33f0b99302e1a68c3295ef036457b4bcd89c22f32602c16f0ae52eee0878bba97a3123c5e84c038162302a5fcc34718092f860838c02832b05a40ca424981860922268c48909a12ed60838bb496ff0b845bf4bdd83ca06aa5c1c17317f1180e24b8602813702ac04d49d5816227522fdc0bd1705179608085fa8a0b14142f24589815e099c5ee8588873301ac1cc41dd8062077205fc0bf17c12a7e0cd8a9e835300bc0d44c3b8282257a61cc3b7155930de0f081a68b9b041c18a83c1064217341e94c35819602420d2c34f07220ce20ccc1cb083a06640d24b1f818a0e5c0b98b1e9867075c618c1130a6d30be24484d2800b00ac2d18537000a0c72544c0c915112e36065837b171929e60f48a7880f301ec03c847283b3066c0ec4c2d818a0eca615c4a506ba30a6243847286df12041ac836e8c0f091c061860689bf2cd413c84de8f0b0fb41f283e90f092a260368a88984f12842194beb81aa2faa5c9c101172503e61e480f8984b0194612492380b6248a612c0ab0109086610c847298470c5419e831c981701a46054c0f826e009405d8103181d2e3e1a78b8e831f05ac0c74b2b82ee2caa610c34f07260cca60fc3a102da2e2a57ac0e315ea0f4a2b9c4110321061e5678573030d2f960658be48a8b0e5c06280a084670db42a28c18845708ac235823284fb0dec13e4c1d8276305a5edcbdb0309306e0638a88983302dc1b68084982f019c0424af78206053457b80ec97ef07ac03042a9820a075c07582a90b2f165c2b14beb82022fdc5f54c1580ca02ac04c4c1382e62ee2608c06b017e022a607c033029a2b422e5c037062a2cca038c1090b9501be037807108e53036120809698170e1404c4c0982b22e125f4c02717d1301e013810d06922fa2602c315084a0caa137c48904dd0e6605f8a88871f0e3c1cc8472849b0cf418a8329063a159c2d84247848e093423944ab82e212aa601c3c101d9300602d805d0862114a576c18715da0f425adc029020e00cc1a68b5a97ff04340718af507a12ff619c833b00b2006c0514bfb87420cca5fcc3a1163d2fde5ba80e29533061c54c80e294f3034453c4249849206ec00c80a297eb00ac1a28ace912301a404b45998b32224409c889697e705ec3034bf1845a08c4064808a97df202417a87f497db04045f5c0d501d52fa6567855701c52f9e017802d04612e8e02e8ba297cb))) (q (ReplayFast.packedGroup 6 0x3a040c6270a5a2c72007c00f10ca1384000866f093a021c5a38b1c801f036c0438001001e197c326866d03420004326865f005a00bc31982ed0b09003e06d80810cb2193c0078b070c2a29941b286508103020433c8a670c2a29941b286848103013c026805100a62b340f7849d010e1404027804d00a2014c58385650c3a17a4109808106d629a431a4213960e185453283650c3a160c04381ef0902084c0d0867281b7021c24080db032a0af42ff8674857b122415e82d317ce07e434642bd832a127406d8087090229dc27084ed0d110ac600084e10ce1036e00082bd0cc5021e0438691005a315c06d869908fa0ac415ec2ff0d010ac600082bc81b7036c23e869881b7036c5a882b081b7138406d4087810e1adc33d865b09161b7c23e8331062e13844324331800219bc17f8686862f0004337849d0bfe29dc34782d303f22f9a15ec669157e19aa043c69d0cea00043318a670c2a29941b2808681b700b435c8c5701b5021e17084830002021c35c8bcd0ccd021e533861514ca00b462b808701b50ac6000802d16da2ab4333849b18ae19a20cac0010cc5037e5518bbc810f0dc4341400f85c618c2000c001001e19fc37181a1032a190c040804f005a00bc02882b10d1622e2007c00f032a000434b8639086a1a32007c00f057a00042708195009a1214103800f009e01440298acd05da1424594861505de299428b4001857a0654000800f0a2201440298697075222fc292845501be0c5c5608ac5010d037e20680de810f0f1421e84450dca1b3c1988086878b1b0c1f186cc875319745608655158a0f8c32b43178dc6111437542bd832a000400786d90dda2b043638b4907c61b42146c359166d0656000819507be1ae20cac001032a0f7c35a419580020f7c00786b30d762b1423e86b1157e0f8c357412d80662c8206fc02d11aa297c1b68a62810f1b1445f865480030f8400785110a4e1a940078001010e1a5c00780df08fa2afc34940df801e1b0c55f84770519021e0438439005a315c06f8ac5025a1b3436f833108821b72096c439088a10f443086ce81bf1b5c22286d4810f10e401686e10dda036c62b8ab50dce0cc43688b490db10006007802d000222fc62b808701b71b8437686c708fa2afc36c4087805a315c0438c9501b61b5455f86c281b7325428380df0c2a29941b88655034219da043c6e30cba1b241b8862b0bd221d433f400180a2014c22a800f005a23544b780010dc2219423a86ed0db2190409d8aae80030144029845512de00b446a800f00021bac36f847d0a0e1b5c31f86150276184a000c02f141225bc01688d5000225bc01688d5009e0134321813b0282271c0ca89f88003003c24784e106d208d423b80db177a2adc30d820b016a073413185cf0b1a162c27c82bd0a7e000404340db850e0a14413400f8d56003c1fa812c801f003c06d83ed0c89036e352800f0c8a0fcc1d480db0da21b1c37083170db10ea636586d30d821b6c18bc3bd0b55036e32283f301b61b5436186cd079e13641d4828d992a22fc36f40db89fe10645a6861b0c2a187c2e085cf159614bc49d86bd0d7e0f3c27283bd0c1e2e1c28183c5081213ec3028447087a0c5c08180db051924ee23e83078d2a136434b418d877a2c8a096c645001f1a940a5804f009a003c006818d0c720c1c346812d023e0b74174802d16050f7656c846307b918862408620860f0c1c0ff800f001a04bc1684897912e252409b893a992f043c4b04c9588fa120c32c468b8d1619fc15186ec84bb00f401c847108da0972649c129188d2a860ae889090af2a8442b81b899231efc647c2fb0f552f6e0a6810317b52bae57581849913085c2b442c189da09fc1604329862a0ca20d9c1b301d531e629a853f182d31360a58bc8982f04dc60b4c39826a035c5f444cd899a14aa618c0d90c212fde19f8c30831f10440c74589847e16225efc37b18692bc60678af0978f03045474bc38822065a56ac11915a92e9e17a87aa96c3212c0d0879e96ab1a6443a8652956b10f45ef44b989722ad45e0454f85860ba2132c54f04c92d4e2b681848afb15f44344a9b82322a6a03fc07f10d92a064088a8110dd2d160ba82ce85e3204417887fe904f209c27c4b1583be06ea2d6c5ad0c36299a134c1d3017209a2578c115031915f63df82610f450b2e2be82ca959b0b841728634958b0ef45a9437189360dc255dc2e317810abe24182ae8b0f022c048848900dd090e14e85870485184e5658aba8957045c25544358c2610d2558c2ad146911761798b60871b0d6c0708af107190b061de845d174e0b043138c7891770ef46264565883211f45628b068a1f143c15f448d8902123221ac2db09062f0a18cc437086a0c6445d43c383ca069a101c20305a105260a48a66865726640a9891e851b0f0c554832b051a159407547b982fe1c6a0d1c03503450f7609287b909ba0f620b2c3dd0bb615ac0b245f18be2175a307c4e50c1d2a962508bd295030b743944a39944e10744fe407f80fe1ffa413cb2f0a111fae192843285f30be417f87ea8ddf2b2c5a246ad876e3192354c30305fe1bba157c1ef055d188e16e8a808b87170c1e3461789da1fea2f9c4ef0be516ae23e8aa48987130c239457b890e2b32214c477085216ac28344fd987217aa1d7c35b075d136e24084db162a) (q (ReplayFast.packedGroup 6 0x23444a814512b512564e988ad028e2512046c14102862302036c06d0119013e235804e863717cc18d402386be008a09fc4b3092a04fc4528934800b0d0c00245ff8de217d63b182dd0ef117ce44e88d1028225aa2f7c72517b21c1216ac2d505c6203a111c217044611ca2bbc967026a26fa18dc9e912a2051c45a41a3850a068a17dc2fb0aed089e4c88a31052a284210cc2270431008e18d80228bd323c441a45df821230e2015c0270056009444d41cb838606fc0e542618eba09843ad45dd921626140af89ee8bb300cc2ec459791ee054c4b845838172165a12dc4b104b50c8e1918596883b040c6348184864702f42c141ef805210741a38322813707bc2a3809a8bb300d401888e28b5b00cc2d645d19232055447245cb93ae245c0a9898e8b73275c0a6898e87470e8c49089f102a626722d6c03111c1039e01380e6897311f464b44b7897212da2d5c5570a863072158c9b311860ac451345958b2a240405588ac8b3f167c2d580b70162221a2d5c8b3015624222cfc0b3017602b44464599935a24340ac89868b2f27542fd89148b2b02cc05688888b171d743d987b10f6e0c843d74585925a251c0a988da8a0304242804583815e24222b2c15312e9152608481848a4b053c60a4505815e02d444340ef81aa03ba280c10d0202260a27ec0990a8e2d4a27dc103022224ba27cc3c901fd13de00487be89bf17945ba8b92874b00ac599423386860c541194085816e14cc29b85470a8230541d280848983087462841cb8982072c0ea81c71429072e2608a0b0396287a260c1c903ae074c50644bb942e071c51044b98396075c4e744b793a207244ef4097830a2bbc04b42a7974208420edc1db0371003e0808291001e165c15344b3892a05142cc413f827a04fc4494495915e225a249c137026a227a107c70f0de2049438d4007847e0a54003420b839e074c4fe4209841e082410542818502230a242c3cf0ba203820d3c1b1064e069a14ec3bd165a0382121c80f0a0a1ff20e2c35f1565069e04a849f053a090c2ca8463038906760ce81a689070d24618447d821a04440898946818303040b68bfb0742312a23ac11115d9114e2598452857f048c15f859f0bd511c649e89a7028222a222ac13b026e252a0efc9e1147a101451d403d807a077c0304453813a096a0f8c1f118a9111e17f8702833f2a0c0cf42138282084c45e40db85aa036a222c1d315e51106090817f15ca0f6a21dc2a309ce13ea005c3cf0c1e110400543ad892a123c3e142f9804a02d4567429781822e0a0d9c3ef0f61002e05d84fb09ee0a5c1d6400985f22e9c3d44007838e002c2a58097000e00240d940f182aa0a440784435869e0e4c6164127824e1522219c3530775109e014802b004e255a210c477168229b21b1c47d160e2bec014802b08410cd60df81c100be008419a400180020d8a01fc001007d107e0008a7887af00042ec435f80020d7a1e2c00115250ed60008a8a8753000453e40238002008a030c00100c10cc624e833082cb02540b2420b91a6082c50143a3954e057c0ab898687130414075414985c605221c0c1230c450956244825486df03645ed436b806e2fda157c4ff055d068e01481a2866313ac27e43298606323a0c7c115031d0c6623683188643125c2f94317867a0ca2183c0ab06dd09562538254857b13fc26f42b58056172a158c36d010d08ae11582e505c61e4a14bc111021e13ea052c3a3073a11ca03aca13014a02841dc83b300ea129c61442878002107a13bc0c3166202841ae82468473009463c4237829a03b2115cb7f0e09084618a833d064107be01280ab0a6501be61a808b044601ba0ddc327170d065602c805708a5028e2728491064e110421385b9070d021e0598c1680a712442ee85bb074e2d0a028c5cf0b26139c1518c33052e10e4624404d92da0504469402f818a2e52016c3450639004608380ec801f0a445f6400d87da14aa000c001002201440168287005e10e400686eb0dc610ec15886e8801b0034348800f0ca60004331867503de084434c402f805a1a740ca800d0cea124c352869108ee003c32982e104c212e2007c001009a01440168277010e00ba006c00f0d2606540f786a508f213fc28383a708f2127c1ab804d00a600b40078369076a0a1c006800101460044028861d0c2a16ec2ee84bb096e10e4115838910fe0c942fa8433046e06ec488422b874e11e4000801100a208e411e85f503722202027c4710701003e007804f0d5507be016869c809f0fbc33a86a509fe00b434e86950d2e1a041de827909e60f5a017c2e9045500b633a800f0d56014402782b50d4a1a6435082bd08720c1c34681ef0992130418b802d005e2c120f7c2bd087207bc3408b07165e30ca15ec6990002004402882bd06621a6a15ec0010cc60044028842303761a0415182bc860f11f400086630bfe000433182f70c8a0fcc1fa83070d250cc60dc85de862f194c2d68b54857b06c42f741f3879e28f20f7c1f303dd083e51188c3041e27f2158c1b90c050a1e00786aa850304ec4d94213850a231a0f9c02f05020a0c4ac41ef805e2804143896281b709ec0f9400f801e1a92043c001009a00b40178051091607e413b822e801f036c043861514ca003c15885f881b7021c30a8a6506ca021c30a8a65001e31bc3444087977a) (ReplayFast.packedGroup 6 0x2d8430783bd0c1107f63d187e10342217a06dc2b90016036c22d827481b7211c2388854801701fc00582b90806149c15f8b0904d60b540fe884301b61f4216ac4a51591002e005807f08f60bd416f82d50842219c40788530b3a1972005c07f08f6122c1ae82b9070607e414489cd00160bd641c82f51081002e1d6836909d6144c314862d0b9e14bc26d83cf08120b7c20384eb098a1a9c351800b10c5136e4358b4910a111ee03f847b09b5036e27080da898b13ac5b386151692299463687b283fb07f416fc7d316921f7a0fec2d503f909d6420879d0fa20b7c24788450cae09d2182c52905da288a17ac35d09160bd41448845100a131423b830485eb0bd4422445b880614a416d82ed0842214c433865d023a116c09184e3101d116e1398b1714451086210845a857f16fc15c427b85aa1f2c16e87de83fb07f4429880f04f60afa0fec4eb16ce18545a48a65100e145c0fe82ef013a2ba206dc80501b61ec226dc839108a206c42084d38c02136c2fc447b8cbe134c536862706c214b455d866a88e31e8c434847b0fc20b7c20182ed10de14a45e084710c2a0c1456588110c6e0474271433d867a2882160c2c110dd127641583a7103911fe4628c3b13b10cde010833688f31f4c3f982a310a10bd617a87d088e30bb4139857d14450bd65b38b4905e9116e4278b4910810d9615c82ba85eb185453287f106ca1ec2160c2e30fc10aee12f83ed05750636172818c85770b0443782c1108a0aec16082f4876f0edc1ed43d98f7a0bfc3fe43af8d5a243a160c2bb05820aec5a488290c8a0b8c3e842bb90a6215441c882b057611c454842f5875e20d2160c8370fc20b0442342bb85c61f4a12cc4ad04b107f63e980db0f6506de0fe81b685730fac12f413384be0fac12f83ed026621bc4078853108a20d45e784f6826704cc1ec8807100a0ebc401413380fe0b7415c812302660aec3f8413385ba04cc56282f50ff50ae6415883908f231dc313852d0b360b7432182b908b6142223cc2f50fe50f6640b881510262a041ec44718c4e14b4583884a88c7117c42842bb84fe0bd415d445f86e22a8c28543d9963603821dbc3b718dd097e42d865904be0fd44248b1b10760384416405184f201421afc123060a11641ed42c1877a0b0453543058a121854565812307b60f6423184dd0a1d097e12f871c857b13cc15e42c19586318a12fc2c110b9068623f81a105162c2421c825f0b0221d212ecc93060a15ec5ea825d06bd0b06160865908e2117c42d4471860a0b2c08e867688bf20ec275845f0c2a14245b3845708e1117e2758a650a2612743e083bd0ddd014e23c805285830b0440442bf82460afc22f8ab889ef048c45d42c190ba13dc41d87f50582212206fc0df18dd07fe0ff8c748cff2c942b144a7894e19ee1358c428cf325b44f58135138114c658889d688e314c43f1445588e211544588135113119de41d885d1092216c2758b68813700c404d467583a611a2339c3290a02253a338c1c903a6283a336c351180200f2269c84109a6219a335c82510a62b4c42245898ef21dac3b68b190ecd1256335849489a7208458c884e898b211440282d70fa11306336890288df019c034888e88db284c26284bf0c0d11a6034815d0b1110ce234846d09a508165d782cd040a008a068c0d1099610ca235c46b08de134a10ec4c1043a006461b466f935a24340ae89f08cdb268c0ae89da8cd719ac0a8814d133519ae4e1815512e90e2614883888cd305c428642c182460b020d6c21d0359199e06886668cc7032c3318c348ccf01bc11186638ad20df21b7c0bb06dd13f627584ed0e11095e05684fc836f06dc12b465f8cb61f6c561862d14d919762478ab88cb71f4c56987cc8cb3216c38e82e30fa90b6e11587270f420b7c3ef42d985b60b643cb82e5101d0b6e38786fd05b61c9a32bc4ed0fe1195642d880905ae1f5203ac0c500e9194e2518c428ca32cbc21d45d389c2174c1518b648c9f1fbc15187ce85a30c44168464d96d61ff2322ca710a15190e13f827b0f8d18e631c89628c832c4c12344f797de217219ec28513f90bc650e823b047e244a007ca21131e25740078a2485030a044ae400980120bc427b432d862a0cf4196463f83a612ea0d1c933132a267c4c4898d0686068a31cc141119517ce2f9895c8c6b18d447c815312e518d60a7814d11d518ce0a58190846f036411b463181ba2dca12ac01904a912e608484b881e3040c0784237820608da27dc477190510ae277842a81df04040774329821213ea11cc0b304710bde648832905ee2042126c9f5049a27ca2d5c0cf07710cd621883348007000c5d541e1816e16aa0d6c1e10359165625989d68b0702c405e8916809b01344f5449395fe124c2c189408a0b14142ca4145828a050c44f42d985b20b743d0432b865627aa2f9c1411185069e17e81a684b72b9c12d45058172141209dc13b027a234a2c1c14111550c8e2c183228acb17cc318814f0ac918c647d814d11d918ae28f84728497092c306415b8c5626b44c3815b13e118ae31589c502aa25da315c1511679188e0e98ad08b2f26a42cb814f029a23a2302c221157916662cc860511fa054c4bb4613947228ba302c14f029a23ba2f9c981121205644d545b98b7226ca259c95d026a26ca24ac9ed1302056c4d5408d892a)))) (q (q (ReplayFast.packedGroup 6 0xe64003819103fa11c415d83e1176206ec2fd83690ad211ac1028b81178a07fc11f803f08d2099c4d289bd0b1a043c00241fb800e03340e6813517be0f8424381bb09a9073609a82e7000e064412e813e80030064009801703f60002091c1230ed904d6174825d000e064409f820704f609a41f0837b06ee2ee415d81fd006202c4145852b18e6146c25a8471044608641a38205047e04342308ba9039a272c4d7813512a90a2e0c8826484eb12242518bf1019609ba134c52704c9098e1858ae684bb001c09841fd83fa2412126c45109ad08de1ca85aa844f2cec1264205840a0afc09c8143126d08164e9895b026a26c20ffc1d3039a27fa0d0c64906c6192a07ac39f079503c64fd83fc819b128c25283fc817b0bd44c24007855a001a01fc35d04e9002e51a8295142d001e003800b07e605c40b582370016001c1e4817902e20f9c1f980f500760f8410282f0800f00fc003800b07ce033417480bd173a2b5c62340bd819a001c00582d307e60fc415e80f10179033601f800b07ce0fc400382bd077e052c1458b9d17462b5c0b6816f046a19f4113896d133228fc48f8a49138217940588268807f002c1f3803f02de2b5c0038923019a09740ff81a10599097600582bd07e60fc4148403f80160af41f9800705e200fc05ec0bd045a098c14d8a32807f002c1f083f307e203c416982db04ba07e416783f1023a05d4095812909062f54250803e85e3002c1f882bd05230ba4148400780160f9c00342c185e212e2149c86b0fbe0a8c3fe42638c72278205ec9e10286258a003c2631746001c00583f115ae05b40b5816f0b56068415e814b044e27044cc891f1466288c51f80bd01b208fc1c4826994e62a82131c2bd00160efc0a583f307e209a40ba817102e60a2c16982ed040e03c44f08a21146a265448d80b9047e258c0a085e51196158c112858f14020734131428b857a002c1f9826902ea0fc4149828b0aea0b6a149c00b07e60fc415e829184f60a2e0788a3284d30af400583f3046e099633c827b05b607e4167400784d2248c00382ed040e002c17482d3057a0fcc25a83f115ae05b40b780f115d2080c4dc8a21146a246c0dc80af047e18fc1328aa084d3002c00382bd07e609a42a7807f05da0b4c1f8817301e22ba448d8a21146a08fc1ec87bb08be1eba134c00700160fcc11bc00b05a60af41f880f1045b2c3c4f040f180fe0a2c23c864510d631f422d4007896a001c15e8ad702da05bc078822784f62dec16d40f19466288c4e0891f0cea28fa003c2bd001612d41df800705b627ac5198a23044e074c05c817502e205cc51f8999123e03c411f867e844f0af416d867883072e340a240078912081c15e800b07e612d40a583f1044e09ec32c82c103f208b423e823716f604740b88173075e12144f08a35123626545108a170172060c0034237968a09ea113c2bd00160efc4f58a33144609a42c6855f044e28fc078899902e219e2113c17902ea266411b89c0828f0a441138997052628620a2c04d028a22dc0a389528843281c52d84e914c507be50281ef03a229521a1c105084107be52a8a0503de293a19ec2f1144a283c1208916801f003c19e895c83330d0c4bc819912fd0a461138291051e262a279c431162913a60e881ee89c716b447f81ef120d136e59c8c2f03810aa614884f50551131642c8bd70fa9120e03f83af09c213b4241435d86ba050c62742bd80160f9c15e8526817b02bc05e891c884f0d341a28a42868f0864213432986520d1a23fc2d509ea11fa25cc7a90f4a1eea241c4e9100111f62708616875f11e403f83af05151086148812c87270f9c0054003806615b42b8855b000614da0f4c0c503d10d1e2808673020e24aa15cc2b9090629841a38a56868725ec2f2894285eb228c0a08930832b19b42188194857f0bd44d042bb857e108215cc3490685042e08582bb069600c429c82b9068a28da1a5c88b11b60504481410b897211f408541e9872607a2085c10b13b9067e0cf822e8217042c087894e86870d0c1a58a5c890b076454f8aaa89070d141a68a5885ab0b544f3447b806600c4473447193c626ec09a896488b71ff43f987ef0c8a1ffa086c45b129204344f3446186920d0c520445b822204244b444218aee27921d6c8cd137e04dc4f2435d927204e44a342f5827a251216fc40509050b564b48141119d0afe15f8139028624fa15fc9ab027a253215ec3f300150aee4ee89610282232215cc3490a710a2e327883284eb26d44af813513b107f646e813511e907b642c87e50f4e1f243f38c3d0fd107a61a783b8837703246448bb083430b2c17440538952014a06dc3cf0875002e06d87d101b61f7c00580db0fa60384561861f169a1f5a005c00b01b61f3a0cec60f1796182c22c8c8681b7002c0ce80db10522114171850b0c2a2b2c41c890f191a047440283090595036e06d800b0576068442980e10baa17042e7886b090a06ec5c3860f0756218c1928439184e219a06dc1a100160aec5b38615159603841718851079e036a0d0c00b106a002c5b38615159620ac1de850308b2118415e87ee833b002c15d840307ed0146028883e81b7214c3f986510a15002e1fa800b0572036c20182ed05b6149c1f08b09051630ac0f4843903da067450181fd04ea1f443ce81a1107909d627584db05be) (q (ReplayFast.packedGroup 6 0x19141f18768840b1dec0fdc0bd07c607ec1028853024220d424d890f158618b453d87fc840b0814231882a840b07fc322883283ff13842fb8c4083f721bc42a8b1b045d07363ad82e50ef103b63ce82e5108902f62078053080212940ff8c430cf602f409881cd0bfe2a040fd80ed10a507ee16e8805100e2b1440641cd840a07ec3bc81cd0ed907ee0fd878e840b0c3c17b84710c0a115205ec401094a310c136867b091207e454a80bd05a2007403d80dd035608c45ab83a30b1107360e68205158a17dc1af8764840b1e0443d878883ff07fc176826481db048407641ff988a0bb40a240ed81da2b0c31687bd06060cc440584e110f907ee113878c81db0f6c2f5835910ed037e43d862102421daa051c75d0f220484172862080a7014c1f680df10ca014c051874b0ea61d5456283e70e85037e06f83ed00a5037e06f805301461d6424783e703fd037e02983ed014603b43a680df0ea103b602983e7014603b402940f58e6e2b1439640ed88ee0fac10c873716321d1a051c39300a703b402987270e36028c3788715081e0fa41f280f48147028c0fd41af87ca2c6437a40f5977a1854565861d0b760d6458c83db01ea1ce2051c40f01462ef430e86150b762b2c5328c6f0e6e0d6458c83db0e8e0f8c39f80f589220e9c4fb814f0715028e39984d30ead014e029885300a61de410280f50242014c4128359081e0fa41f283db106a21142eb85d509220e9c2dd859301460e1c5ae8863064a1ef42548437158e06bc3fe845d101d081607a812100a620944378359076d03d64358053840a08845de861d07d20f94415881d093a0d5c02980f4844321445de861514ca31bc42a4205845a103c5de861514ca2b2c30e85b508ee31bc10283e907ca09741118359044208dc1ed425d824218dc48783db06b221c2102c22f0f0608141ac83e307b61e1c1d3823793ee04dc246422f824218dc48783db06b221cc1f18878845b1ddc090882306b20f6c561861f04532aec3ee42278f062c643c542238efe13643be4221874e2c643c24219957e134c395421387ce0d92102c78b0f1a1e3c3c18b5f08ee2cd43f041ff8e9e1cd4146874483f71bdc37986f909a61bea0f7cac70e05030e061864083db1594125849483b70754494415b8b32092c0ad41cd89c213ac3c441cb8de20c0438341c58ef20b8c3af41bb83b6136a0dbc413046d068e13f8c84834312b40db40858062021204bc0ad012d066627785c28293001438e410d821a17d20a3c1791791050617d86f0826b1c6c39086f10e320c8438b4133800e0642086c40307ce04ca064c0c90376161a085c391076503d6426882b1072213c0518850819b048408f8806817b0e7425283970c0e1352046ca51080a294a01fc7ef07561fe2015c4bd0985002e1cb83b0800b00ac0028bdf05b602f400580cd055a001c0c88bb9007e07f404684c502fe26940ae85bd0a3a278a002c0cd017a002c015800516f607e428f8bb107c103c633884ba817b00ac17682290442001c0c880cd001600145dc83e106ee2acc62d851b0a3e12a410181c101790336005802b000e2ee40c8852701e20ab4066822c81e3149c003819100560f841bf837b06ee0da4005800517720ab4188822d0512023426283ff077e16640bf83c9044d03360038191011a13140bf866e817b0ab42ca82c10459002e0038191005600145dc8b7307c20dfc1bb80dd017a14ac00580cd055a03c41d18575011a0b6c51940f1858e18aa066c00b017a14ac003802b16e6037400283e106ee0dfc0c88bb907fa0a2406683a30aea1dd416d826115120c12066c3fd05120c42005c02b000a001c5dc80bd0a5607741f0836916e60374069801d06ee0dfc5c6819105a60b0c14d82ed18b20e8c1918207044a0ca40d080cd18b612a4635844d077e0ae40f78421055a072c0e0800b034503361fe80f507f502f6003802b16e6037400e83e106ee0dfc08e807d000a03342bd8bb118b22acc2b482c705b6015c5c081b9028e1fd400387610f2a1f143fe817f029101e6442814111ad00ae0158005017a01e428e82ca817b149c03c408d8ebe1ddc151876080f3001c0c8802b0925013e1cb8afc805702f40038191000a0f84078852b18e6149c28d848700f204bc06e857505920b6c027810d0056315c16a84cd163e131c1fc8427011a141423d831b077e075457182ad08fd03c605e800703220512076c1610ee902f600282c3000e0f8405e852b01da042c09a8007000a0f8405e80ed021603c4176410b839a0e541fe84b1173503b605e852b05da0f84245800505860b14003801d045e03b40858135826a0ff2085c3e101e3122c5bc40ed839a0e545cf81aa817b0bb41f0848b06d2081c00282c3058a001c00e8b0d019a30ac62c81c5039a01e41fe80f107f2034c06e81fb04da09dc264821b04d60ab415c80070322167c194802b077e06e430185d9021607b425b853b0a6e2b3c2bc85410ac207fc0768199017907fe2ee84e318ba22c40af88a083db2c2c0bf875d0eee1dcc3b88c3d0ec1042e00381910b3e00ac262876f021607b41a585851392055c10941fb88662f74117407b80f604ba096c0cf1519002e1a1800b025907361bc837318b104d65d98520800b04d4173825d000e0644002852b04c900160e6813505ce0b6412e8007019a07ec6398663096a) (ReplayFast.packedGroup 6 0x17c02d83c5141e00d40e18b09094a134403680f716e226cc48b8b850a9603ac29b413582b628ba086ca210212275c0f189fd0052015c02f805b078a283c01a81eb145e230c086813502f205d40bd898f1366245c0a0815b869a28b20a0c0b30386015c02f80df0a66303c11c854714560da42928383076504d64eb810302f2263a086c10913ae230c0f189fd0052015c02f805b078a07ac0e1814b144a043448b813502ee263a09ac14b0386015c02f805b078a07ac0f189fd141e00a408489d7118628940868917016628bc0818a2d16b61584042811b82e626ca086c0b3141e00d45178065181a152c51681110c5d042606f892281ff0e5c03a40fd81be000414040fb82d615ca07bc0b3015a230c5b8891681e303740b380f681db017c0e1833306260e92069cb9312b901ce03986f0813f0b5c387407382fa052c04f85cb00e62ee42f9407392ba05f404f85cb0b72263c58f8a2b029601cc07680eb1726154c2b780d30315039e51580d3880a28b2050c3491459027e0a5817d013e02842ca8b730be5028607e8a2d01420f24514833f006e027c0a580eb01a626cc4ae80fb080a28ac58f891702ae2894155854f1442288c14180e701e22a7410540fb945a02841df83c91452257401380fd067e00dc07580fb0a7103f605d80b3015a28ac4618b2b122d03ee05083bf008628b2069c0a1079228a41df809f0296053c0a88917144a0aac069895d145a0cfc01b80fb0302177a07dca2d067e03d606b8bfe81a728840e180f103ae082c0cd81bd049e28bc2178bd28143027c0a580fe813f28b40a5817d002e034c06e85951366053c0a88917144a03b40508397074228ac5148405006e03d45e480fd12ba28b402a809f049e03c460340f5945a0d244ae80d301e9028606e89b3029e245c0be859512ba034c00b8a2d0296028402a80c5145610141a480fd01eb0efc5ff40ed815202ec0508397145503ae084895c80032f945ef8a8504fa122400040e981aa2e5c1428be281c3196c3e840df88220062042c0d9052a03aa018c065006202cc0128085030d03360ab823f012d02060748080814f0b842784077969601dc05340c9958614bc2e286370812101c1b78aa88147164c0404095864e0a72047c48915290206273829880f3060c1324019881a006202cc121121d014e223870680330f7c00c401d89c213b43864019803a1c9c00e808107da006437983ed035e1bda00cc01d0e2a0074040805307d2016400c871b0a462b9c17783ed00f2129c37e820d0e1d01e629182628033148c24084ff09460f9456381ef0e2e1c6c38c871f00320d5c569841908ca1bf202cc3e907da0f9403c8059011e1c4c3808add0e150166251852307ca122402c84ce811f2c64384871115ba1bfa03cc52307d20f945638703011e1d243a0873b0e16126419381a701d206c403c408f87d20f9438187170e0e1c8438c81b10855016621c8134803b0074412801d010201641f6877880f313740cc405980a6020400e852307d20f94435884510a620d427280e102420d642ea85db0b822b7c02c880f04861ef425387fd0f420bcc0f84059908a0ef441a87fd01d20f1c2f48ae7158e0bbc0b287bc807b055c4c9401989122a5418c81bb004200641b3401d8102014c29183e907da128c1f2801d103a1d9c40d881904ba04841de85d70baa176c56185bb0b8215ac30f8b7d0f32122425384cf0f5a10e45ae8321103e2b9c3f682ef0a79007604080530a460fa41f684a307ca120400e8131012a0d5c064803d15ce01642448275094e09bc5f980790f560e043d94059819a025409884a305d60b6405189a5137e30442c3808f11ea016402a801b002e0e1407d83330c6900f604a8131094600f405184890ca6129c267860d087201e42c540c9821a037c3b64079819a01e204ac80305ba07ea03cc09500f22362051c13102820bac16c80cd075a26f41b688a6807b128c064858700b2015c126401d855a128c00e84890ca609d4253826f152a133c28c843901fe01ec05183190896046c01e40a38c1a162c07a858903da165c04a815a803b05040768ac705b60074051814103f6025417681c482b70db44428883029a221a00ec01d065e2a94199805900be0d4413884d682831db40e680de81db2b1c07682db03f60d5c0fe841b092e028c0ad84d70872050430c85ed06c20abc12e879e82b7314c07e815a83fb037c42640ed814607f417282e301da1e6c3cf87d9064e025424f838c83fb143459381fd0745028e05187b283fb153c19541fb81be20aa0e2c13f182207f2091c0cd02461d8a0a0c7f10fe60c843fb40f590521fbc415882f0be22b4a040c08100a6103c07a83e707c61c9c39482050282129c38186a90e6214520a0c22b08be1c5a07ac0810e4e02040e281ff01ea0fac0fd40f583fe05043928515090203d20ffca810e6e1d4443d874681eb03d439741c5810207141f5872903f71cc410281fb03fe141a102c7330e9a2b0439e41ff95460dc20fdc73b0e722c6439541c580a602042078401094a07141698c3f045612246218b890751071639484fd0e62142430a8a65017b072c28b40818806084c0fd81c5017a07ec040886f10a62094090835907b62b0c31683e30c9a20d2040c20500fe13841f181ff105620740408c64840b0b8c3ee41fb83f602f410287790eda))) (q (q (ReplayFast.packedGroup 6 0x1512027c047009d017605d80b3015a29244698b2b123d01565198a4b0792291c19f803713d604441df8047029611d431185bd144600ec56881d71499011e132814502e218c201fc91f13d628cc00180470296053c19589c100ca286c11e80dd1496009448f81dd03a627ac08780b90c4a13e402e8055148e0cfc01f8af90136100c2de84b500e5019606e8a4b13d6000c032807d004a074c05c84f9148e0dac2a08083040e06a4104404780ca01f4001810f0172061404b856f046a08f429f8a1b010607641044039820e0f045228a4d06820094019809f144600e410885cd0b4a16842d7832d062e108c21284430706286c0508046807300cc5268a450782041c04f8a230682009419280b50b5e171c1e98c5f089214cc059803913d502d604f8a230682009419683170846109421e843f0706286c57180a1849202ac48f409f8682009405a81d50a6a14cc57185670b5e084421e832c807300e41aa84171535027605d80b9015a2924511891f18220e642458375042e0e3c12380be8133087c1e14093868a2912048c1e1172100fe01b833f007d013e00c871c801711b4005804f072e0de40614085810a04e40a1893c811f13040a8815711e5023613581f518cd022e0908636810b269c09e894a80c307442ef40238946023a009c0130045012600982868077004c20f403980260f5a00ac0610027012401c863d00260054003812e807318f400280390076022c04286468117001c31e408784be1dba042c40f0b31012e25184728093012c0248bc280e70e0c1dc4071892231ea036c72505461c12035c0070e45016e13d80418e4e09ec04f827b0e0900fe08780b9088900d604689f0806309cc001402f854e038a001c02f13ae000c2b9402f80060024039400f885a0e7c5d2400981be0012001c003122e046c0018917006a28ac00489d7005e230c05980310a7e28b4007898f0206052c06f80d9026e021c1b4843514522bac5f04035805e00c429f800913ae00d4158402f945a00244eb803f14561014017403f8006245c01f83bf145a003c4c783c11452289c018856701be10d4610802d86d20c4c016402f81be00bc01fc003122e3044516800913ae003c4c7814b006a26cc16f837b145500d600180ea8063000c48b803100d615bc516800913ae003c4c7810302962f9451580bb080a0622018c56f0012275c0018917118602cc01881730a6100c600489d7001e263c081814b0309003e0368003801e26cc0ba800307e60efc00489d7006228ac5c688c300ca28940b8898f145a044400380ad0296025c20e82ff0e51000e00789b30012275c0188a2b171a230c0328a2d0222001c0a58257001e26cc0ba8a25000e024c00180df07060fdc12d870315ce09040df8a0e806300244eb8a2d000e02b40a580df080a0d2423a802f877e097a007c11d0012275c056814b12ba165400780298aa615bc2a4400f92ba002403889d68013052c07d898f02da05a44d9816f144a003c0048a0f145a0a5448b8241077e041c1e080851452158c2b0857f0a9a22440208583036a28ac21181a48013003c1df80fb131e05bc0b68003001200a401081a108a60cec07b8a28805328b407d898f0006041c0b7816d001208d448b81691366052c0de885704b2080460d88c3060e152c2aa8b9112b9002600181b902d205bc101816f144a000c0df8ae70011006e1a884f308620cda007c169136605b448b806901f6263c06c816f144a052c51680110ac215340078a2b0b06300c6068891013228a4507823507060cd40b489b3029603ec4c780d9145a00442b0854d02da245c0078a2b0b0605bc5128069181a283c4488235145e2d6c0ec89fc801f052c0b489b3145a03ec4c780d9002215742a9811d01be2e8c07e80d28007006c512895d145a000c4d98029053e070c0a58171131e003c06a81e5055228ba00dc00302ea26ca001c10d0036000c1bd802f122e047401a80df01ce097c25983bf015a2bdc09a402f8036000c01a80df073200bc1bb8031074202fa018ca2b094e027401480df106209441298a0f144a0a3c01f87f4805f01ac1ba81e9177e00ba00dc00306d20474014814b118604244eb8531021e021c29f856f152d000e01a802900ae017c0a580df00b6077448b81090216275c056810f023a070c02b805f1456028400d800307062e142a58537004e257200dc9d7118614c4018400393ae0244045801b06660efc00181358792263a001c0ad021e03645d580030ac22eec5cb8a23044a27f202dc05b00ae037c09a819713ad04d601a80df086a28ac60888c3038605dc4c780a1181d043608489d6806b00d4082c0df07c103de1e08a2c80db05dc48b4035805203dc4eb80fb131e041403688c306d228a45138035015605b448b40f780da230c1b48a290052070c08780b3056a289a075c173122d01b61b48a2900520dec5158a2701d601b44eb40eb945200a407d898f020a00d40b6858280db043c05d803583860ad2014ca2103d604d40f189fd0052015c02f805b078a283c01a810913ae01b451580bb038603ac0a5800715a101b6086805f01be09f451081e303d604343098a27026a04244eb8a2f00ae017c02d83c5141e052c06f838300da0eec1b480f714520c5418f8bf881ef2884086805701be052c08489d7151a01b61c181e303d604d44fe802900ae) (ReplayFast.packedGroup 6 0x29240b683970826178c03a4001802e00042de8403001626644b680d502020054525800b133200441e08a47077e0004524834912da040401380330aae2b3c00c8a3301d207240e981d71406286c5118a4d033610c4279800f0132113c12284728033002c4cc803312da009c0808a4b000229241a48557159e00441e08a47077e005c2de84031536000c0ea81c7007d00465258017000216f400c891f0806002c4cc896d01aa006c2a8855b0022056456b89c08037002c4cc896d0202035400b8403000216f400ac13301c5000600c800b133225b406a8101000227ac19580790051000600b8403003e0094523834f1496002c4cc896d01aa040401980cf025a0ecc243836900020efc1e68333034a0e6c5228313094203b41d2831d08e600542d081190ab228cc07281d303ae2c045118a4d042a2f12000c0170806002c4cc896d000218cc26f4001802e100c0128a47025a033c1a7800b133225b406a81010066006c000804302d22a1c51981d303ae288c2658a4c804b007c00c80170806292c005899912da03540808033067e0f040218025019e29140028a4b001626641e0833f12da03540808af5175a00bc1b4844918e22932012c96d00162664195807909bd007e0058a4b13320e4452383c1070625b400b840301aa040452283170b62154c00280e28033005c2018019148e007c52485bd02da2b5c4e08bb9004a234a00fca4b001626641e08403163e0e5c4e0801f02da2e2c07f88d306a600e200fc96d001626644f580790059006600b896d0016266400c801f005627ac2de8b1f138200b60a684de8057005c2018c1f02da0a5c46989c100560d3c07f402b94920096005899912da0404012401f80320e842018a4b001626644b680d502020efc52280e30aae150c2d4801f149216f460f816d18c2234c0318c18803f03141a78c21005a0eca00cc045003e16f200bca4b0016266400b802b0782291c00c801f009a304c132401f92da307c14b801e808b01e458f8413069e000200cc02b077e002c00c891f1332013c01583bf00890066005832b0032021a022c0df010d00ae00b8a4b001626644b680d5003600ac02281c30c22011c5ac832a808f052c5e38046808b006c525800b133225b40808027006614e2015c01b1496002c4cc896d0202009c01985391466292c005899912da04041e885c70b92156c2a980ef05422ed200dc0931495005e00b8a4b001626644b680d501262ffa00bca4b001626644b680d5020200cc0718557002e2fd45224017801626644b680d50202038c2ac85b314960f0452383bf008a0f5400b89eb00922fac02a8a3318be074c0e483511446286c1cd801b032a091401540558296015452681d515aa288a02ac00b13320d44060891f009f057c6028a3e8093070c1528b591465005e005899912da035454c817d1496002c4cc83c1148e052c195814d02aa0e844e08a3f002e2c9a023cbb90099010e0028be880032704000896c805300a4071403f949a29bc50d403b82da2ee200bc24b049e005c001403781660274469401f82762702000c0010275005e0e38a1a8017002c0b58017003e234c05b8af11491007e021800a802f292c00b88d3009227044b680d7007e28cc0898047003e291c01b833f17d2074c0e78a23035a280a00fc0491382035c00580c7007e28cc0898047022a307c04981dd17d2070c0eb83b51499005e01f8a331496044c02489c1001604540b58017148e03e400f896d171e2924012c09106da291200bc03f1466292c089833f004a00dc00b8acf0aae01244e08b9112d9005e02489c100ce011c01f8a33001604540e981d71446293400b803b14910126078800a808f002c4b689c10276010e063818e807f002c0b585e700ae2a3a00bc2331489002e4f58047002e292c00584ab028e270451f8c4d0086045c088891f00d203340f38a22801727ac5258111009e16f4201805d008e28cc005803f138201240bc8177147e077448f8069030a095c06685710706288c46f8a4d18be1a7c60540498016011c378403f802e19a2005c017029614340a589eb009e100c2de8a4b0126011c4e0814f123e2cac00588d30c7600fa021c1770de1005e4f5805d008e0efc1e48a4b148e044401b833f12da009c00b804900aa234c03080430a710186525833f006e27ac08884030b7a00fc0058061123e0da46128a450a82168c611403f93d6292c2de8a3312da0444001803f03a60be458f855717222702030ca3312da009c52580d1149a317c0eb8ae280ab005c519896d004e292c1e48a47067e00dc4f58111077e01740238055080616f4595891f06f62e344e080d7029e188c51180d118be2bd202aca4b067e27ac08883bf0b4d012600b896d004e27ac02e80f300a9005e00b8065009218c44e04049809225b452583c9148e0cfc1df804701e9012600b811712da292c1e48a47067e00dc4f5805d008e16f4065804906f62e3452689c101ae018400181d51915018608b80cb009229344b6821d00c2280a032c01714960f24523833f13d60efc02e804702960fc41f384750b7a0acc13e4017822e25b452583c9148e0cfc01b89eb02220efc02e8047002e052c0b8817902ee270451f891f08de11d406b80cd0b7a288c01d8a45149a00bc2ef844915e9005e02389eb009e16f457089c10de2053c155891f002e)) (q (ReplayFast.packedGroup 5 0x269200cc70f000e00943938c8100321c6a01ac191000f001c387801707e60fc438b871b0e4e1ca46408644800b037c00285ee800712d400140338082011a011c023008d00c60258046805b0234023402184aa011a00ac4b502c5004e2518046801b1224023400b81ba01ea001c1050006058c563400380061ef400684af1592000c00580130f65002e005800c8027003400187030f222df430a8acb011606ca006c0030e06003400980df0f69004e00187b3008e11dc00186650cc21ebc248835b07562d3c22085b70bc217f401283870716101c205807109f60fcc19f80ad0222076c0c687b0801b000c3de400b87ea0092001c163002a037c11a8033006e001c184800d0016080c15685ef038228d450b82410476246c00180431736077a005c037061214842338049046a0054010800d006200cc06f812b008a04a40b4803d005a00d41f0823f0026000c5ea80890436002a01ec235173e2e6c0df833c806f005406f804907f100ce06f8148802b00c406f804700920fd42578ac9002a0bbc1568235007e0094019885b052607cc4224033977a00cc30d883b0fea1f542c9808080672ef430d8615159600dc01980e0806f1fc401b87f28067173c01e80db00a100c611a8033006101362578ac907c100ce115803280930f94002814907e60fbc02386f1032217bc15689e116161ee456d8716802b0fa400a404782c201ac012404582e62c9a010cae717fa0cec19c802100be2e640de833c805b00b4486404382da2dda020c30913f500ce1768000805b249c2028924802f1c64016871b0e521c9c0208016805b1c9c016871b001e18dc561861f18fd00b60198727081e1c7439284e5079e0fd438b871b033a00b414e84390fd61c8201fc725000e00943dd87fb05fa21ac01f8bd10c4e14b4114403f90da21ac00380250fba2aec30a8acb000a0fa4419805910a100f60d8842880770bb416d800080632c5c018403989c20c045b581930c52054c0514037877a13941e78bbd14ea032430f4033800e0ba40208000805300a44be890302be276a017c02502fe2122016c4ef012900ae260808f136e053c48c40298ba2054c01e400d801a2b9a013c0530e51009600486f0803f1bf4393870514ce186c2c887070e0a09e403680a70e3d006e30d85cf0c3e13941e7843b01910066092850b14fe185456583dc802f13ac1de86ef0c2a142422b8459166d00561fa8c6a80230214238400f8246083a005c1f7033d0006000800b006e27aa005c0010152002c48f80b1015602bc52488d31446104c0078011174606da008c66300de085c1be400f897e161c1ba8666801700ec00088d3016e) (ReplayFast.packedGroup 4 0x90e4e1c9438d800300022b1438c40018006144400284030a4e0002002c71d07ce000c002800b0179001600e80038e52000c00b870f0e360014012800f07de1c5c48785db15862b7c30f870716c6068a002c0030e520fcc00b40038006007a000c0010076000e00480df0006013400180050e062edc1f0400580060e0c15b8235000a0ab4293802715620c440a5817502de05e40bd89b913c2265448d80d9015a01a40938c0880071c7438280070006149c18483f30aea0b4c0084003800e000c38b87270e4a01fc1b8800b8c4e14b463f4003800600ca003c2ad000a1c7438280250322001c4f08b0b0e0e0064392800b0e52000c0098ac703de003403b8b3e801700942e981cb080a2dbc22c8038800f0644156800503f200542938c73001a004c011800b1772001c03b802d00ae00840d5400b804a00a4005802a80331c5c0bf882c80231c9c392871b0e32006c28540078062029458940018002001c098400185d2000401a805b0032001c0128037027e0044207802f134a05745dc8904806f001c28e830c806b0ba401a84150003016c000402f8032001c012817f006e006400380250caa202408f8007026200641748191005e269201bc1490032001c012817f0262048402d82e90322)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15597 : (runProg 6 (evenMask 217) (s15597,get4 s15597 0) p15597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h78 h91 h96 h106 h109 h110 h111 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u108 := (R u122 (R u110 (R u106 Z2174 106) 110) 122)
  have u98 := (R u122 (R u110 (R u106 Z2179 106) 110) 122)
  have u74 := (R u122 (R u110 (R u106 Z2181 106) 110) 122)
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have good : Claims4 f s15597 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5500 u91 91) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1065 117),(R Z7521 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u111 (R Z2453 u109 109) 111),Z3830⟩,⟨⟨Z248,Z6425,Z248,Z248⟩,Z1299,(R u53 Z2761 53),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨(R u4 Z548 4),Z6934,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1572,(R u57 (R u53 Z3116 53) 57),(R (R Z4760 u78 78) u109 109)⟩,⟨⟨Z767,Z7196,Z767,Z767⟩,(R Z1973 u98 98),Z3530,(R Z4999 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5594 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1116,(R Z7642 u64 64),Z1116,Z1116⟩,(R Z2585 u58 58),Z3879⟩,⟨⟨Z329,Z6749,Z329,Z329⟩,Z1396,(R u117 Z2833 117),(R (R (R Z4458 u32 32) u96 96) u124 124)⟩,⟨⟨Z603,(R Z7008 u64 64),Z603,Z603⟩,(R Z1736 u42 42),(R (R Z3259 u123 123) u125 125),(R (R (R Z4833 u32 32) u78 78) u96 96)⟩,⟨⟨Z882,Z7295,Z882,Z882⟩,(R u111 Z2021 111),Z3613,(R (R (R Z5125 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5621 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1146,(R (R Z7743 u98 98) u108 108),Z1146,Z1146⟩,Z2671,(R (R Z4038 u78 78) u124 124)⟩,⟨⟨(R u68 Z365 68),Z6819,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1473,Z2896,Z4526⟩,⟨⟨Z663,(R (R Z7067 u64 64) u74 74),Z663,Z663⟩,(R u4 Z1828 4),Z3375,(R (R Z4868 u78 78) u109 109)⟩,⟨⟨(R Z969 u91 91),(R Z7361 u64 64),(R Z969 u91 91),(R Z969 u91 91)⟩,Z2198,Z3719,(R Z5285 u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5643 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1186,(R Z7835 u108 108),Z1186,Z1186⟩,(R u53 Z2731 53),(R (R Z4201 u32 32) u96 96)⟩,⟨⟨Z452,Z6902,Z452,Z452⟩,Z1518,(R u57 Z3000 57),(R (R Z4682 u114 114) u124 124)⟩,⟨⟨(R Z728 u47 47),(R (R Z7123 u74 74) u108 108),(R Z728 u47 47),(R Z728 u47 47)⟩,(R u117 Z1907 117),Z3427,(R (R (R Z4953 u32 32) u91 91) u96 96)⟩,⟨⟨(R u68 Z1008 68),(R Z7443 u64 64),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R (R u110 (R (R Z2398 u78 78) u109 109) 110) u126 126),Z3759,(R (R (R Z5351 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5514 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1087,(R Z7566 u64 64),Z1087,Z1087⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3858⟩,⟨⟨(R Z275 u78 78),Z6719,(R Z275 u78 78),(R Z275 u78 78)⟩,(R Z1310 u58 58),(R u117 Z2783 117),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u4 Z557 4),Z6940,(R u4 Z557 4),(R u4 Z557 4)⟩,Z1595,(R (R Z3180 u58 58) u64 64),(R (R Z4804 u78 78) u91 91)⟩,⟨⟨(R Z783 u32 32),(R Z7214 u64 64),(R Z783 u32 32),(R Z783 u32 32)⟩,Z2000,Z3545,(R Z5026 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5599 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1122,(R Z7672 u64 64),Z1122,Z1122⟩,Z2635,Z3883⟩,⟨⟨Z334,Z6770,Z334,Z334⟩,(R Z1419 u32 32),(R u117 Z2843 117),(R (R Z4465 u32 32) u96 96)⟩,⟨⟨Z637,(R Z7036 u64 64),Z637,Z637⟩,Z1787,(R (R Z3314 u96 96) u126 126),(R (R (R Z4837 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z913 u114 114),(R Z7299 u98 98),(R Z913 u114 114),(R Z913 u114 114)⟩,Z2034,Z3635,(R (R (R Z5209 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,(R Z7758 u64 64),Z1161,Z1161⟩,Z2681,(R Z4097 u114 114)⟩,⟨⟨(R u68 Z372 68),(R Z6834 u108 108),(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R Z1495 u89 89) u125 125),Z2903,(R Z4546 u126 126)⟩,⟨⟨(R Z676 u46 46),(R Z7072 u74 74),(R Z676 u46 46),(R Z676 u46 46)⟩,(R u4 Z1836 4),Z3384,(R (R Z4878 u78 78) u109 109)⟩,⟨⟨(R u4 Z978 4),Z7398,(R u4 Z978 4),(R u4 Z978 4)⟩,(R u111 Z2233 111),Z3726,(R (R Z5320 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5649 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,(R Z1208 u32 32),(R u117 Z2740 117),Z4210⟩,⟨⟨Z512,(R Z6909 u98 98),Z512,Z512⟩,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R u57 Z3010 57),(R Z4702 u126 126)⟩,⟨⟨(R u111 Z735 111),(R (R Z7132 u74 74) u108 108),(R u111 Z735 111),(R u111 Z735 111)⟩,Z1924,Z3456,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R u68 Z1015 68),Z7451,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u111 Z2435 111),Z3780,(R (R Z5401 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5520 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1098,Z7578,Z1098,Z1098⟩,(R u111 (R u110 Z2484 110) 111),Z3866⟩,⟨⟨(R Z280 u78 78),(R Z6732 u74 74),(R Z280 u78 78),(R Z280 u78 78)⟩,Z1347,(R u53 Z2809 53),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨(R u4 Z564 4),Z6965,(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R Z1604 u91 91) u96 96),Z3211,(R Z4817 u78 78)⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z7238,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,(R u111 Z2008 111),Z3566,(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5604 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1127,Z7688,Z1127,Z1127⟩,Z2649,(R Z3978 u78 78)⟩,⟨⟨(R u4 Z341 4),Z6784,(R u4 Z341 4),(R u4 Z341 4)⟩,(R (R (R Z1444 u90 90) u91 91) u124 124),(R u117 Z2847 117),Z4478⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z7051 u74 74),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,Z1808,Z3341,(R (R Z4843 u78 78) u114 114)⟩,⟨⟨Z935,Z7333,Z935,Z935⟩,Z2077,Z3644,(R (R Z5238 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R (R Z5629 u32 32) u96 96) u109 109) u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1174,(R Z7786 u64 64),Z1174,Z1174⟩,(R (R Z2716 u114 114) u124 124),(R Z4130 u91 91)⟩,⟨⟨(R u68 Z379 68),Z6846,(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R Z1499 u89 89) u125 125),Z2907,(R Z4610 u124 124)⟩,⟨⟨Z708,(R Z7080 u74 74),Z708,Z708⟩,(R u68 Z1854 68),Z3412,(R (R Z4882 u78 78) u109 109)⟩,⟨⟨(R u4 Z986 4),Z7421,(R u4 Z986 4),(R u4 Z986 4)⟩,(R Z2264 u42 42),Z3733,(R (R (R Z5343 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5654,(R u65 Z208 65),(R u65 Z208 65)⟩,(R Z1229 u96 96),(R u117 Z2751 117),(R Z4242 u124 124)⟩,⟨⟨Z518,Z6917,Z518,Z518⟩,Z1564,(R u57 Z3014 57),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩,⟨⟨(R u111 Z744 111),(R Z7180 u98 98),(R u111 Z744 111),(R u111 Z744 111)⟩,(R Z1948 u46 46),Z3471,(R (R (R Z4985 u32 32) u96 96) u114 114)⟩,⟨⟨(R u53 Z1032 53),(R Z7460 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u111 Z2445 111),Z3789,(R (R (R Z5434 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5587 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,Z7588,Z1108,Z1108⟩,(R u57 (R u53 Z2512 53) 57),Z3875⟩,⟨⟨Z303,(R Z6739 u74 74),Z303,Z303⟩,Z1364,(R u53 Z2819 53),(R (R (R Z4446 u32 32) u96 96) u114 114)⟩,⟨⟨(R u68 Z589 68),Z6983,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u65 Z1698 65),(R Z3237 u47 47),(R (R (R Z4829 u32 32) u78 78) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z7256 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2013,Z3589,(R (R Z5115 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1132,(R (R Z7711 u64 64) u98 98),Z1132,Z1132⟩,Z2666,(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z351 4),Z6795,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1469,(R Z2881 u64 64),(R Z4502 u124 124)⟩,⟨⟨Z655,(R Z7057 u74 74),Z655,Z655⟩,Z1816,Z3355,(R Z4850 u78 78)⟩,⟨⟨(R Z964 u91 91),(R Z7352 u64 64),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2081,Z3683,(R (R Z5243 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5635 u32 32) u96 96) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1179,(R Z7806 u98 98),Z1179,Z1179⟩,(R u53 Z2724 53),(R Z4166 u114 114)⟩,⟨⟨(R u1 Z398 1),(R Z6886 u74 74),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1508,Z2911,(R (R Z4638 u109 109) u124 124)⟩,⟨⟨Z716,(R (R Z7094 u64 64) u74 74),Z716,Z716⟩,(R u53 Z1879 53),Z3420,(R (R Z4903 u78 78) u126 126)⟩,⟨⟨(R u68 Z999 68),Z7434,(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2318 u46 46) u47 47),Z3739,(R (R (R Z5347 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z5679,(R u65 Z218 65),(R u65 Z218 65)⟩,(R u57 Z1239 57),(R u53 Z2756 53),(R (R Z4290 u90 90) u114 114)⟩,⟨⟨Z541,Z6925,Z541,Z541⟩,Z1568,(R (R Z3074 u58 58) u64 64),(R (R Z4749 u78 78) u126 126)⟩,⟨⟨(R u111 Z750 111),Z7188,(R u111 Z750 111),(R u111 Z750 111)⟩,(R u110 Z1964 110),Z3495,(R (R (R Z4989 u32 32) u96 96) u126 126)⟩,⟨⟨(R u117 Z1058 117),(R Z7488 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u111 (R Z2449 u109 109) 111),Z3806,(R (R (R Z5439 u32 32) u91 91) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5510 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u117 Z1067 117),(R Z7530 u64 64),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2454,Z3833⟩,⟨⟨Z249,Z6714,Z249,Z249⟩,Z1300,(R u53 Z2762 53),(R Z4326 u91 91)⟩,⟨⟨(R u4 Z551 4),Z6935,(R u4 Z551 4),(R u4 Z551 4)⟩,Z1573,(R u57 (R u53 Z3122 53) 57),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩,⟨⟨Z771,(R Z7197 u108 108),Z771,Z771⟩,Z1977,Z3531,Z5001⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1118,(R Z7651 u64 64),Z1118,Z1118⟩,Z2613,Z3880⟩,⟨⟨Z330,Z6762,Z330,Z330⟩,Z1398,(R u117 Z2834 117),(R (R (R Z4461 u32 32) u96 96) u126 126)⟩,⟨⟨Z609,(R Z7021 u64 64),Z609,Z609⟩,(R Z1738 u42 42),Z3298,(R (R (R Z4834 u32 32) u78 78) u96 96)⟩,⟨⟨Z885,Z7296,Z885,Z885⟩,(R u111 Z2023 111),Z3620,(R (R Z5126 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1155,(R Z7746 u98 98),Z1155,Z1155⟩,Z2675,(R (R Z4042 u78 78) u126 126)⟩,⟨⟨(R u68 Z366 68),(R Z6828 u64 64),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1476,Z2898,(R Z4530 u114 114)⟩,⟨⟨Z664,(R Z7069 u74 74),Z664,Z664⟩,(R u4 Z1831 4),Z3376,(R Z4872 u78 78)⟩,⟨⟨Z970,Z7364,Z970,Z970⟩,(R Z2210 u47 47),Z3721,Z5303⟩⟩,⟨⟨⟨Z175,(R (R (R Z5645 u32 32) u96 96) u126 126),Z175,Z175⟩,⟨(R Z1203 u32 32),(R Z7842 u64 64),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u53 Z2735 53),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R Z462 u42 42),Z6904,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1519,(R u57 Z3001 57),(R (R Z4686 u114 114) u126 126)⟩,⟨⟨(R Z729 u47 47),(R (R Z7127 u64 64) u74 74),(R Z729 u47 47),(R Z729 u47 47)⟩,(R u117 Z1909 117),Z3428,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R u68 Z1010 68),Z7444,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u111 Z2432 111),Z3762,(R (R Z5390 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5517 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,Z7567,Z1088,Z1088⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3859⟩,⟨⟨(R Z276 u78 78),Z6720,(R Z276 u78 78),(R Z276 u78 78)⟩,(R Z1311 u58 58),(R u117 Z2789 117),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R u4 Z560 4),Z6944,(R u4 Z560 4),(R u4 Z560 4)⟩,(R (R Z1600 u91 91) u96 96),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z4805 u78 78) u91 91) u109 109)⟩,⟨⟨(R Z784 u32 32),Z7217,(R Z784 u32 32),(R Z784 u32 32)⟩,(R Z2001 u47 47),Z3546,Z5028⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1123,(R Z7677 u64 64),Z1123,Z1123⟩,Z2639,Z3884⟩,⟨⟨(R u4 Z335 4),(R Z6778 u64 64),(R u4 Z335 4),(R u4 Z335 4)⟩,(R (R (R Z1441 u90 90) u91 91) u96 96),(R u117 Z2844 117),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨Z639,(R Z7038 u74 74),Z639,Z639⟩,Z1788,(R (R (R Z3316 u96 96) u124 124) u126 126),(R Z4838 u78 78)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z7301,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z2038,Z3637,(R (R Z5222 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,(R (R Z7762 u64 64) u108 108),Z1163,Z1163⟩,Z2698,(R Z4113 u126 126)⟩,⟨⟨(R u68 Z373 68),(R Z6838 u64 64),(R u68 Z373 68),(R u68 Z373 68)⟩,(R (R Z1496 u89 89) u125 125),Z2904,Z4594⟩,⟨⟨Z705,(R Z7073 u74 74),Z705,Z705⟩,(R u4 Z1837 4),Z3385,(R (R Z4879 u78 78) u109 109)⟩,⟨⟨(R u4 Z980 4),Z7401,(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R (R Z2239 u105 105) u108 108) u123 123),Z3727,(R (R (R Z5327 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R (R Z5650 u32 32) u96 96) u124 124) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1212,(R u117 Z2741 117),(R Z4222 u109 109)⟩,⟨⟨Z514,Z6910,Z514,Z514⟩,(R (R (R Z1550 u78 78) u96 96) u126 126),(R u57 Z3011 57),(R Z4714 u126 126)⟩,⟨⟨(R u111 Z738 111),(R Z7135 u74 74),(R u111 Z738 111),(R u111 Z738 111)⟩,Z1931,Z3467,(R (R Z4982 u32 32) u96 96)⟩,⟨⟨(R u68 Z1016 68),(R Z7452 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u111 Z2436 111),Z3784,(R (R (R Z5418 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5541,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1101,(R Z7580 u98 98),Z1101,Z1101⟩,(R u111 Z2489 111),Z3868⟩,⟨⟨Z281,(R Z6733 u74 74),Z281,Z281⟩,Z1349,(R u53 Z2810 53),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R u4 Z566 4),(R Z6970 u64 64),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1659,(R (R Z3232 u47 47) u64 64),(R (R Z4818 u78 78) u109 109)⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z7239,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,Z2010,Z3575,(R (R (R Z5075 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5605 u32 32) u96 96) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1128,(R Z7696 u64 64),Z1128,Z1128⟩,(R (R Z2660 u113 113) u123 123),(R Z3982 u78 78)⟩,⟨⟨(R u4 Z345 4),Z6787,(R u4 Z345 4),(R u4 Z345 4)⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u117 Z2848 117),(R Z4482 u109 109)⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z7052 u64 64) u74 74),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z1813,Z3351,(R (R Z4846 u78 78) u124 124)⟩,⟨⟨Z938,(R Z7342 u64 64),Z938,Z938⟩,Z2078,Z3651,(R (R (R Z5239 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1175,(R (R Z7790 u64 64) u108 108),Z1175,Z1175⟩,(R Z2717 u124 124),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z387,(R Z6847 u64 64),Z387,Z387⟩,Z1500,Z2908,(R Z4622 u109 109)⟩,⟨⟨Z710,(R (R Z7081 u64 64) u74 74),Z710,Z710⟩,(R u68 Z1863 68),Z3413,(R (R Z4899 u78 78) u126 126)⟩,⟨⟨(R u4 Z987 4),Z7424,(R u4 Z987 4),(R u4 Z987 4)⟩,(R Z2266 u42 42),Z3735,(R (R (R (R Z5344 u32 32) u90 90) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5662,(R u65 Z212 65),(R u65 Z212 65)⟩,(R Z1230 u96 96),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4254 u90 90) u91 91)⟩,⟨⟨Z526,Z6921,Z526,Z526⟩,Z1565,(R u57 Z3015 57),(R Z4739 u78 78)⟩,⟨⟨(R u111 Z746 111),Z7181,(R u111 Z746 111),(R u111 Z746 111)⟩,(R u110 Z1952 110),Z3472,(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7467 u64 64) u98 98),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u111 Z2446 111),Z3791,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5589 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1113,(R Z7596 u64 64),Z1113,Z1113⟩,(R u57 (R u53 Z2518 53) 57),Z3876⟩,⟨⟨Z304,(R (R Z6740 u74 74) u98 98),Z304,Z304⟩,Z1365,(R u53 Z2820 53),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R Z6991 u64 64),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,(R (R (R Z1706 u98 98) u105 105) u113 113),(R u111 Z3245 111),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109)⟩,⟨⟨(R u65 Z840 65),Z7259,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u111 Z2014 111),Z3591,(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5618 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R Z7722 u64 64),Z1134,Z1134⟩,Z2667,(R (R (R Z3999 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z352 4),Z6796,(R u4 Z352 4),(R u4 Z352 4)⟩,Z1470,(R Z2883 u64 64),(R Z4506 u126 126)⟩,⟨⟨Z657,(R Z7058 u74 74),Z657,Z657⟩,Z1817,Z3357,(R (R Z4851 u78 78) u109 109)⟩,⟨⟨Z966,Z7353,Z966,Z966⟩,Z2082,Z3684,(R (R (R Z5244 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5636 u32 32) u96 96) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1180,(R (R Z7807 u64 64) u98 98),Z1180,Z1180⟩,(R u53 Z2725 53),Z4174⟩,⟨⟨(R u1 Z401 1),(R Z6890 u74 74),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1509,(R u57 Z2921 57),(R Z4650 u114 114)⟩,⟨⟨Z717,(R Z7108 u74 74),Z717,Z717⟩,(R u53 Z1885 53),Z3422,(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u68 Z1002 68),Z7435,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R (R Z2319 u46 46) u47 47),Z3741,(R (R (R Z5348 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z5807,(R u65 Z219 65),(R u65 Z219 65)⟩,(R u57 Z1242 57),(R u53 Z2757 53),(R Z4298 u90 90)⟩,⟨⟨(R Z543 u91 91),Z6926,(R Z543 u91 91),(R Z543 u91 91)⟩,Z1569,(R (R Z3075 u58 58) u64 64),(R Z4750 u78 78)⟩,⟨⟨(R u111 Z751 111),Z7189,(R u111 Z751 111),(R u111 Z751 111)⟩,(R u110 Z1965 110),Z3501,(R (R Z4990 u32 32) u96 96)⟩,⟨⟨(R u117 Z1059 117),Z7490,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u111 (R Z2450 u109 109) 111),Z3823,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5512 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1069 117),(R Z7538 u64 64),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2472,Z3837⟩,⟨⟨Z250,Z6715,Z250,Z250⟩,Z1302,(R u53 Z2763 53),(R (R Z4346 u91 91) u114 114)⟩,⟨⟨(R u4 Z554 4),Z6936,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1593,(R u57 (R u53 Z3123 53) 57),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96)⟩,⟨⟨(R Z779 u32 32),Z7200,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1984,Z3534,Z5003⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5596 u32 32) u96 96) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1119,(R Z7659 u64 64),Z1119,Z1119⟩,Z2623,Z3881⟩,⟨⟨Z332,Z6764,Z332,Z332⟩,Z1403,(R u117 Z2835 117),(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨Z615,(R Z7026 u64 64),Z615,Z615⟩,Z1765,(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124)⟩,⟨⟨Z887,Z7297,Z887,Z887⟩,Z2032,Z3632,(R (R (R Z5195 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5623 u32 32) u96 96) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1156,(R (R Z7747 u64 64) u98 98),Z1156,Z1156⟩,Z2677,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R u68 Z367 68),Z6829,(R u68 Z367 68),(R u68 Z367 68)⟩,Z1481,Z2901,Z4538⟩,⟨⟨Z666,(R Z7070 u74 74),Z666,Z666⟩,(R u4 Z1833 4),Z3380,(R (R Z4874 u78 78) u126 126)⟩,⟨⟨(R u4 Z973 4),(R Z7369 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2212 u47 47),Z3722,(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1205,(R u53 Z2736 53),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R Z464 u42 42),Z6906,(R Z464 u42 42),(R Z464 u42 42)⟩,Z1520,(R u57 Z3002 57),Z4694⟩,⟨⟨(R Z731 u47 47),(R Z7128 u74 74),(R Z731 u47 47),(R Z731 u47 47)⟩,(R u117 Z1913 117),Z3430,Z4970⟩,⟨⟨(R u68 Z1012 68),Z7447,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u111 Z2433 111),Z3763,(R (R Z5397 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1090,Z7576,Z1090,Z1090⟩,(R u111 (R u110 Z2482 110) 111),Z3860⟩,⟨⟨Z277,Z6725,Z277,Z277⟩,Z1344,(R u53 Z2807 53),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u4 Z561 4),(R Z6945 u64 64),(R u4 Z561 4),(R u4 Z561 4)⟩,(R (R Z1602 u91 91) u96 96),(R (R Z3182 u46 46) u64 64),(R (R (R Z4810 u78 78) u91 91) u124 124)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z7226 u64 64),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R Z2003 u47 47),Z3547,(R Z5035 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5601 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1124,(R (R Z7681 u64 64) u108 108),Z1124,Z1124⟩,Z2645,Z3885⟩,⟨⟨(R u4 Z339 4),Z6781,(R u4 Z339 4),(R u4 Z339 4)⟩,(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R u117 Z2845 117),(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R Z646 u78 78),(R Z7042 u74 74),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1789,Z3331,(R Z4840 u78 78)⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z7306 u64 64),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,Z2053,Z3641,(R (R Z5235 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1165,(R Z7768 u64 64),Z1165,Z1165⟩,(R (R Z2713 u114 114) u124 124),Z4122⟩,⟨⟨(R u68 Z377 68),Z6842,(R u68 Z377 68),(R u68 Z377 68)⟩,(R Z1497 u125 125),Z2905,(R Z4598 u114 114)⟩,⟨⟨Z706,(R Z7076 u74 74),Z706,Z706⟩,(R u4 Z1838 4),Z3386,(R (R (R Z4880 u78 78) u109 109) u124 124)⟩,⟨⟨(R u4 Z982 4),Z7409,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2247,Z3729,(R (R (R Z5340 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1221,(R u117 Z2744 117),(R Z4230 u114 114)⟩,⟨⟨Z515,Z6911,Z515,Z515⟩,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),(R u57 Z3012 57),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R u111 Z740 111),(R (R Z7136 u64 64) u74 74),(R u111 Z740 111),(R u111 Z740 111)⟩,Z1937,Z3469,(R (R (R Z4983 u32 32) u96 96) u109 109)⟩,⟨⟨Z1023,Z7455,Z1023,Z1023⟩,(R u111 Z2437 111),Z3786,(R (R (R Z5431 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5558,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,Z7586,Z1103,Z1103⟩,(R u111 Z2490 111),Z3873⟩,⟨⟨Z301,(R Z6736 u74 74),Z301,Z301⟩,Z1358,(R u53 Z2817 53),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u68 Z577 68),Z6976,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u1 Z1663 1),(R Z3233 u64 64),(R (R (R Z4826 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z809 u96 96),(R Z7247 u64 64),(R Z809 u96 96),(R Z809 u96 96)⟩,(R u111 Z2011 111),Z3577,(R (R (R Z5089 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5606 u32 32) u96 96) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,(R Z7704 u64 64),Z1129,Z1129⟩,(R (R Z2661 u113 113) u123 123),(R (R Z3986 u78 78) u90 90)⟩,⟨⟨(R u4 Z346 4),Z6791,(R u4 Z346 4),(R u4 Z346 4)⟩,(R (R (R Z1446 u90 90) u96 96) u124 124),Z2859,(R Z4490 u114 114)⟩,⟨⟨Z653,(R Z7053 u74 74),Z653,Z653⟩,Z1814,Z3352,(R (R Z4847 u78 78) u126 126)⟩,⟨⟨Z942,Z7343,Z942,Z942⟩,Z2079,Z3675,(R (R Z5240 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1177,(R Z7796 u64 64),Z1177,Z1177⟩,(R (R Z2718 u114 114) u124 124),Z4146⟩,⟨⟨(R u1 Z389 1),(R Z6883 u64 64),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1506,Z2909,(R (R Z4626 u109 109) u114 114)⟩,⟨⟨Z711,(R Z7085 u74 74),Z711,Z711⟩,(R (R Z1865 u98 98) u108 108),Z3415,(R Z4900 u78 78)⟩,⟨⟨(R u4 Z989 4),Z7428,(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2268 u42 42),Z3737,(R (R (R Z5345 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z5676,(R u65 Z213 65),(R u65 Z213 65)⟩,(R Z1232 u96 96),(R u53 Z2754 53),(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨Z532,Z6922,Z532,Z532⟩,Z1566,Z3072,(R Z4742 u78 78)⟩,⟨⟨(R u111 Z747 111),Z7182,(R u111 Z747 111),(R u111 Z747 111)⟩,Z1954,Z3489,(R (R Z4987 u32 32) u96 96)⟩,⟨⟨(R u117 Z1053 117),(R Z7473 u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u111 Z2447 111),Z3801,(R (R (R Z5436 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1114,(R Z7604 u64 64),Z1114,Z1114⟩,Z2576,Z3877⟩,⟨⟨Z327,(R Z6746 u74 74),Z327,Z327⟩,Z1367,(R u53 Z2821 53),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨Z599,Z6995,Z599,Z599⟩,(R Z1734 u42 42),(R u111 Z3247 111),(R (R (R Z4831 u32 32) u78 78) u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z7264 u64 64),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u111 Z2018 111),Z3595,(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5619 u32 32) u96 96) u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R Z7726 u64 64) u108 108),Z1135,Z1135⟩,Z2668,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z353 4),Z6797,(R u4 Z353 4),(R u4 Z353 4)⟩,Z1471,Z2892,Z4518⟩,⟨⟨Z658,(R Z7059 u74 74),Z658,Z658⟩,(R u4 Z1822 4),Z3359,(R (R Z4856 u78 78) u124 124)⟩,⟨⟨(R Z967 u91 91),(R Z7354 u98 98),(R Z967 u91 91),(R Z967 u91 91)⟩,(R u57 Z2095 57),Z3686,(R (R (R Z5245 u32 32) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5637 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1181,(R (R Z7810 u98 98) u108 108),Z1181,Z1181⟩,(R u53 Z2728 53),(R Z4182 u126 126)⟩,⟨⟨(R u65 Z424 65),(R Z6891 u74 74),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1510,(R u57 Z2928 57),(R Z4674 u114 114)⟩,⟨⟨Z719,(R (R Z7117 u64 64) u74 74),Z719,Z719⟩,(R u117 Z1900 117),Z3424,(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),(R Z7439 u108 108),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R Z2320 u46 46),Z3756,(R (R (R (R Z5349 u32 32) u90 90) u96 96) u124 124)⟩⟩,⟨⟨⟨Z228,(R (R Z5814 u124 124) u126 126),Z228,Z228⟩,(R u57 Z1245 57),(R u53 Z2758 53),(R (R Z4303 u90 90) u124 124)⟩,⟨⟨(R Z544 u91 91),(R Z6931 u64 64),(R Z544 u91 91),(R Z544 u91 91)⟩,Z1570,(R Z3076 u58 58),(R (R (R Z4755 u32 32) u78 78) u96 96)⟩,⟨⟨Z758,Z7191,Z758,Z758⟩,Z1966,Z3503,Z4991⟩,⟨⟨(R u117 Z1062 117),(R Z7511 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u111 (R Z2451 u109 109) 111),Z3827,(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1076,(R Z7556 u64 64),Z1076,Z1076⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3854⟩,⟨⟨Z251,Z6716,Z251,Z251⟩,Z1305,(R u117 Z2782 117),(R Z4354 u91 91)⟩,⟨⟨(R u4 Z555 4),(R Z6938 u98 98),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1594,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96)⟩,⟨⟨Z780,(R Z7201 u64 64),Z780,Z780⟩,(R Z1998 u47 47),Z3540,Z5011⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5597 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1121,(R (R Z7666 u64 64) u98 98),Z1121,Z1121⟩,Z2634,Z3882⟩,⟨⟨Z333,Z6769,Z333,Z333⟩,(R Z1415 u32 32),(R u117 Z2836 117),(R (R (R Z4463 u32 32) u96 96) u126 126)⟩,⟨⟨Z620,(R (R Z7030 u64 64) u108 108),Z620,Z620⟩,Z1782,(R (R (R Z3313 u96 96) u124 124) u126 126),(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126)⟩,⟨⟨(R Z911 u90 90),Z7298,(R Z911 u90 90),(R Z911 u90 90)⟩,Z2033,Z3633,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5624 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1158,(R Z7753 u64 64),Z1158,Z1158⟩,Z2680,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨(R u68 Z371 68),Z6830,(R u68 Z371 68),(R u68 Z371 68)⟩,Z1487,Z2902,(R Z4542 u124 124)⟩,⟨⟨Z669,(R Z7071 u74 74),Z669,Z669⟩,(R u4 Z1834 4),Z3382,(R Z4875 u78 78)⟩,⟨⟨(R u4 Z976 4),(R Z7397 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,(R Z2215 u47 47),Z3725,(R (R (R Z5319 u90 90) u91 91) u109 109)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z5648 u32 32) u96 96) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,(R Z1207 u32 32),(R u117 Z2737 117),Z4206⟩,⟨⟨(R Z466 u42 42),Z6907,(R Z466 u42 42),(R Z466 u42 42)⟩,(R (R (R Z1547 u78 78) u90 90) u96 96),(R u57 Z3003 57),(R Z4698 u124 124)⟩,⟨⟨Z732,(R Z7131 u74 74),Z732,Z732⟩,(R Z1919 u109 109),Z3443,(R (R Z4979 u32 32) u96 96)⟩,⟨⟨(R u68 Z1013 68),(R Z7448 u108 108),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u111 Z2434 111),Z3778,(R Z5398 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5519 u32 32) u96 96) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1093,(R Z7577 u64 64),Z1093,Z1093⟩,(R u111 (R u110 Z2483 110) 111),Z3861⟩,⟨⟨(R Z279 u78 78),(R Z6730 u64 64),(R Z279 u78 78),(R Z279 u78 78)⟩,Z1346,(R u53 Z2808 53),Z4406⟩,⟨⟨(R u4 Z563 4),(R Z6958 u64 64),(R u4 Z563 4),(R u4 Z563 4)⟩,(R Z1603 u96 96),(R (R Z3183 u46 46) u58 58),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z806 u78 78),(R Z7237 u64 64),(R Z806 u78 78),(R Z806 u78 78)⟩,Z2007,Z3550,(R Z5056 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5603 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1125,(R Z7687 u64 64),Z1125,Z1125⟩,Z2646,Z3886⟩,⟨⟨(R u4 Z340 4),Z6783,(R u4 Z340 4),(R u4 Z340 4)⟩,(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R u117 Z2846 117),Z4470⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z7048 u74 74) u108 108),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,Z1805,Z3337,(R (R Z4841 u78 78) u109 109)⟩,⟨⟨Z917,Z7310,Z917,Z917⟩,Z2059,Z3642,(R (R Z5236 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1172,(R (R Z7775 u64 64) u98 98),Z1172,Z1172⟩,(R (R Z2714 u114 114) u124 124),(R Z4126 u90 90)⟩,⟨⟨(R u68 Z378 68),(R Z6843 u108 108),(R u68 Z378 68),(R u68 Z378 68)⟩,(R (R Z1498 u89 89) u125 125),Z2906,Z4606⟩,⟨⟨Z707,(R (R Z7077 u74 74) u108 108),Z707,Z707⟩,(R u68 Z1851 68),Z3388,(R (R (R Z4881 u78 78) u109 109) u126 126)⟩,⟨⟨(R u4 Z984 4),Z7412,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2248,Z3732,(R (R (R Z5341 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5652 u32 32) u96 96) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1224,(R u117 Z2745 117),Z4238⟩,⟨⟨Z517,(R Z6916 u64 64),Z517,Z517⟩,Z1553,(R u57 Z3013 57),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨(R u111 Z741 111),(R (R Z7172 u64 64) u74 74),(R u111 Z741 111),(R u111 Z741 111)⟩,(R Z1945 u46 46),Z3470,(R (R Z4984 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),Z7459,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u111 Z2444 111),Z3787,(R (R (R Z5432 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5565 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R Z7587 u64 64),Z1105,Z1105⟩,(R u110 Z2495 110),Z3874⟩,⟨⟨Z302,(R Z6738 u74 74),Z302,Z302⟩,Z1363,(R u53 Z2818 53),(R (R (R Z4438 u32 32) u96 96) u109 109)⟩,⟨⟨(R u68 Z580 68),(R Z6981 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u1 Z1672 1),(R (R Z3234 u47 47) u64 64),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z7248,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,(R u111 Z2012 111),Z3586,(R (R Z5102 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5607 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1130,(R Z7706 u98 98),Z1130,Z1130⟩,(R (R Z2665 u113 113) u123 123),(R (R Z3988 u78 78) u90 90)⟩,⟨⟨(R u4 Z347 4),(R Z6792 u64 64),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1447,(R Z2880 u64 64),Z4498⟩,⟨⟨Z654,(R Z7056 u74 74),Z654,Z654⟩,Z1815,Z3353,(R Z4848 u78 78)⟩,⟨⟨Z956,Z7344,Z956,Z956⟩,Z2080,Z3682,(R (R Z5242 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5634 u32 32) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1178,(R (R Z7803 u98 98) u108 108),Z1178,Z1178⟩,(R u53 Z2721 53),Z4154⟩,⟨⟨(R u1 Z392 1),(R Z6885 u74 74),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1507,Z2910,(R Z4634 u109 109)⟩,⟨⟨Z713,(R (R Z7087 u74 74) u98 98),Z713,Z713⟩,(R u53 Z1874 53),Z3417,(R (R Z4902 u78 78) u124 124)⟩,⟨⟨(R u4 Z990 4),(R Z7433 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R Z2316 u46 46) u47 47),Z3738,(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5678 u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,(R Z1233 u96 96),(R u53 Z2755 53),(R Z4270 u90 90)⟩,⟨⟨(R Z540 u91 91),(R Z6924 u98 98),(R Z540 u91 91),(R Z540 u91 91)⟩,Z1567,(R (R Z3073 u58 58) u64 64),(R (R Z4743 u78 78) u109 109)⟩,⟨⟨(R u111 Z749 111),(R Z7187 u64 64),(R u111 Z749 111),(R u111 Z749 111)⟩,(R u110 Z1959 110),Z3491,(R (R (R Z4988 u32 32) u96 96) u124 124)⟩,⟨⟨(R u117 Z1056 117),(R Z7478 u64 64),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u111 (R Z2448 u109 109) 111),Z3803,(R (R (R Z5438 u32 32) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5593 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1115,Z7641,Z1115,Z1115⟩,(R Z2582 u58 58),Z3878⟩,⟨⟨Z328,(R (R Z6747 u64 64) u74 74),Z328,Z328⟩,Z1394,(R u53 Z2822 53),(R (R (R Z4457 u32 32) u96 96) u124 124)⟩,⟨⟨Z602,(R Z7000 u64 64),Z602,Z602⟩,Z1735,(R u111 Z3257 111),(R (R (R (R Z4832 u32 32) u78 78) u96 96) u114 114)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z7271 u64 64) u98 98),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R u111 Z2020 111),Z3596,(R (R (R Z5119 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5620 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R Z7740 u64 64),Z1137,Z1137⟩,Z2670,(R Z4034 u78 78)⟩,⟨⟨(R u68 Z361 68),(R Z6805 u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1472,Z2895,(R Z4522 u109 109)⟩,⟨⟨Z660,(R Z7062 u74 74),Z660,Z660⟩,(R u4 Z1827 4),Z3373,(R Z4858 u78 78)⟩,⟨⟨(R Z968 u91 91),Z7356,(R Z968 u91 91),(R Z968 u91 91)⟩,Z2189,Z3691,(R (R Z5246 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1182,(R (R Z7817 u64 64) u98 98),Z1182,Z1182⟩,(R u53 Z2729 53),(R Z4190 u90 90)⟩,⟨⟨Z446,(R (R Z6900 u64 64) u74 74),Z446,Z446⟩,Z1517,(R (R u57 Z2929 57) u58 58),(R Z4678 u114 114)⟩,⟨⟨Z722,(R Z7118 u74 74),Z722,Z722⟩,(R u117 Z1903 117),Z3425,(R (R (R Z4939 u32 32) u90 90) u96 96)⟩,⟨⟨(R u68 Z1006 68),Z7442,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u110 (R u106 Z2385 106) 110),Z3758,(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126)⟩⟩,⟨⟨⟨Z243,Z6077,Z243,Z243⟩,(R u57 Z1248 57),(R u53 Z2760 53),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨(R Z545 u91 91),Z6932,(R Z545 u91 91),(R Z545 u91 91)⟩,Z1571,(R u57 (R u53 Z3110 53) 57),(R Z4759 u78 78)⟩,⟨⟨Z762,(R Z7194 u98 98),Z762,Z762⟩,(R u110 Z1970 110),Z3505,Z4993⟩,⟨⟨(R u117 Z1064 117),Z7512,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u111 Z2452 111),Z3829,(R (R (R Z5442 u32 32) u91 91) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15597 ok15597)
