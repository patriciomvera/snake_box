import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s40373 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326221) (lf 6936804518712649908250) (lf 90117)) (node (lf 87650737709102135901454371) (lf 15301927012) (lf 7969930296323065118788) (lf 87650737709102135901454371)) (node (lf 4362592303) (lf 117661435084876) (lf 4362592303) (lf 4362592303)) (node (lf 1117012018962432152) (lf 8117288046444081840142) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 1646737) (lf 3227961) (lf 8560136014899087638560) (lf 1646737)) (node (lf 3959808043) (lf 9298140892434703007788) (lf 3959808043) (lf 3959808043)) (node (lf 55531042086981) (lf 1135026961187209306) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 8191327224318187470862) (lf 15638241445) (lf 15638241445))) (node (node (lf 1204243) (lf 3490139) (lf 7969822193439333613606) (lf 1204243)) (node (lf 105564995944616) (lf 136347495825454) (lf 105564995944616) (lf 105564995944616)) (node (lf 13893198019) (lf 8559928838321111941132) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 8560117993903508357140) (lf 7584194637) (lf 7584194637))) (node (node (lf 12550627467) (lf 864785695381127212) (lf 7969840217733447778360) (lf 12550627467)) (node (lf 106115288719541) (lf 12214730806) (lf 106115288719541) (lf 106115288719541)) (node (lf 8191291231262545068174) (lf 8560136003903971360780) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147497) (lf 6789194535126662774806) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 1138823) (lf 3440927) (lf 7969930273233320935450) (lf 1138823)) (node (lf 8412490009117514285188) (lf 17046683655) (lf 8191327260602071187536) (lf 8412490009117514285188)) (node (lf 105565935583414) (lf 1135020364117213262) (lf 105565935583414) (lf 105565935583414)) (node (lf 122060556427418) (lf 7305658328797149446158) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 11476787339) (lf 3490115) (lf 8560181050895361425440) (lf 11476787339)) (node (lf 90673421238059478307651620) (lf 963869282075574318) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821732469624815622) (lf 139654889193596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 127558852591782) (lf 8191029990041315360788) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 10182981059645284720644) (lf 3457383) (lf 8117450189224807006246) (lf 10182981059645284720644)) (node (lf 33538661720085) (lf 7600923348458071916596) (lf 33538661720085) (lf 33538661720085)) (node (lf 100344827939107644646129676) (lf 7010438364923710062604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 7674728321559367811092) (lf 8523751535) (lf 8523751535))) (node (node (lf 14832378005) (lf 864790093427638324) (lf 8117540271112959230008) (lf 14832378005)) (node (lf 94905178124558541550665770) (lf 12482936890) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 941365585509941392) (lf 5903624714399380570126) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2072701) (lf 7231970436092025864214) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1220741) (lf 3162407) (lf 8560027928508030550048) (lf 1220741)) (node (lf 127005875298467) (lf 810742494416715820) (lf 127005875298467) (lf 127005875298467)) (node (lf 4362543153) (lf 117655261069396) (lf 4362543153) (lf 4362543153)) (node (lf 1826911) (lf 7674674275065304383502) (lf 1826911) (lf 1826911))) (node (node (lf 3154255887) (lf 3457357) (lf 7010555471708161441828) (lf 3154255887)) (node (lf 130303739076749) (lf 105560632983598) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436416071) (lf 855766399216762902) (lf 5436416071) (lf 5436416071)) (node (lf 136904835916005) (lf 7674566191972782178324) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 963853893275631750) (lf 3408241) (lf 7010609521500759752752) (lf 963853893275631750)) (node (lf 65424767508519) (lf 8412679166894570913844) (lf 65424767508519) (lf 65424767508519)) (node (lf 130306960629901) (lf 8117288045344570212364) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194609) (lf 6936669408524805292054) (lf 7584194609) (lf 7584194609))) (node (node (lf 4228128795) (lf 102263641997370) (lf 7674737350748855124028) (lf 4228128795)) (node (lf 68723839311931) (lf 1116994970223247418) (lf 68723839311931) (lf 68723839311931)) (node (lf 12544200348022960848916) (lf 6789077437138304417806) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8523849849) (lf 8560181045397803286550) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 335889) (lf 3522863) (lf 8560081971703559094304) (lf 335889)) (node (lf 7046897705) (lf 8043618180232095678508) (lf 7046897705) (lf 7046897705)) (node (lf 869299194305118368) (lf 14362214486) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 122610177982670) (lf 8191210130727875624974) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 3288473613) (lf 3490133) (lf 8191210142822503530532) (lf 3288473613)) (node (lf 91277957943849737030778894) (lf 1144031961552699438) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14564335817) (lf 972880880249536572) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 8117315071340380995604) (lf 909387) (lf 909387))) (node (node (lf 10805780631) (lf 3219847) (lf 8117450194722365145136) (lf 10805780631)) (node (lf 104465886920854) (lf 1135006070466281524) (lf 104465886920854) (lf 104465886920854)) (node (lf 100949364644899552838074382) (lf 8191147079233580695564) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2072805) (lf 7969714098252183502870) (lf 2072805) (lf 2072805))) (node (node (lf 6375858199) (lf 1144026463994478599) (lf 8191237178713918963774) (lf 6375858199)) (node (lf 139100906021037) (lf 125357211287616) (lf 139100906021037) (lf 139100906021037)) (node (lf 122060287959238) (lf 7305604285601620901902) (lf 122060287959238) (lf 122060287959238)) (node (lf 3293443) (lf 8117288053041151606810) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 548871) (lf 3195157) (lf 7231970438291049119770) (lf 548871)) (node (lf 93469629776035) (lf 1089648) (lf 8117540277710028996676) (lf 93469629776035)) (node (lf 69823216705591) (lf 126457528238156) (lf 69823216705591) (lf 69823216705591)) (node (lf 52233044189259) (lf 6789140487533087719438) (lf 52233044189259) (lf 52233044189259))) (node (node (lf 7379454317793767374980) (lf 3359035) (lf 7969849211738563002400) (lf 7379454317793767374980)) (node (lf 11611234443) (lf 11543642156) (lf 11611234443) (lf 11611234443)) (node (lf 97926681115943859833552900) (lf 136354743648356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1062977070777794724) (lf 5682272796012252938260) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 5570207763) (lf 3342685) (lf 7231970444888118886438) (lf 5570207763)) (node (lf 864788446778294416) (lf 6863008549512073887796) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14698504331) (lf 6124985642184786214924) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 7969840197942238478356) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805797013) (lf 94566926385196) (lf 8117423177522647384120) (lf 10805797013)) (node (lf 136901614297241) (lf 9298185933928534933558) (lf 136901614297241) (lf 136901614297241)) (node (lf 8781650092016033906830) (lf 8560172032700990390284) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8120901689) (lf 7674638250666331865110) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1204363) (lf 3178785) (lf 8117540254620284813338) (lf 1204363)) (node (lf 1368103) (lf 1135032459349426276) (lf 8191345279398627213400) (lf 1368103)) (node (lf 35738356228145) (lf 125358150811726) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810525) (lf 6936768483318561112078) (lf 1810525) (lf 1810525))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 8560226086891635212320) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 837769590141796398) (lf 103915728511147) (lf 103915728511147)) (node (lf 127007486189767) (lf 9372081021903331885156) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500755045) (lf 6493947549655459119124) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 810731505810817156) (lf 3228009) (lf 8560226090190170095654) (lf 810731505810817156)) (node (lf 101716973625493) (lf 8412580087702768582708) (lf 101716973625493) (lf 101716973625493)) (node (lf 114912724082829) (lf 8191029985643268849676) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 7969930269934786052116) (lf 7449927759) (lf 7449927759))) (node (node (lf 12684796045) (lf 1035926879402246196) (lf 8560289150480558047288) (lf 12684796045)) (node (lf 94905178124557991190806554) (lf 9298122885732774887482) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 114912656949392) (lf 6936642382528994508814) (lf 114912656949392) (lf 114912656949392)) (node (lf 14020088513050138345532) (lf 8117414151631694954518) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 188423) (lf 3326247) (lf 7674593220167616217120) (lf 188423)) (node (lf 1035927981128999046) (lf 1135001672419229740) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 106115691421881) (lf 15435874388) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825364451407) (lf 7010609502809062080526) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 5301985295) (lf 3440975) (lf 8560081973902582349860) (lf 5301985295)) (node (lf 8707709976289488486540) (lf 963883575726948398) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973286981) (lf 828750299010629664) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899561) (lf 8560009907512451268628) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1253401) (lf 3359091) (lf 7969840213335401267248) (lf 1253401)) (node (lf 93694038668630720082395158) (lf 981883682330198068) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8707854109071898132620) (lf 6936714439023520940044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7583965233) (lf 7969687076654419230742) (lf 7583965233) (lf 7583965233))) (node (node (lf 6375612439) (lf 12885991488) (lf 7969930291925018607676) (lf 6375612439)) (node (lf 35738221977645) (lf 918839882737614912) (lf 35738221977645) (lf 35738221977645)) (node (lf 65427317923927) (lf 7305586271203111387150) (lf 65427317923927) (lf 65427317923927)) (node (lf 8523817025) (lf 8560226081394077073430) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 598057) (lf 3309873) (lf 7305739403486046912544) (lf 598057)) (node (lf 15637749927) (lf 105564659515436) (lf 15637749927) (lf 15637749927)) (node (lf 1597507) (lf 1035945569556414550) (lf 1597507) (lf 1597507)) (node (lf 827491) (lf 7969876223440722624526) (lf 827491) (lf 827491))) (node (node (lf 5436219409) (lf 3473751) (lf 8191345250811324891172) (lf 5436219409)) (node (lf 62125695688749) (lf 1135026961187029038) (lf 62125695688749) (lf 62125695688749)) (node (lf 1663051) (lf 936853182742134846) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 7674638249566820237332) (lf 614443) (lf 614443))) (node (node (lf 12416393365) (lf 3441021) (lf 8191246178216592326704) (lf 12416393365)) (node (lf 31339772813337) (lf 9297996782744185028662) (lf 31339772813337) (lf 31339772813337)) (node (lf 114912858267791) (lf 7231952416195958210572) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523817079) (lf 6789140491931134230550) (lf 8523817079) (lf 8523817079))) (node (node (lf 10551960982613844508686) (lf 113258624057422) (lf 8117504245614475083838) (lf 10551960982613844508686)) (node (lf 139101174472877) (lf 138551351017536) (lf 139101174472877) (lf 139101174472877)) (node (lf 1777753) (lf 8191048001141289992206) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 6936714446720102334490) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 3326229) (lf 8191201130125690634266) (lf 286739)) (node (lf 88253503491431971867082756) (lf 16644087928) (lf 8560289157077627813956) (lf 88253503491431971867082756)) (node (lf 4228309039) (lf 139651667968076) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357895706) (lf 7674584203072756809742) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 2885787659) (lf 3506491) (lf 7305793446681575456800) (lf 2885787659)) (node (lf 1417261) (lf 1026915280557473836) (lf 1417261) (lf 1417261)) (node (lf 8412634141899923931268) (lf 136354877866086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118798918) (lf 6493929535256949604372) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403111059) (lf 3391845) (lf 8191201136722760400934) (lf 10403111059)) (node (lf 3959873587) (lf 7084387492795500675124) (lf 3959873587) (lf 3959873587)) (node (lf 59928820162629) (lf 7674512144379207122956) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676941) (lf 7231979442191768993812) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403094669) (lf 9060384814) (lf 7969876246530466807864) (lf 10403094669)) (node (lf 7084382990303170461848) (lf 105565599039546) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 62127843418129) (lf 7969930265536739541004) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712016057) (lf 6936804516513626652694) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1597587) (lf 3293473) (lf 6125057710773940551712) (lf 1597587)) (node (lf 56628003266595) (lf 136347495825413) (lf 56628003266595) (lf 56628003266595)) (node (lf 4362592289) (lf 138552290541646) (lf 4362592289) (lf 4362592289)) (node (lf 68725718556749) (lf 7674638246268285353998) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 81000834017446539126980612) (lf 3211591) (lf 8191345248612301635616) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 1135007169977434158) (lf 103915460059277) (lf 103915460059277)) (node (lf 127008023109831) (lf 846753702403866636) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 8117261028144852451348) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5838659603) (lf 3359083) (lf 8560280133385698639910) (lf 5838659603)) (node (lf 846777897163456660) (lf 918833287546896436) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510062301381) (lf 6125039685380314759180) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449731119) (lf 8117540251321749930004) (lf 7449731119) (lf 7449731119))) (node (node (lf 846764701211852940) (lf 12214919222) (lf 8117423179721670639676) (lf 846764701211852940)) (node (lf 104466222637226) (lf 9298140900131284402234) (lf 104466222637226) (lf 104466222637226)) (node (lf 6107586579) (lf 8117234003248553295886) (lf 6107586579) (lf 6107586579)) (node (lf 8523604031) (lf 7969849206241004863510) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 1237127) (lf 3391789) (lf 6936768493214165762080) (lf 1237127)) (node (lf 3288670247) (lf 98967589650476) (lf 3288670247) (lf 3288670247)) (node (lf 106115691389089) (lf 17046683732) (lf 106115691389089) (lf 106115691389089)) (node (lf 6376054863) (lf 8117414147233648443406) (lf 6376054863) (lf 6376054863))) (node (node (lf 113259362508934) (lf 3178833) (lf 8117396144929766834212) (lf 113259362508934)) (node (lf 34637904994343) (lf 1135020364117164078) (lf 34637904994343) (lf 34637904994343)) (node (lf 7047159881) (lf 846773493613166640) (lf 7047159881) (lf 7047159881)) (node (lf 9150634525732254580904) (lf 7010501419716539875348) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5972893719) (lf 3506547) (lf 7674701315354766327856) (lf 5972893719)) (node (lf 105015777091751) (lf 12080513076) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232238784583) (lf 8560027917512914272268) (lf 52232238784583) (lf 52232238784583)) (node (lf 974899) (lf 6051252714582900473878) (lf 974899) (lf 974899))) (node (node (lf 1812127759) (lf 105562042662976) (lf 8191327249606954909756) (lf 1812127759)) (node (lf 11658630518499585720364) (lf 9150512907644345892928) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 52232641372183) (lf 8191029986742780477454) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389533761) (lf 8560289131788860375062) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1384583) (lf 3522869) (lf 8560118000500578123808) (lf 1384583)) (node (lf 12416589993) (lf 9371864818334892130348) (lf 12416589993) (lf 12416589993)) (node (lf 13356277955) (lf 125358956118106) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 7674737325460087685134) (lf 1876069) (lf 1876069))) (node (node (lf 14026940559) (lf 3227993) (lf 7010555472807673069606) (lf 14026940559)) (node (lf 62125695672361) (lf 16643981358) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107553867) (lf 5903597691702104670220) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 8560081965106489327636) (lf 1941675) (lf 1941675))) (node (node (lf 14564139161) (lf 3359103) (lf 8560226095687728234544) (lf 14564139161)) (node (lf 66524816023605) (lf 9298086854736732602422) (lf 66524816023605) (lf 66524816023605)) (node (lf 122609439695047) (lf 8560117989505461846028) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523800679) (lf 8191093041535610290198) (lf 8523800679) (lf 8523800679))) (node (node (lf 4362346521) (lf 1106004) (lf 8191327250706466537534) (lf 4362346521)) (node (lf 16980091053) (lf 1135012667536048192) (lf 16980091053) (lf 16980091053)) (node (lf 103972048106303450790821912) (lf 6493974567954688507918) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3260681) (lf 6936768489915630878746) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 7674701303260138422298) (lf 1138821)) (node (lf 125905692565667) (lf 16912523388) (lf 8191345269503022563398) (lf 125905692565667)) (node (lf 106115691405495) (lf 9372062994310682837068) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610379350171) (lf 6494001589552452780046) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 10403029131) (lf 3309885) (lf 8191237162221244547104) (lf 10403029131)) (node (lf 26941055082509) (lf 9372080991117006307372) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 16912449648) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 7231799298206673846292) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 46732801155093) (lf 3539301) (lf 8117423167627042734118) (lf 46732801155093)) (node (lf 33538661834773) (lf 837768494254080052) (lf 33538661834773) (lf 33538661834773)) (node (lf 59928551661581) (lf 5903633720499123699724) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 8117423157731438084116) (lf 15906480301) (lf 15906480301))) (node (node (lf 14832328845) (lf 136348502523950) (lf 8560181064089500958776) (lf 14832328845)) (node (lf 9150449853405433495704) (lf 113262180548666) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 12396716465226405969936) (lf 8191345237617185357836) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1024123) (lf 8117396137233185439766) (lf 1024123) (lf 1024123)))) (node (node (node (lf 172037) (lf 3195173) (lf 7010501426313609642016) (lf 172037)) (node (lf 88859811120682653817520134) (lf 138546787516423) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738221944865) (lf 1117005965339525198) (lf 35738221944865) (lf 35738221944865)) (node (lf 14832853197) (lf 8560081961807954444302) (lf 14832853197) (lf 14832853197))) (node (node (lf 13758505101) (lf 3342663) (lf 7010510435711887654948) (lf 13758505101)) (node (lf 103915728511117) (lf 1135009369000722478) (lf 103915728511117) (lf 103915728511117)) (node (lf 8486466157489772093574) (lf 972855591482097678) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807456308923179341512744) (lf 6789122476433113088020) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118207768879251) (lf 3506539) (lf 7969822198936891752496) (lf 118207768879251)) (node (lf 34638441930791) (lf 9298086853637220974644) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510062301325) (lf 7231844329804901122060) (lf 121510062301325) (lf 121510062301325)) (node (lf 139654017630414) (lf 5903651740395191353366) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 990895282450497676) (lf 12483338298) (lf 7969876248729490063420) (lf 990895282450497676)) (node (lf 104466155389082) (lf 136351925076026) (lf 104466155389082) (lf 104466155389082)) (node (lf 51133264076821) (lf 5903633721598635327502) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114710206) (lf 7674728322658879438870) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 204805) (lf 3359023) (lf 7674638256163890004000) (lf 204805)) (node (lf 3825541157) (lf 9371756731943835041836) (lf 3825541157) (lf 3825541157)) (node (lf 106115557105825) (lf 1144052852273938516) (lf 106115557105825) (lf 106115557105825)) (node (lf 140202699612375) (lf 7305766415188206534670) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 2214731791) (lf 3342673) (lf 7969840206738331500580) (lf 2214731791)) (node (lf 91276186993368266130636814) (lf 981902372551442478) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638012103) (lf 855787291548303420) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 8560027921910960783380) (lf 893003) (lf 893003))) (node (node (lf 3825475609) (lf 3408249) (lf 8560145030894435418160) (lf 3825475609)) (node (lf 104465954168998) (lf 8486529193584326639668) (lf 104465954168998) (lf 104465954168998)) (node (lf 52232104501263) (lf 7010555458514021908492) (lf 52232104501263) (lf 52232104501263)) (node (lf 13651140118577370775602) (lf 6936696430122569564182) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 6375563279) (lf 13690830855) (lf 8560289152679581302844) (lf 6375563279)) (node (lf 139101174472891) (lf 117660629778496) (lf 139101174472891) (lf 139101174472891)) (node (lf 122610110881991) (lf 6789095451536813932558) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 7010483408616565243930) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1384581) (lf 3473719) (lf 7674692299359418548256) (lf 1384581)) (node (lf 1400875) (lf 8043744281021662281772) (lf 1400875) (lf 1400875)) (node (lf 1613893) (lf 138553095848026) (lf 1613893) (lf 1613893)) (node (lf 13134568226422340206628) (lf 8117504219226196017166) (lf 13134568226422340206628) (lf 13134568226422340206628))) (node (node (lf 11879587985) (lf 3359067) (lf 8560081975002093977638) (lf 11879587985)) (node (lf 91882494649641645356941328) (lf 125351842578478) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 13893214411) (lf 6936615359831718608908) (lf 13893214411) (lf 13893214411)) (node (lf 130857723052202) (lf 7674674278363839266836) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 50031738707987) (lf 3473791) (lf 8560289146082511536176) (lf 50031738707987)) (node (lf 94300641436780481776877592) (lf 119858981978166) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 122609439662223) (lf 7674692288364302270476) (lf 122609439662223) (lf 122609439662223)) (node (lf 7986798647) (lf 7010510428015306260502) (lf 7986798647) (lf 7986798647))) (node (node (lf 12953329809) (lf 14362402902) (lf 7674737355146901635140) (lf 12953329809)) (node (lf 4362592315) (lf 13690896460) (lf 4362592315) (lf 4362592315)) (node (lf 136903762043033) (lf 7231844330904412749838) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195149) (lf 7969786158045244817434) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3162383) (lf 8117396139432208695322) (lf 548869)) (node (lf 11208532131) (lf 15435874309) (lf 8117504248913009967172) (lf 11208532131)) (node (lf 8523358271) (lf 119860458373196) (lf 8523358271) (lf 8523358271)) (node (lf 1117012018962432152) (lf 8191075022739054264334) (lf 1117012018962432152) (lf 1117012018962432152))) (node (node (lf 1384601) (lf 3277113) (lf 7231979448788838760480) (lf 1384601)) (node (lf 90067113590792198824411146) (lf 9371927868729675431980) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926090784102505085681668) (lf 9372081016405773746266) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 8191345238716696985614) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1543675923) (lf 3539291) (lf 8117396146029278461990) (lf 1543675923)) (node (lf 97318323159184) (lf 138546787516462) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698537163) (lf 5534689831825006821388) (lf 14698537163) (lf 14698537163)) (node (lf 7584194605) (lf 7010609506107596963860) (lf 7584194605) (lf 7584194605))) (node (node (lf 14698111115) (lf 11543085061) (lf 8117414170323392626744) (lf 14698111115)) (node (lf 106115288719529) (lf 136351656640566) (lf 106115288719529) (lf 106115288719529)) (node (lf 8781587041621250719886) (lf 7305766414088694906892) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66528440295481) (lf 6936768487716607623190) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1204359) (lf 3473695) (lf 8117504225823265783834) (lf 1204359)) (node (lf 8412526037914533249156) (lf 17046757502) (lf 8191345275000580702288) (lf 8412526037914533249156)) (node (lf 1144019871287689398) (lf 117661569302606) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 999920078253801626) (lf 7674593210272011567118) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 13624270987) (lf 3178821) (lf 7969930276531855818784) (lf 13624270987)) (node (lf 90673421238059478307651596) (lf 12080021550) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 98531217821735768226848774) (lf 9298194966416557129828) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857387475110) (lf 8559964871516177481748) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 10268876947) (lf 3539303) (lf 8117459196424061763622) (lf 10268876947)) (node (lf 11363464596172608782372) (lf 864790090139303988) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 100344827939109294114897932) (lf 7231799293808627335180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211023) (lf 8560172037099036901396) (lf 7584211023) (lf 7584211023))) (node (node (lf 12684894349) (lf 12080021509) (lf 8560262128882793775160) (lf 12684894349)) (node (lf 94905178124558541550665754) (lf 102262098264122) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 941365585509941392) (lf 6051198666989325418510) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8389501021) (lf 7305757412386998288406) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1351813) (lf 3211559) (lf 6789149504627947126816) (lf 1351813)) (node (lf 819747502366670982) (lf 837764092583591980) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 4362543137) (lf 14630469716) (lf 4362543137) (lf 4362543137)) (node (lf 52232909938767) (lf 8117396132835138928654) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 5301739535) (lf 3490125) (lf 7674638258362913259556) (lf 5301739535)) (node (lf 6936768500368374268044) (lf 1135012667535654958) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5973286983) (lf 936831192509579286) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 7969714097152671875092) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7896026202252887867526) (lf 3457393) (lf 7231970450385677025328) (lf 7896026202252887867526)) (node (lf 65424767508503) (lf 963869283820683316) (lf 65424767508503) (lf 65424767508503)) (node (lf 8707854109071898132676) (lf 8191075021639542636556) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584161873) (lf 7010456384819777716246) (lf 7584161873) (lf 7584161873))) (node (node (lf 6375612443) (lf 1135009369605242938) (lf 7969885255928744820796) (lf 6375612443)) (node (lf 33539064504365) (lf 1135009369001164858) (lf 33539064504365) (lf 33539064504365)) (node (lf 1761367) (lf 6936651389728249266190) (lf 1761367) (lf 1761367)) (node (lf 8523849841) (lf 7969930271034297679894) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 598033) (lf 3178801) (lf 6936804522011184791584) (lf 598033)) (node (lf 11342766245) (lf 102266124582956) (lf 11342766245) (lf 11342766245)) (node (lf 869299194305052832) (lf 136353804124246) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 139652943790294) (lf 8560145012202737745934) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 5435957261) (lf 3359063) (lf 8560145024297365651492) (lf 5435957261)) (node (lf 1450033) (lf 14630469678) (lf 1450033) (lf 1450033)) (node (lf 15638077641) (lf 990895278759051324) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 6789194534027151147028) (lf 909355) (lf 909355))) (node (node (lf 12416393367) (lf 3375485) (lf 8191237171017337569328) (lf 12416393367)) (node (lf 1515577) (lf 1144013269855240244) (lf 1515577) (lf 1515577)) (node (lf 114912858300559) (lf 8560081960708442816524) (lf 114912858300559) (lf 114912858300559)) (node (lf 2072757) (lf 8117288050842128351254) (lf 2072757) (lf 2072757))) (node (node (lf 6375858191) (lf 13825515598) (lf 7969885257028256448574) (lf 6375858191)) (node (lf 16980091067) (lf 126456722931776) (lf 16980091067) (lf 16980091067)) (node (lf 122060287959190) (lf 7674539167076483022862) (lf 122060287959190) (lf 122060287959190)) (node (lf 3416479) (lf 8191075029336124031002) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 7674692296060883664922) (lf 155659)) (node (lf 1351717) (lf 917511) (lf 8560262135479863541828) (lf 1351717)) (node (lf 4228341807) (lf 13691125836) (lf 4228341807) (lf 4228341807)) (node (lf 52233044189211) (lf 6936714440123032567822) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 1138699) (lf 3391803) (lf 8117423164328507850784) (lf 1138699)) (node (lf 12550758563) (lf 136350985551916) (lf 12550758563) (lf 12550758563)) (node (lf 97926681115943860034904068) (lf 138553766936676) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1892455) (lf 5903633724897170210836) (lf 1892455) (lf 1892455))) (node (node (lf 1812127763) (lf 3318163) (lf 7674692302657953431590) (lf 1812127763)) (node (lf 3691421747) (lf 8043600170231632674868) (lf 3691421747) (lf 3691421747)) (node (lf 8043708269824413548682) (lf 6493920523659648335884) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389501005) (lf 8117414150532183326740) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805797005) (lf 1135001673023848492) (lf 8191210153817619808312) (lf 10805797005)) (node (lf 136902151184565) (lf 1135007169977909302) (lf 136902151184565) (lf 136902151184565)) (node (lf 1712209) (lf 7674737324360576057356) (lf 1712209) (lf 1712209)) (node (lf 66527500640313) (lf 8117360108436166410262) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335435) (lf 3211553) (lf 8191345245313766752282) (lf 1335435)) (node (lf 30239321546787) (lf 126452763590758) (lf 8560280160873489334360) (lf 30239321546787)) (node (lf 35738356228129) (lf 126457662455886) (lf 35738356228129) (lf 35738356228129)) (node (lf 51133398294605) (lf 7010555459613533536270) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 1155085) (lf 3293509) (lf 8117540257918819696672) (lf 1155085)) (node (lf 97318390292621) (lf 927841584031383598) (lf 97318390292621) (lf 97318390292621)) (node (lf 118211393151171) (lf 1135033558256975974) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273498697) (lf 6789095454835348815892) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1237015) (lf 3260777) (lf 8117540261217354580006) (lf 1237015)) (node (lf 12416622757) (lf 8486367063997741006900) (lf 12416622757) (lf 12416622757)) (node (lf 121509793849541) (lf 6789095450437302304780) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927727) (lf 8117504222524730900500) (lf 7449927727) (lf 7449927727))) (node (node (lf 14832279693) (lf 98965107114036) (lf 7305766440476973973564) (lf 14832279693)) (node (lf 105016045559979) (lf 119859250413626) (lf 105016045559979) (lf 105016045559979)) (node (lf 5839167571) (lf 7010429358823966933006) (lf 5839167571) (lf 5839167571)) (node (lf 16980353213) (lf 8191201127926667378710) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 319495) (lf 3260715) (lf 8191102054232423186464) (lf 319495)) (node (lf 1035927981061849222) (lf 6862999537914772619308) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691421873) (lf 917588) (lf 106115691421873) (lf 106115691421873)) (node (lf 6376087631) (lf 7231970431693979353102) (lf 6376087631) (lf 6376087631))) (node (node (lf 81605370723237347941498886) (lf 3457359) (lf 6936804524210208047140) (lf 81605370723237347941498886)) (node (lf 8707709974640019669132) (lf 981897974504865838) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028805) (lf 846764697520144416) (lf 7047028805) (lf 7047028805)) (node (lf 1117020816129425608) (lf 6493992585651732906004) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1677910037) (lf 3391859) (lf 8117414165925346115632) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 9298140896832749518900) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8707854107422429315212) (lf 7010501415318493364236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111225344864161882050265136) (lf 8117261029244364079126) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 4228128783) (lf 12886007872) (lf 8191291220809935880252) (lf 4228128783)) (node (lf 68723839311925) (lf 8043699256020504772672) (lf 68723839311925) (lf 68723839311925)) (node (lf 52232775720983) (lf 7674521152677973508110) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523751489) (lf 8117540252421261557782) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 79791760605869320014184452) (lf 3375413) (lf 7674674284960909033504) (lf 79791760605869320014184452)) (node (lf 11879653541) (lf 9298023798844391161900) (lf 11879653541) (lf 11879653541)) (node (lf 4765294659) (lf 9298194958719975735382) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 8117450176030667472910) (lf 843875) (lf 843875))) (node (node (lf 9731956877) (lf 3490135) (lf 8560280132286187012132) (lf 9731956877)) (node (lf 35737416622121) (lf 15301640238) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302231115) (lf 972881979761164350) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 7969786154746709934100) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14563877013) (lf 3473789) (lf 8560181059691454447664) (lf 14563877013)) (node (lf 66524279136309) (lf 105565330604086) (lf 66524279136309) (lf 66524279136309)) (node (lf 131406606508239) (lf 7674674273965792755724) (lf 131406606508239) (lf 131406606508239)) (node (lf 8121147495) (lf 6936714444521079078934) (lf 8121147495) (lf 8121147495))) (node (node (lf 10551960982613844475918) (lf 113258758275150) (lf 8191291221909447508030) (lf 10551960982613844475918)) (node (lf 16980123837) (lf 139650862661696) (lf 16980123837) (lf 16980123837)) (node (lf 66526426882133) (lf 8559982882616152113166) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 8117306067439661121562) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3162391) (lf 8560136011600552755226) (lf 548883)) (node (lf 88255274378863047984037892) (lf 16643981319) (lf 8117504250012521594950) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 9298185946023162839116) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584816600607743361050) (lf 8117306060842591354894) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 5033271307) (lf 3522875) (lf 7674728328156437577760) (lf 5033271307)) (node (lf 26941055131661) (lf 9298194935630231552044) (lf 26941055131661) (lf 26941055131661)) (node (lf 1026930679425286276) (lf 138553901154406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 6789077440436839301140) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 84672462880915) (lf 3424613) (lf 8560136018197622521894) (lf 84672462880915)) (node (lf 1482805) (lf 7527109350565335220276) (lf 1482805) (lf 1482805)) (node (lf 44535388872717) (lf 8117234002149041668108) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 7305766418486741418004) (lf 15906676909) (lf 15906676909))) (node (node (lf 12684845205) (lf 1089582) (lf 8117450199120411656248) (lf 12684845205)) (node (lf 9150449853405433594024) (lf 112162668904506) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 12396576851988690042896) (lf 8117504218126684389388) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16711884985) (lf 7010591492808599076886) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1597603) (lf 3359011) (lf 6493992592248802672672) (lf 1597603)) (node (lf 56628540203047) (lf 136347495825415) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738222010417) (lf 139651802185806) (lf 35738222010417) (lf 35738222010417)) (node (lf 1567303803656110156) (lf 7969786151448175050766) (lf 1567303803656110156) (lf 1567303803656110156))) (node (node (lf 9887797121270329483268) (lf 3227975) (lf 8560280130087163756576) (lf 9887797121270329483268)) (node (lf 103915728511141) (lf 1144014369366392878) (lf 103915728511141) (lf 103915728511141)) (node (lf 7896134315035445444742) (lf 846754801915494414) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 6051252713483388846100) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5838921751) (lf 3391851) (lf 6936804530807277813808) (lf 5838921751)) (node (lf 1499191) (lf 7896134304032744914996) (lf 1499191) (lf 1499191)) (node (lf 130306155323589) (lf 6493974566855176880140) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 8560262109091584475156) (lf 17114718439) (lf 17114718439))) (node (node (lf 990879889287708812) (lf 864793391962521658) (lf 8191210156016643063868) (lf 990879889287708812)) (node (lf 104466222637210) (lf 125356808634426) (lf 104466222637210) (lf 104466222637210)) (node (lf 48933972369429) (lf 8191020979543525720078) (lf 48933972369429) (lf 48933972369429)) (node (lf 115457101795695841518534718) (lf 8117423158830949711894) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1368199) (lf 3440941) (lf 7010555469509138186272) (lf 1368199)) (node (lf 3825541159) (lf 8486313016404165951532) (lf 3825541159) (lf 3825541159)) (node (lf 106115691323553) (lf 125351842578516) (lf 106115691323553) (lf 106115691323553)) (node (lf 8523604055) (lf 8191201123528620867598) (lf 8523604055) (lf 8523604055))) (node (node (lf 113259295359110) (lf 3211601) (lf 8560118002699601379364) (lf 113259295359110)) (node (lf 26941189316623) (lf 1144027563506122798) (lf 26941189316623) (lf 26941189316623)) (node (lf 13490512069) (lf 846773495223779376) (lf 13490512069) (lf 13490512069)) (node (lf 1117020816129196200) (lf 7231862348601457147924) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 2214797333) (lf 3539315) (lf 7969849220534656024624) (lf 2214797333)) (node (lf 105015777091735) (lf 136351522422836) (lf 105015777091735) (lf 105015777091735)) (node (lf 44535523106831) (lf 6936723446222775697420) (lf 44535523106831) (lf 44535523106831)) (node (lf 811091) (lf 6125039690877872898070) (lf 811091) (lf 811091))) (node (node (lf 4228079639) (lf 1116998269630611520) (lf 8560262131081817030716) (lf 4228079639)) (node (lf 106115557187765) (lf 981890277923520576) (lf 106115557187765) (lf 106115557187765)) (node (lf 103367511432038939215151174) (lf 8559964868217642598414) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121098305) (lf 6493974574551758274586) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 1646727) (lf 3359031) (lf 7010609512704666730528) (lf 1646727)) (node (lf 15637815465) (lf 113261241024556) (lf 15637815465) (lf 15637815465)) (node (lf 13624713411) (lf 126458467762266) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971941) (lf 8117459183229922230286) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 10805715085) (lf 3277145) (lf 7305703377987562766374) (lf 10805715085)) (node (lf 62126769446957) (lf 16912449582) (lf 62126769446957) (lf 62126769446957)) (node (lf 5302214667) (lf 6051171644292049518604) (lf 5302214667) (lf 5302214667)) (node (lf 1958091) (lf 6936804515414115024916) (lf 1958091) (lf 1958091))) (node (node (lf 7969822190145161576596) (lf 3383707) (lf 8117540266714912718896) (lf 7969822190145161576596)) (node (lf 66524279119913) (lf 12214501430) (lf 66524279119913) (lf 66524279119913)) (node (lf 113813078204559) (lf 7010609501709550452748) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523800663) (lf 8560027923010472411158) (lf 8523800663) (lf 8523800663))) (node (node (lf 4362346513) (lf 126452897726548) (lf 8560262132181328658494) (lf 4362346513)) (node (lf 9298023808194401697964) (lf 113263388508236) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 12691900403601495359512) (lf 6789122473134578204686) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3293449) (lf 7010555466210603302938) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3293463) (lf 7969849208440028119066) (lf 1204357)) (node (lf 99517413531813) (lf 16912449543) (lf 8560280150977884684358) (lf 99517413531813)) (node (lf 140200686117051) (lf 9372081008709192351820) (lf 140200686117051) (lf 140200686117051)) (node (lf 121510733373595) (lf 6789149494732342476814) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 11476770955) (lf 3350935) (lf 8560172043696106668064) (lf 11476770955)) (node (lf 33538393350157) (lf 819754091852234798) (lf 33538393350157) (lf 33538393350157)) (node (lf 56630687948871) (lf 17046683760) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 7674521155976508391444) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10182836929063844724740) (lf 3359079) (lf 8191210143922015158310) (lf 10182836929063844724740)) (node (lf 33538930286629) (lf 9297996781644673400884) (lf 33538930286629) (lf 33538930286629)) (node (lf 100344827939109294114947140) (lf 6493929530858903093260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413527748780) (lf 8191210134026410508308) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14832607387) (lf 138547391594542) (lf 8117504242315940200504) (lf 14832607387)) (node (lf 9150449853405299277976) (lf 927843785336537146) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 114912858317001) (lf 8560289126291302236172) (lf 114912858317001) (lf 114912858317001)) (node (lf 1040507) (lf 8191183113528157863958) (lf 1040507) (lf 1040507)))) (node (node (node (lf 303109) (lf 3227941) (lf 7231862355198526914592) (lf 303109)) (node (lf 88859811120685952419553286) (lf 138547525812336) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4362575921) (lf 1135020364117442638) (lf 4362575921) (lf 4362575921)) (node (lf 16980353243) (lf 6936804512115580141582) (lf 16980353243) (lf 16980353243))) (node (node (lf 13758734477) (lf 3162443) (lf 8117315080136474017828) (lf 13758734477)) (node (lf 130304812916909) (lf 1144016568389681198) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466157489704943750) (lf 846758100450377748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 6936696429023057936404) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 118209782161559) (lf 3539307) (lf 8117396151526836600880) (lf 118209782161559)) (node (lf 34638441930775) (lf 12080283700) (lf 34638441930775) (lf 34638441930775)) (node (lf 130306155323533) (lf 7305631306099873546252) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211025) (lf 6051225692985136201750) (lf 7584211025) (lf 7584211025))) (node (node (lf 990895282853150860) (lf 12483354682) (lf 8117450201319434911804) (lf 990895282853150860)) (node (lf 1548349) (lf 138550948364346) (lf 1548349) (lf 1548349)) (node (lf 48933972254741) (lf 6051207674188580175886) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114579134) (lf 7969876227838769135638) (lf 17114579134) (lf 17114579134)))) (node (node (node (lf 335877) (lf 3408175) (lf 7969786161343779700768) (lf 335877)) (node (lf 7046766629) (lf 100067101294636) (lf 7046766629) (lf 7046766629)) (node (lf 106115288670369) (lf 119861129461846) (lf 106115288670369) (lf 106115288670369)) (node (lf 140202699612367) (lf 7674701296663068655630) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 3288473615) (lf 3375445) (lf 8117414159328276348964) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 14362001454) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027399365) (lf 882808887701962812) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 6789149498030877360148) (lf 892971) (lf 892971))) (node (node (lf 5972959257) (lf 3449251) (lf 7305793455477668479024) (lf 5972959257)) (node (lf 104465954168982) (lf 9371972909123995729972) (lf 104465954168982) (lf 104465954168982)) (node (lf 100949364644900102929465414) (lf 7231916387398939181068) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2072825) (lf 7010483406417541988374) (lf 2072825) (lf 2072825))) (node (node (lf 6375858203) (lf 112159112429644) (lf 7305793463174249873470) (lf 6375858203)) (node (lf 103916399665325) (lf 119859653066816) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610110881943) (lf 6936669404126758780942) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 7231844337501482516506) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1646725) (lf 3522871) (lf 7969840204539308245024) (lf 1646725)) (node (lf 3154485291) (lf 117659287601196) (lf 3154485291) (lf 3154485291)) (node (lf 55531042021443) (lf 139652607492186) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134568224772871192612) (lf 8191291195521168441358) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 14027071633) (lf 3391835) (lf 6936804525309719674918) (lf 14027071633)) (node (lf 106114751766697) (lf 126451354222638) (lf 106114751766697) (lf 106114751766697)) (node (lf 13758980291) (lf 7010402336126691033100) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 7969822183543728963604) (lf 1941613) (lf 1941613))) (node (node (lf 50031738707979) (lf 3506559) (lf 7010609525898806263864) (lf 50031738707979)) (node (lf 94300641405253634983526424) (lf 9298140897932261146678) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 131405532684431) (lf 7969840193544191967244) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986667575) (lf 7305658333195195957270) (lf 7986667575) (lf 7986667575))) (node (node (lf 105563922038928) (lf 14630821978) (lf 8117459212916736180292) (lf 105563922038928)) (node (lf 69823350956091) (lf 112157702914124) (lf 69823350956091) (lf 69823350956091)) (node (lf 136354006221000) (lf 7305631307199385174030) (lf 136354006221000) (lf 136354006221000)) (node (lf 3244301) (lf 8117360110635189665818) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 8560117997202043240474) (lf 90119)) (node (lf 11476967587) (lf 15436144742) (lf 8191291225207982391364) (lf 11476967587)) (node (lf 34638576148527) (lf 9371927886321861476428) (lf 34638576148527) (lf 34638576148527)) (node (lf 136354006106264) (lf 8560009904213916385294) (lf 136354006106264) (lf 136354006106264))) (node (node (lf 1646745) (lf 3309881) (lf 7305766425083811184672) (lf 1646745)) (node (lf 11611234467) (lf 125355869110316) (lf 11611234467) (lf 11611234467)) (node (lf 97926681079912863791333380) (lf 126459138850916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 8560280120191559106574) (lf 15906676901) (lf 15906676901))) (node (node (lf 1812111379) (lf 3195229) (lf 8560118003799113007142) (lf 1812111379)) (node (lf 105564995944592) (lf 139646433361966) (lf 105564995944592) (lf 105564995944592)) (node (lf 13893197963) (lf 5903624713299868942348) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 7231970434992514236436) (lf 8389501029) (lf 8389501029))) (node (node (lf 14698373275) (lf 11543814188) (lf 8191201146618365050936) (lf 14698373275)) (node (lf 136902151184567) (lf 138550679928886) (lf 136902151184567) (lf 136902151184567)) (node (lf 8781650092566125297806) (lf 8117423153333391573004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121032793) (lf 7010555464011580047382) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1335431) (lf 3490079) (lf 8191291202118238208026) (lf 1335431)) (node (lf 8412526040113556504708) (lf 125353251962980) (lf 8560280156475442823248) (lf 8412526040113556504708)) (node (lf 139650796044470) (lf 119860592590926) (lf 139650796044470) (lf 139650796044470)) (node (lf 120960977551514) (lf 8117315068041846112270) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 11476885643) (lf 3195205) (lf 8117504229121800667168) (lf 11476885643)) (node (lf 90673421238057828838834188) (lf 98963563118638) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 98531217821735768159698950) (lf 9371981942711529554020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 5903651739295679725588) (lf 1908841) (lf 1908841))) (node (node (lf 12147925139) (lf 3178857) (lf 8117504232420335550502) (lf 12147925139)) (node (lf 11363464596172608782356) (lf 8043645206227906461748) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 114912724082885) (lf 7674521151578461880332) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210991) (lf 8117459186528457113620) (lf 7584210991) (lf 7584210991))) (node (node (lf 14832377997) (lf 12080685108) (lf 8191345261806441168952) (lf 14832377997)) (node (lf 94905178124558541550600218) (lf 117660227125306) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 114912791199888) (lf 6493920524759159963662) (lf 114912791199888) (lf 114912791199888)) (node (lf 8389500989) (lf 7674692293861860409366) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1613957) (lf 3227943) (lf 6936723457217891975200) (lf 1613957)) (node (lf 1035920284480454790) (lf 981879282806931500) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362477601) (lf 1135026961187029076) (lf 4362477601) (lf 4362477601)) (node (lf 69825364451415) (lf 8191183109130111352846) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 3154239499) (lf 3359055) (lf 8117360116132747804708) (lf 3154239499)) (node (lf 8707709976289488486564) (lf 13690830894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047028807) (lf 972859989528608790) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915945) (lf 8117288049742616723476) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 963870386017198214) (lf 3482023) (lf 7305757426680649449520) (lf 963870386017198214)) (node (lf 34638307581975) (lf 9298122882434240004148) (lf 34638307581975) (lf 34638307581975)) (node (lf 8117504253868195217548) (lf 8560009903114404757516) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161841) (lf 7231817313704694988822) (lf 7584161841) (lf 7584161841))) (node (node (lf 2214780943) (lf 918839886025949248) (lf 8191246184813662093372) (lf 2214780943)) (node (lf 68723570860085) (lf 1144016568390123578) (lf 68723570860085) (lf 68723570860085)) (node (lf 48934106587207) (lf 7010438366023221690382) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523849793) (lf 8117504223624242528278) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 335897) (lf 3211569) (lf 7010591498306157215776) (lf 335897)) (node (lf 11879653543) (lf 837764096207568940) (lf 11879653543) (lf 11879653543)) (node (lf 869299194036617376) (lf 138552827412566) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 139652943790286) (lf 7305793436785970806798) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 3288604689) (lf 3408215) (lf 8117504231320823922724) (lf 3288604689)) (node (lf 35737416622125) (lf 1026940568519524398) (lf 35737416622125) (lf 35737416622125)) (node (lf 15638143177) (lf 999902478013808700) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 6936768486617095995412) (lf 811083) (lf 811083))) (node (node (lf 14563877015) (lf 3391869) (lf 8560172052492199690288) (lf 14563877015)) (node (lf 35737953558581) (lf 9372080995515052818484) (lf 35737953558581) (lf 35737953558581)) (node (lf 122609573945543) (lf 6936804511016068513804) (lf 122609573945543) (lf 122609573945543)) (node (lf 1876149) (lf 8191075027137100775446) (lf 1876149) (lf 1876149))) (node (node (lf 10551816850932691550222) (lf 13825064967) (lf 8191246185913173721150) (lf 10551816850932691550222)) (node (lf 12953559221) (lf 12885819456) (lf 12953559221) (lf 12953559221)) (node (lf 118761685827734) (lf 7969687072256372719630) (lf 118761685827734) (lf 118761685827734)) (node (lf 3514795) (lf 8560009910810986151962) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3277077) (lf 7969840201240773361690) (lf 286731)) (node (lf 55528894308389) (lf 1106032) (lf 8191345268403510935620) (lf 55528894308389)) (node (lf 69823216705583) (lf 136353133035596) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357961290) (lf 7010501416418004992014) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1006739467) (lf 3440955) (lf 8191210140623480274976) (lf 1006739467)) (node (lf 12550758539) (lf 138550008840236) (lf 12550758539) (lf 12550758539)) (node (lf 125907840311491) (lf 139653278580836) (lf 125907840311491) (lf 125907840311491)) (node (lf 65427989127207) (lf 6051207677487115059220) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10134659219) (lf 3514795) (lf 7969840207837843128358) (lf 10134659219)) (node (lf 3959857203) (lf 100067638165556) (lf 3959857203) (lf 3959857203)) (node (lf 1679437) (lf 6936642381429482881036) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 8191201126827155750932) (lf 8389500973) (lf 8389500973))) (node (node (lf 12684894363) (lf 98965106622510) (lf 8560145035292481929272) (lf 12684894363)) (node (lf 136902151184553) (lf 1144014369366868022) (lf 136902151184553) (lf 136902151184553)) (node (lf 62127843434573) (lf 7969885229540465754124) (lf 62127843434573) (lf 62127843434573)) (node (lf 13872496543862660726840) (lf 8191147084731138834454) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1597579) (lf 3244321) (lf 8560280126788628873242) (lf 1597579)) (node (lf 30239724216359) (lf 1117019160485757030) (lf 8560289170271767347292) (lf 30239724216359)) (node (lf 4362592313) (lf 13825343566) (lf 4362592313) (lf 4362592313)) (node (lf 68725718605909) (lf 7231916388498450808846) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 9887652990688889487364) (lf 3342661) (lf 8191327234213792120864) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 981884780365135918) (lf 103915460059301) (lf 103915460059301)) (node (lf 127007486173379) (lf 1144040757645934694) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642343) (lf 6936669407425293664276) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3691192343) (lf 3309929) (lf 8560262118987189125158) (lf 3691192343)) (node (lf 12416622741) (lf 9298023803242437673012) (lf 12416622741) (lf 12416622741)) (node (lf 112713566560397) (lf 8117261023746805940236) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735119) (lf 8191291198819703324692) (lf 8523735119) (lf 8523735119))) (node (node (lf 14832607381) (lf 12214902838) (lf 7674701321951836094524) (lf 14832607381)) (node (lf 105016045559963) (lf 8412697184591615311930) (lf 105016045559963) (lf 105016045559963)) (node (lf 6107603027) (lf 7231790287708884205582) (lf 6107603027) (lf 6107603027)) (node (lf 139104060407996) (lf 8560136009401529499670) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 581639) (lf 3309867) (lf 8560036935707285307424) (lf 581639)) (node (lf 1384489) (lf 7084360466799689891884) (lf 1384489) (lf 1384489)) (node (lf 106115691421857) (lf 16643981396) (lf 106115691421857) (lf 106115691421857)) (node (lf 8523604059) (lf 7674692289463813898254) (lf 8523604059) (lf 8523604059))) (node (node (lf 79174434898054) (lf 3490127) (lf 7010591500505180471332) (lf 79174434898054)) (node (lf 8707709976289488437388) (lf 13825065006) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973352521) (lf 846766896543399972) (lf 5973352521) (lf 5973352521)) (node (lf 1117020816129425576) (lf 6789140490831622602772) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2214797335) (lf 3424627) (lf 8191201142220318539824) (lf 2214797335)) (node (lf 93696104730989123407855638) (lf 125356405981236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8707854109071898083468) (lf 7674584201973245181964) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974947) (lf 8191048005539336503318) (lf 974947) (lf 974947))) (node (node (lf 6375612431) (lf 1026926277083037760) (lf 8560226102284798001212) (lf 6375612431)) (node (lf 68723839311917) (lf 112163071557696) (lf 68723839311917) (lf 68723839311917)) (node (lf 65426915254343) (lf 7969669057857863204878) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389599345) (lf 8191345243114743496726) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 1187975) (lf 3424565) (lf 7969822190140798730272) (lf 1187975)) (node (lf 12416524453) (lf 112161729380396) (lf 12416524453) (lf 12416524453)) (node (lf 5570617411) (lf 1135024762163953750) (lf 5570617411) (lf 5570617411)) (node (lf 811075) (lf 8191237152325639897102) (lf 811075) (lf 811075))) (node (node (lf 10805715087) (lf 3178841) (lf 6789194543922755797030) (lf 10805715087)) (node (lf 35737416622097) (lf 15435874350) (lf 35737416622097) (lf 35737416622097)) (node (lf 6107537483) (lf 5460875833932270125068) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 8117360107336654782484) (lf 1958125) (lf 1958125))) (node (node (lf 12416458905) (lf 3506557) (lf 8117504237917893689392) (lf 12416458905)) (node (lf 66524816023607) (lf 112162400469046) (lf 66524816023607) (lf 66524816023607)) (node (lf 122609573945487) (lf 8117396131735627300876) (lf 122609573945487) (lf 122609573945487)) (node (lf 8121147479) (lf 7010501420816051503126) (lf 8121147479) (lf 8121147479))) (node (node (lf 10551960982613441822734) (lf 1135020364721520718) (lf 8560226103384309628990) (lf 10551960982613441822734)) (node (lf 12685058221) (lf 9298185939426093072448) (lf 12685058221) (lf 12685058221)) (node (lf 12691760790363645214744) (lf 6051252710184853962766) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211529) (lf 8560036932408750424090) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548899) (lf 3211543) (lf 7231979445490303877146) (lf 548899)) (node (lf 88255274414891845003001860) (lf 16644104312) (lf 8117540278809540624454) (lf 88255274414891845003001860)) (node (lf 8523341879) (lf 1117004865827897420) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825607806998102042) (lf 8191093037137563779086) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1812062219) (lf 3195197) (lf 7969876233336327274528) (lf 1812062219)) (node (lf 33538124898317) (lf 1135001672419770412) (lf 33538124898317) (lf 33538124898317)) (node (lf 1026932878448541828) (lf 139653412798566) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108202919607636519910162470) (lf 6936651393026784149524) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 1220629) (lf 3457381) (lf 7674701309857208188966) (lf 1220629)) (node (lf 33538930286643) (lf 7600896326860307644468) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132727140365) (lf 8191020978444014092300) (lf 51132727140365) (lf 51132727140365)) (node (lf 16980484301) (lf 7674701299961603538964) (lf 16980484301) (lf 16980484301))) (node (node (lf 14832328853) (lf 1105966) (lf 7969885253729721565240) (lf 14832328853)) (node (lf 9150449853405433594008) (lf 918836586081779770) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 101553901283135817486237712) (lf 8191291194421656813580) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 136904835801273) (lf 7674674279463350894614) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 7158066364012550996100) (lf 3424547) (lf 6789140497428692369440) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 138546787516421) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738222010401) (lf 9298194954321929224270) (lf 35738222010401) (lf 35738222010401)) (node (lf 1567320846287716428) (lf 8117360104038119899150) (lf 1567320846287716428) (lf 1567320846287716428))) (node (node (lf 13758472331) (lf 3260743) (lf 8560289137286418513952) (lf 13758472331)) (node (lf 97318390243469) (lf 12482723886) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486430125394151096454) (lf 936826794463068174) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 6125039689778361270292) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84023517546404981246148614) (lf 3441003) (lf 7231952435987167510576) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 113261777895476) (lf 31339772796967) (lf 31339772796967)) (node (lf 114912724033677) (lf 6789122472035066576908) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 8191345242015231868948) (lf 16040911055) (lf 16040911055))) (node (node (lf 990895282853200020) (lf 102260219002885) (lf 8560145037491505184828) (lf 990895282853200020)) (node (lf 855787295844155546) (lf 126456320278586) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 51132995624981) (lf 8559955861018387841038) (lf 51132995624981) (lf 51132995624981)) (node (lf 140203773386943) (lf 8191210135125922136086) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1630343) (lf 3457325) (lf 7231916398394055458848) (lf 1630343)) (node (lf 7046766631) (lf 810742498443296812) (lf 7046766631) (lf 7046766631)) (node (lf 106115557171377) (lf 138546787516500) (lf 106115557171377) (lf 106115557171377)) (node (lf 8523604047) (lf 8560136005003482988558) (lf 8523604047) (lf 8523604047))) (node (node (lf 1187857) (lf 3244369) (lf 7010609514903689986084) (lf 1187857)) (node (lf 34637904994319) (lf 688174) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027399367) (lf 846777891659677752) (lf 14027399367) (lf 14027399367)) (node (lf 1117020815994978472) (lf 7674584206371291693076) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 3825410069) (lf 3252619) (lf 8117423173124600873008) (lf 3825410069)) (node (lf 101717107859607) (lf 138550545711156) (lf 101717107859607) (lf 101717107859607)) (node (lf 61029271347279) (lf 7010510422517748121612) (lf 61029271347279) (lf 61029271347279)) (node (lf 811059) (lf 6493974572352735019030) (lf 811059) (lf 811059))) (node (node (lf 6375563287) (lf 1135012668140126272) (lf 8191345264005464424508) (lf 6375563287)) (node (lf 106115557187757) (lf 12885590080) (lf 106115557187757) (lf 106115557187757)) (node (lf 103367511432038939215151126) (lf 5903651735997144842254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1729451534465302592) (lf 6789122479731647971354) (lf 1729451534465302592) (lf 1729451534465302592)))) (node (node (node (lf 1187973) (lf 3408183) (lf 7231970441589584003104) (lf 1187973)) (node (lf 15637881001) (lf 963864884029325356) (lf 15637881001) (lf 15637881001)) (node (lf 13624729795) (lf 14630649946) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 8560181040999756775438) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11879456909) (lf 3293529) (lf 8117360117232259432486) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 17046683694) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107521035) (lf 6124958620587021942796) (lf 6107521035) (lf 6107521035)) (node (lf 1958059) (lf 7010591491709087449108) (lf 1958059) (lf 1958059))) (node (node (lf 1269787) (lf 3408255) (lf 8191345257408394657840) (lf 1269787)) (node (lf 66524279119897) (lf 117659958689846) (lf 66524279119897) (lf 66524279119897)) (node (lf 122609439694991) (lf 7231970430594467725324) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523800631) (lf 6789149499130388987926) (lf 8523800631) (lf 8523800631))) (node (node (lf 1297071879269580816) (lf 9060614228) (lf 8191345265104976052286) (lf 1297071879269580816)) (node (lf 1564735) (lf 927853680941187148) (lf 1564735) (lf 1564735)) (node (lf 12691900403601361141784) (lf 6936696425724523053070) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326217) (lf 7231916395095520575514) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3326231) (lf 8191210137324945391642) (lf 1335429)) (node (lf 125905692598437) (lf 16912539772) (lf 8560289158177139441734) (lf 125905692598437)) (node (lf 140200686117047) (lf 13825114190) (lf 140200686117047) (lf 140200686117047)) (node (lf 122610245001371) (lf 6936723447322287325198) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 13624254603) (lf 3522881) (lf 7674737335355692335136) (lf 13624254603)) (node (lf 59927477755949) (lf 837768490630152238) (lf 59927477755949) (lf 59927477755949)) (node (lf 98530627489893313900199942) (lf 138555109113976) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857454854342) (lf 7969669061156398088212) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 10182981044251920580612) (lf 3408231) (lf 8560145025396877279270) (lf 10182981044251920580612)) (node (lf 33538930286613) (lf 9371783757939645825076) (lf 33538930286613) (lf 33538930286613)) (node (lf 100344237589254090412032012) (lf 6789077436038792790028) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 8560145015501272629268) (lf 1957999) (lf 1957999))) (node (node (lf 10805747853) (lf 138547525812270) (lf 8191291218610912624696) (lf 10805747853)) (node (lf 1531963) (lf 9150512904345811009594) (lf 1531963) (lf 1531963)) (node (lf 114912858316945) (lf 5534689832924518449166) (lf 114912858316945) (lf 114912858316945)) (node (lf 1007707) (lf 8560117995003019984918) (lf 1007707) (lf 1007707)))) (node (node (node (lf 565253) (lf 3260709) (lf 7674584212968361459744) (lf 565253)) (node (lf 88859811120685952352403462) (lf 1135043454465704056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575905) (lf 1144027563506401358) (lf 4362575905) (lf 4362575905)) (node (lf 16980353229) (lf 7010591488410552565774) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046280383705464964) (lf 3375437) (lf 6789194542823244169252) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 918839882200645678) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646665) (lf 846759199962005526) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205487591464) (lf 7010483405318030360596) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 118209782145171) (lf 3285391) (lf 8191183127821809025072) (lf 118209782145171)) (node (lf 65425170178103) (lf 98963563380788) (lf 65425170178103) (lf 65425170178103)) (node (lf 121509793800333) (lf 7674566187574735667212) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584210993) (lf 6493947550754970746902) (lf 7584210993) (lf 7584210993))) (node (node (lf 2214813719) (lf 1035930177937129530) (lf 8191237177614407335996) (lf 2214813719)) (node (lf 35738222026805) (lf 139650460008506) (lf 35738222026805) (lf 35738222026805)) (node (lf 51132995510293) (lf 6124994650483552600078) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203706269886) (lf 8117450180428713984022) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 598021) (lf 3440943) (lf 8117360113933724549152) (lf 598021)) (node (lf 3825606697) (lf 7084387488397454164012) (lf 3825606697) (lf 3825606697)) (node (lf 7121298999747529801888) (lf 125358687682646) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140202699579599) (lf 7969849201842958352398) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 5435957263) (lf 3424597) (lf 8191201135623248773156) (lf 5435957263)) (node (lf 91277957943850287122169870) (lf 117655261069358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564270277) (lf 891816086956720188) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 6936723450620822208532) (lf 909411) (lf 909411))) (node (node (lf 5973155865) (lf 3473785) (lf 7674728336952530599984) (lf 5973155865)) (node (lf 101167352037526) (lf 1035926877858742324) (lf 101167352037526) (lf 101167352037526)) (node (lf 100949364644900102929465358) (lf 7674638245168773726220) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2040037) (lf 7231844335302459260950) (lf 2040037) (lf 2040037))) (node (node (lf 4228046863) (lf 1135019265209892940) (lf 7969876249829001691198) (lf 4228046863)) (node (lf 12685107381) (lf 981890279399964736) (lf 12685107381) (lf 12685107381)) (node (lf 119311441649815) (lf 7010456380421731205134) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227907) (lf 7674566195271317061658) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253521) (lf 3178809) (lf 8117414157129253093408) (lf 1253521)) (node (lf 3020251171) (lf 9298122878036193493036) (lf 3020251171) (lf 3020251171)) (node (lf 55530505183301) (lf 9298185953719744233562) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307766132933) (lf 8560226076996030562318) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14027202705) (lf 3440987) (lf 7010591501604692099110) (lf 14027202705)) (node (lf 106114751766673) (lf 1135033558256893998) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698520779) (lf 7674485122781442850828) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 8117396136133673811988) (lf 7584194661) (lf 7584194661))) (node (node (lf 12550627475) (lf 3539327) (lf 7231970454783723536440) (lf 12550627475)) (node (lf 94300641436780481776779288) (lf 125356540198966) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 131406606491791) (lf 8117414146134136815628) (lf 131406606491791) (lf 131406606491791)) (node (lf 113039213253971785714155574) (lf 7674593214670058078230) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1335331) (lf 14630469639) (lf 8191246189211708604484) (lf 1335331)) (node (lf 35738356211759) (lf 1135019264605585484) (lf 35738356211759) (lf 35738356211759)) (node (lf 119311374549144) (lf 7674566188674247294990) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260685) (lf 8191147086930162090010) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155655) (lf 3178773) (lf 7010609509406131847194) (lf 155655)) (node (lf 11476983971) (lf 917509) (lf 8560226106682844512324) (lf 11476983971)) (node (lf 4228341815) (lf 125358016593996) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 6493992582353198022670) (lf 1794139) (lf 1794139))) (node (node (lf 1646761) (lf 3326265) (lf 7674701306558673305632) (lf 1646761)) (node (lf 12550774955) (lf 126455380754476) (lf 12550774955) (lf 12550774955)) (node (lf 97926681115941660810297348) (lf 15301738596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 8560289127390813863950) (lf 15369543845) (lf 15369543845))) (node (node (lf 3422724115) (lf 3277149) (lf 7010609516003201613862) (lf 3422724115)) (node (lf 105564995911824) (lf 1144052852273938478) (lf 105564995911824) (lf 105564995911824)) (node (lf 14698504387) (lf 6051198665889813790732) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 7674692292762348781588) (lf 7315693645) (lf 7315693645))) (node (node (lf 981886983751221386) (lf 11543830572) (lf 7674701319752812838968) (lf 981886983751221386)) (node (lf 136901614297257) (lf 139650191573046) (lf 136901614297257) (lf 136901614297257)) (node (lf 8781650092566125265038) (lf 8191237151226128269324) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121032761) (lf 7305703369191469744150) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1597575) (lf 3522847) (lf 8560226083593100328986) (lf 1597575)) (node (lf 8412526040113757855876) (lf 125353386180708) (lf 8560289163674697580624) (lf 8412526040113757855876)) (node (lf 1581121) (lf 9298140911126400680014) (lf 1581121) (lf 1581121)) (node (lf 122060489179290) (lf 6789194530728616263694) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 13624369291) (lf 3227973) (lf 8191291205416773091360) (lf 13624369291)) (node (lf 97318390292645) (lf 1135006070465789998) (lf 97318390292645) (lf 97318390292645)) (node (lf 118211393167559) (lf 1144039658134306916) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243941) (lf 6125012668180596998164) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12147957909) (lf 3211625) (lf 8191291208715307974694) (lf 12147957909)) (node (lf 11363464594523139899412) (lf 105565196386356) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 121510062301387) (lf 8117243009348296425484) (lf 121510062301387) (lf 121510062301387)) (node (lf 8523735143) (lf 8191246162823429537812) (lf 8523735143) (lf 8523735143))) (node (node (lf 14832607393) (lf 12080701492) (lf 8560280143281303289912) (lf 14832607393)) (node (lf 94905178115550791936065562) (lf 963872582355566650) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 114912791167120) (lf 6789068429939049660430) (lf 114912791167120) (lf 114912791167120)) (node (lf 8389369917) (lf 7969840199041750106134) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 122887) (lf 3309863) (lf 7010510433512864399392) (lf 122887)) (node (lf 8486322021408760414342) (lf 11543101484) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 96716463925156082222497824) (lf 15301640276) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 6376087639) (lf 8560117990604973473806) (lf 6376087639) (lf 6376087639))) (node (node (lf 5301723147) (lf 3408207) (lf 8191147092427720228900) (lf 5301723147)) (node (lf 8707655931444491223180) (lf 112157702848558) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416069) (lf 846761398985261082) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 8191075026037589147668) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 963870385950048390) (lf 3539313) (lf 7674692308155511570480) (lf 963870385950048390)) (node (lf 65425170161703) (lf 119858847760436) (lf 65425170161703) (lf 65425170161703)) (node (lf 8707800064226900869260) (lf 6789140486433576091660) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 7674539171474529533974) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4228128791) (lf 12885426181) (lf 8560181066288524214332) (lf 4228128791)) (node (lf 68723570860077) (lf 9372080998813587701818) (lf 68723570860077) (lf 68723570860077)) (node (lf 52232775721031) (lf 7231799294908138962958) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523817073) (lf 8191291199919214952470) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 598041) (lf 3260721) (lf 7231952427191074488352) (lf 598041)) (node (lf 12416524455) (lf 9371783753541599313964) (lf 12416524455) (lf 12416524455)) (node (lf 869298094524989600) (lf 139652339056726) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 139652943757518) (lf 7674728318260832927758) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 5436088337) (lf 3424599) (lf 8117540260117842952228) (lf 5436088337)) (node (lf 26941189365777) (lf 119854284357678) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560262142083443769540) (lf 1044938474623098940) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811051) (lf 7010555462912068419604) (lf 811051) (lf 811051))) (node (node (lf 10805780629) (lf 3416479) (lf 7969885249331675054128) (lf 10805780629)) (node (lf 31339772813353) (lf 102266795671606) (lf 31339772813353) (lf 31339772813353)) (node (lf 131405666967751) (lf 7010591487311040937996) (lf 131405666967751) (lf 131405666967751)) (node (lf 138555109966004) (lf 8560009908611962896406) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 10551960982613844508694) (lf 13825531982) (lf 8560181067388035842110) (lf 10551960982613844508694)) (node (lf 12953559213) (lf 136352327729216) (lf 12953559213) (lf 12953559213)) (node (lf 122060220711062) (lf 8117261024846317568014) (lf 122060220711062) (lf 122060220711062)) (node (lf 3547567) (lf 6493992588950267789338) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3293461) (lf 8117414153830718210074) (lf 548875)) (node (lf 55528894341157) (lf 16643981317) (lf 8560280149878373056580) (lf 55528894341157)) (node (lf 8523341883) (lf 138552156323916) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961242) (lf 7231862345302922264590) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 1812045835) (lf 3473723) (lf 8560145022098342395936) (lf 1812045835)) (node (lf 837764100167843978) (lf 139649520484396) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 918844288368394372) (lf 15435956326) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273252903) (lf 6124994653782087483412) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403094675) (lf 3375461) (lf 8117414160427787976742) (lf 10403094675)) (node (lf 3557187619) (lf 9297978767246163886132) (lf 3557187619) (lf 3557187619)) (node (lf 51132727140421) (lf 7231790286609372577804) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315497005) (lf 8560136008302017871892) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832378011) (lf 105562042269742) (lf 7674728341350577111096) (lf 14832378011)) (node (lf 136902151184537) (lf 7527136375461634375738) (lf 136902151184537) (lf 136902151184537)) (node (lf 62127843434513) (lf 8560181039900245147660) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712016089) (lf 8560081966206000955414) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1335443) (lf 3277089) (lf 8560289133987883630618) (lf 1335443)) (node (lf 30239724199971) (lf 1135033558995271782) (lf 30239724199971) (lf 30239724199971)) (node (lf 35738356162593) (lf 136353267253326) (lf 35738356162593) (lf 35738356162593)) (node (lf 68725718605901) (lf 7305703364793423233038) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 9887797105876965343236) (lf 3162439) (lf 8560262115688654241824) (lf 9887797105876965343236)) (node (lf 95119232770189) (lf 12214255662) (lf 95119232770189) (lf 95119232770189)) (node (lf 127008023044291) (lf 1144052852273938544) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454243913) (lf 7674539170375017906196) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5838675991) (lf 3342697) (lf 8191345251910836518950) (lf 5838675991)) (node (lf 12148056213) (lf 112162266251316) (lf 12148056213) (lf 12148056213)) (node (lf 121509793849485) (lf 6051252709085342334988) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735087) (lf 8560226080294565445652) (lf 8523735087) (lf 8523735087))) (node (node (lf 14832607373) (lf 12214255623) (lf 7969849227131725791292) (lf 14832607373)) (node (lf 105015911211163) (lf 981886980865081402) (lf 105015911211163) (lf 105015911211163)) (node (lf 6107619411) (lf 7674512145478718750734) (lf 6107619411) (lf 6107619411)) (node (lf 2089087) (lf 7674701301061115166742) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1171591) (lf 3375405) (lf 6789194540624220913696) (lf 1171591)) (node (lf 2751782949) (lf 8043591158634331406380) (lf 2751782949) (lf 2751782949)) (node (lf 106115691389105) (lf 16912449620) (lf 106115691389105) (lf 106115691389105)) (node (lf 69825364418639) (lf 7969840194643703595022) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 927820697673220230) (lf 3539279) (lf 7674674287159932289060) (lf 927820697673220230)) (node (lf 26941189349415) (lf 113257214492718) (lf 26941189349415) (lf 26941189349415)) (node (lf 7047094345) (lf 846767996055027750) (lf 7047094345) (lf 7047094345)) (node (lf 1049465172316979368) (lf 6936714443421567451156) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825410071) (lf 3473779) (lf 8560136023695180660784) (lf 3825410071)) (node (lf 93696104730988573316399126) (lf 126455917625396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1695823) (lf 8191093036038052151308) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 8559982887014198624278) (lf 974931) (lf 974931))) (node (node (lf 6375858209) (lf 1035933476337795136) (lf 8117540273311982485564) (lf 6375858209)) (node (lf 68723570810925) (lf 113262583201856) (lf 68723570810925) (lf 68723570810925)) (node (lf 48934106488855) (lf 8117243010447808053262) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389599297) (lf 8560280124589605617686) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1253511) (lf 3473717) (lf 8191183119025716002848) (lf 1253511)) (node (lf 15637749925) (lf 918828889500385324) (lf 15637749925) (lf 15637749925)) (node (lf 97322144410151951708749891) (lf 1144031961552912470) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 811043) (lf 8560172033800502018062) (lf 811043) (lf 811043))) (node (node (lf 11879456911) (lf 3211609) (lf 6936768496512700645414) (lf 11879456911)) (node (lf 62126769446959) (lf 917550) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302214723) (lf 5534662810227242549260) (lf 5302214723) (lf 5302214723)) (node (lf 1941707) (lf 8191147083631627206676) (lf 1941707) (lf 1941707))) (node (node (lf 14563942553) (lf 3539325) (lf 8191291214212866113584) (lf 14563942553)) (node (lf 35737953542185) (lf 113261912113206) (lf 35737953542185) (lf 35737953542185)) (node (lf 131405666967695) (lf 8191183108030599725068) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121147447) (lf 8117306065240637866006) (lf 8121147447) (lf 8121147447))) (node (node (lf 1318945) (lf 1089620) (lf 8117540274411494113342) (lf 1318945)) (node (lf 16980091061) (lf 9298194946625347829824) (lf 16980091061) (lf 16980091061)) (node (lf 12691900403601495457816) (lf 6125039686479826386958) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3227913) (lf 6789194537325686030362) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227927) (lf 7305766421785276301338) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 16912449541) (lf 8191327255104513048646) (lf 99517413499043)) (node (lf 8523341871) (lf 1144026463994773580) (lf 8523341871) (lf 8523341871)) (node (lf 122610379350219) (lf 8560027918612425900046) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 9597722763) (lf 3277117) (lf 8117450185926272122912) (lf 9597722763)) (node (lf 33538393350181) (lf 1144008871808729132) (lf 33538393350181) (lf 33538393350181)) (node (lf 1026932878649892996) (lf 16643981424) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108203214782563297027211302) (lf 7010438369321756573716) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 46732801122323) (lf 3506533) (lf 7969849215037097885734) (lf 46732801122323)) (node (lf 31339638579221) (lf 102266661453876) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132458639373) (lf 8559955859918876213260) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484269) (lf 7969849205141493235732) (lf 16980484269) (lf 16980484269))) (node (node (lf 12684845197) (lf 8926396462) (lf 8191246182614638837816) (lf 12684845197)) (node (lf 9150418326558640242840) (lf 9371864826031473524794) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12396716465226540187664) (lf 8560226075896518934540) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 136904768684216) (lf 7969822184643240591382) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 106501) (lf 3178789) (lf 6936714450018637217824) (lf 106501)) (node (lf 88859811084653856798556166) (lf 138547391594608) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362575929) (lf 9371981930616901648462) (lf 4362575929) (lf 4362575929)) (node (lf 139103053766861) (lf 8191147080333092323342) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 11611021453) (lf 3293511) (lf 6936723459416915230756) (lf 11611021453)) (node (lf 130304007577765) (lf 102262098051118) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466154191170060422) (lf 936826796073680910) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 6493974571253223391252) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 100615582834835) (lf 3457387) (lf 7674674293757002055728) (lf 100615582834835)) (node (lf 31339772796951) (lf 927840486801653812) (lf 31339772796951) (lf 31339772796951)) (node (lf 130306960662733) (lf 6936696424625011425292) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114718415) (lf 8560280123490093989908) (lf 17114718415) (lf 17114718415))) (node (node (lf 990895282853200012) (lf 12482723845) (lf 7674728343549600366652) (lf 990895282853200012)) (node (lf 103366643761306) (lf 12483166266) (lf 103366643761306) (lf 103366643761306)) (node (lf 51133264076869) (lf 5682272792713718054926) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114710238) (lf 8560145016600784257046) (lf 17114710238) (lf 17114710238)))) (node (node (node (lf 204807) (lf 3522861) (lf 7305703374689027883040) (lf 204807)) (node (lf 3288670245) (lf 9297969755648862617644) (lf 3288670245) (lf 3288670245)) (node (lf 106115557171361) (lf 139646433362004) (lf 106115557171361) (lf 106115557171361)) (node (lf 122610245099727) (lf 7231979438893234110478) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1140973581) (lf 3260753) (lf 7674692301558441803812) (lf 1140973581)) (node (lf 34637770711055) (lf 7516880942) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564270279) (lf 855787289937690684) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 8117306064141126238228) (lf 893027) (lf 893027))) (node (node (lf 5972893717) (lf 3309943) (lf 8191210149419573297200) (lf 5972893717)) (node (lf 105015642742935) (lf 139650057355316) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232238784527) (lf 6936768482219049484300) (lf 52232238784527) (lf 52232238784527)) (node (lf 679987) (lf 6789122477532624715798) (lf 679987) (lf 679987))) (node (node (lf 4228079631) (lf 13691297868) (lf 8560280145480326545468) (lf 4228079631)) (node (lf 12953559227) (lf 1135012667535818816) (lf 12953559227) (lf 12953559227)) (node (lf 103367511432038389123694614) (lf 6493947546356924235790) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1729451534196801600) (lf 6936696432321592819738) (lf 1729451534196801600) (lf 1729451534196801600)))) (node (node (node (lf 1253509) (lf 3424567) (lf 7305757417884556427296) (lf 1253509)) (node (lf 8560118009301034123428) (lf 11543412780) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 111063963566275) (lf 136354072559706) (lf 111063963566275) (lf 111063963566275)) (node (lf 13134568226422340206660) (lf 7969930266636251168782) (lf 13134568226422340206660) (lf 13134568226422340206660))) (node (node (lf 14026940557) (lf 3342681) (lf 8191147093527231856678) (lf 14026940557)) (node (lf 91882494649641645491159056) (lf 1035953265466703918) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 99739700883462732043010058) (lf 6493893502061884063756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1663147) (lf 7231952420594004721684) (lf 1663147) (lf 1663147))) (node (node (lf 6107389979) (lf 3441023) (lf 8560280138883256778800) (lf 6107389979)) (node (lf 94298575369917379513745432) (lf 9298122883533751631926) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 131406606491847) (lf 7305757406889440149516) (lf 131406606491847) (lf 131406606491847)) (node (lf 7986798679) (lf 6936723451720333836310) (lf 7986798679) (lf 7986798679))) (node (node (lf 12953329817) (lf 14362386518) (lf 8560280146579838173246) (lf 12953329817)) (node (lf 35738356244527) (lf 9298086866831360507980) (lf 35738356244527) (lf 35738356244527)) (node (lf 136903762043081) (lf 7010483402019495477262) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178765) (lf 7674638252865355120666) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 8560145018799807512602) (lf 1597573)) (node (lf 6641602578041397330052) (lf 17046741118) (lf 8117540284307098763344) (lf 6641602578041397330052)) (node (lf 140200551866551) (lf 113257214541902) (lf 140200551866551) (lf 140200551866551)) (node (lf 122060556427466) (lf 7010510423617259749390) (lf 122060556427466) (lf 122060556427466))) (node (node (lf 10403045515) (lf 3547567) (lf 8191246169420499304480) (lf 10403045515)) (node (lf 33538124849165) (lf 927840484519739438) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217785703672605851654) (lf 139654620758136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857454854310) (lf 8117243013746342936596) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 83418980840614172431630340) (lf 3424615) (lf 7969876236634862157862) (lf 83418980840614172431630340)) (node (lf 31339638464533) (lf 7527136372163099492404) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344827885064449117683724) (lf 6936651388628737638412) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211047) (lf 7305793440084505690132) (lf 7584211047) (lf 7584211047))) (node (node (lf 12684894357) (lf 139646432821255) (lf 8560226100085774745656) (lf 12684894357)) (node (lf 34638710399003) (lf 9298086856935755857978) (lf 34638710399003) (lf 34638710399003)) (node (lf 114912791199944) (lf 5682263785514463297550) (lf 114912791199944) (lf 114912791199944)) (node (lf 1007675) (lf 7010609507207108591638) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1155205) (lf 3309861) (lf 8191093047033168429088) (lf 1155205)) (node (lf 127005875314855) (lf 1144052852273938439) (lf 127005875314855) (lf 127005875314855)) (node (lf 35737953509409) (lf 14362001492) (lf 35737953509409) (lf 35737953509409)) (node (lf 138553297944780) (lf 7231952417295469838350) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 1171471) (lf 3440973) (lf 6936768495413189017636) (lf 1171471)) (node (lf 130304812884133) (lf 12885426222) (lf 130304812884133) (lf 130304812884133)) (node (lf 4899528773) (lf 846759201572618262) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205353373736) (lf 7231844334202947633172) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 819738705199775878) (lf 3375473) (lf 8560118009296671146032) (lf 819738705199775878)) (node (lf 31339772698647) (lf 117659824472116) (lf 31339772698647) (lf 31339772698647)) (node (lf 130305886822541) (lf 7969714092754625363980) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194641) (lf 6789095455934860443670) (lf 7584194641) (lf 7584194641))) (node (node (lf 2214813711) (lf 102263507779642) (lf 8560172059089269456956) (lf 2214813711)) (node (lf 35738222026797) (lf 9371972912422530613306) (lf 35738222026797) (lf 35738222026797)) (node (lf 12544200349672429731908) (lf 6493929531958414721038) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140203706269886) (lf 7674737329858134196246) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 204817) (lf 3457327) (lf 8191147090228696973344) (lf 204817)) (node (lf 7046832169) (lf 837764094328520748) (lf 7046832169) (lf 7046832169)) (node (lf 869299194305118384) (lf 126458199326806) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1144036915530088654) (lf 8117423154432903200782) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 2214731789) (lf 3473749) (lf 8117423166527531106340) (lf 2214731789)) (node (lf 91277957943850287122137102) (lf 1135024762163740718) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15638012101) (lf 936852083230507068) (lf 15638012101) (lf 15638012101)) (node (lf 1007727) (lf 7010510426915794632724) (lf 1007727) (lf 1007727))) (node (node (lf 10268893333) (lf 3187075) (lf 7969876242132420296752) (lf 10268893333)) (node (lf 855785096552431766) (lf 9298194940028278063156) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 100949364644900102929432590) (lf 8117360102938608271372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2039989) (lf 7674566193072293806102) (lf 2039989) (lf 2039989))) (node (node (lf 6375530511) (lf 1144026463994478597) (lf 8117450202418946539582) (lf 6375530511)) (node (lf 12685107373) (lf 9298140903429819285568) (lf 12685107373) (lf 12685107373)) (node (lf 122609976533143) (lf 7231817309306648477710) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 7969714100451206758426) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1384593) (lf 3211577) (lf 8191201133424225517600) (lf 1384593)) (node (lf 3959791659) (lf 119858310889516) (lf 3959791659) (lf 3959791659)) (node (lf 55531042054213) (lf 9298194960918998990938) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638241477) (lf 8117540248023215046670) (lf 15638241477) (lf 15638241477))) (node (node (lf 7674638256168252850316) (lf 3473755) (lf 7674674288259443916838) (lf 7674638256168252850316)) (node (lf 864788446778294416) (lf 1144040757645852718) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 13758980235) (lf 8190993956846249820172) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 8191183112428646236180) (lf 8389533805) (lf 8389533805))) (node (node (lf 14698111123) (lf 3309953) (lf 7674692312553558081592) (lf 14698111123)) (node (lf 94300641436780481642561560) (lf 126456051843126) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8781650092566125297862) (lf 8191201122429109239820) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2039929) (lf 8117315072439892623382) (lf 2039929) (lf 2039929))) (node (node (lf 2617548835) (lf 14630838362) (lf 8560181070686570725444) (lf 2617548835)) (node (lf 4362592311) (lf 1144026463994544204) (lf 4362592311) (lf 4362592311)) (node (lf 136354006220952) (lf 7969714093854136991758) (lf 136354006220952) (lf 136354006220952)) (node (lf 3293453) (lf 8560081968405024210970) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p40373 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f6e73091eb0aa647927aec05100a60d826fccdf91eba07447ed538f9fc23d8c0e88e00a71b19ac395877904661a4a444c15525551fa63f48888a7174b4416d53898e0a19a43cc890f10d6258c33d83270b7a1ea29c3c86f10ab251442a538589e248da9c1c23321f948fe140923e85530aa437c538185c60b6a465c94511954dde1079376a6ff0c34191537d8f3e0a0420283a0a6f7069c2a553798646245648a894510dd4dde334870905ca09ec1e4867905424dd6489895b10a54dce185836506954dc6140830d257e0e829b7c85f111d4db66f9831f1b41495e92b8758a5a71cac3bc823325a60b7a42cc97310b14d469a8806aa6d701ac9a880b2a6d30e1420c8358a6cf1bd41635365928a24529b1c7270d211fbe4aa87ef00d54d862cb932ba65601aa996c06b265a08429afc91312b625a299ec16301114cce99e85f29027257c40949bd82da4cca4a5c96712961d624d4c9bd078a26a29aecb1114ba0f145264b11878e0f3c588535b81ca07d29acc03d0b764d4c08e935791de20264b08808a4bb0f1492e48f191e225549a75355878a298a52cca59078a299a9a9c4c90be94d4699b87eca69f20b40fa534d988618c4601534b8c5e18b45fc5349a69230cc3218c66a69319143248c228c9f31ec612864f18b54d1e5ed862d17a94d1663c8c0f0c56313a9a1c165027d4a7e63c864518c91fe694f87f8961f0c341888b0e90ef256c43b53418c7e06ea4a6c95b129a1d6299fc95511e1200e4af8802a67b23c44aa882ca677248444752cb8eee174c9658690a673234c99bc9610ff14cd60b7933381f20222998c0fb01114cbe3fc896110294cb641c87ec8fe301ac3f888f2a6571fbc4aa88d49077255441d532981e20222993c17101114c9613f83c707494c8e0a7815d0ba94c861d293190c294c7e1428034a4770f7c91d531d831a066c845531b8f3a0c440bb924d0c1e4c66449889f12054c5e39987b8a60b1dec982531581f207ea473c95b11cd24ce391858d0dd624cc2ad48cd921a2332989c0fd01114c4644f8892a61f21e4490c94512414afe37592bf111d4af63cf840925794c3639880c905ca0b72985d25312c54c261fc9232918b25cc462530781de033a982c133069d4c0e24d8690a60310641dc52ff89be022297ed2f9076d494692887aca5f71fc403552f98dee189297bc82d1103255444049339266259c46348859216221297ac5af0ba94bce34d86d08fd31fa44274937926e1baa978c5b923e125960648e528fc71f8c4b252ed8e324bb2977c28707be4bb605d82c891f325cc47c52eb87c617fe38a863d0f5917ee0888146860b17ec04285fe86030c1403f8300a5d314142808034a5cf12c42c4857f01e2033234bc66b0d2d4b9639a84b10d454b8e27c92d892631fa449886eaa5c31bac16d893312ce216a918c6eb12c625cc4984901920248c493047e58fca240296fc0bb05954b764b388faa5b713fc27d80348b4b169447d48c1928a230296cc71925094b5e2d6862b0c194b26389928490c30f5c96447e78fce218296ac3d925914b4e34992d190ba247e4ad891ea59f0a0416d52cd84f60ba416d4395872a1baa965c921128a23a2964c6f5258f10641d852c581ea0c1a961c7b325620b6a960c6eb11fe4afe4a28936a57b0c441d052bb85020c441d452b98b56174a95bc7490e8645e295ac8f912e6258a42fc94510bd4ace3cd8281081a0b843d992b190be25144bc52af81a60344014807d02814ab608681288487014c1214a5794aa29643e18a56a5570df403588830fe324f43f852a988e212d2953c04304c6080c11152a586a60e42951c05304ca090a950c809253f2584415405b80c2016c04780aca53b1d242cb529ba536413c1309060a537097412f9070a53301040b48088a52f080c1108765043d4a56198875f0eca09bc368529380aa11d427c84b2a523014c1428244a51f099413182c4a5134a2484d84c721514a3638886cea123424485084bf2135424626284cb21214a2e1d78207051d4a2626784cb21254a1e26984d50a8548be2b8922ea50b0a1c37c52838e6a4a0627c86f8a06340c4826824f208140c612a825b206149fe0298267011149f630e86f8a4f713542b285a6a4f3015426c8088a4ef1d143a490a8a4eb0e643af83909073258441c527382da07ec938c45108b6115c8a04d2b9a5640040c58d649a57068c0c68d2aa4df014c13282488003003c002800100d612743f588af92be22ba936c3a903da222e4458967103d49ae3cc861111f21fa44b187a8a4d31e6444488910fd21f944b189010c221b643d45267881603240f45265850e0b2c0cc83b6a4c70e341c78088a4c31e6c3ba84150f65497e2718088a4bb1e6c3b985ab24b7496c3d489630fd222244a483a10dce1d6292dc6d70db649663ac83a124af25344ad888ca4ab01f42fe525392e622222d2c7e312e9167e2cf80810b4948f633487092479494637883b0a49f13f4312489d8fce2272926c1770751492e32b92498a06187a923c657248b140c313524392ea49064b3888aa47f0c341d0523d841e19ea91dc287076948e60bb82810c1e1d5c1d4439592ce24ca1c9c39501060e4a91bc79d0b5a18b4306523588e2134c3ae8492a4671e740bb83a492e325cc4b852318fca25ea917c47509751b3603e808306111b2e36580870d99) (q (ReplayFast.packedGroup 6 0x506e05d854aa83302840695417850e0ec2a0ac4b10afd504e39987b6a8231c6405d8548a81f227c46a540d89021c1c47f93650ced502e0c292fca81306141eb92fca80f23844b6540589321a8aa01c4710965237e46088dea80323ac45053ff8e66135c272869ca7fb1ccc351869d04d21b529fdc26904854fe624188ad00d5174e2f585d2a7ef25fc2c153f58f36103c18687b327e7252c4ba53f18b6e1ea29f7c7e511414d8e2409362a7db027c06653eb82224fa60b1813ea7cf05c430253e5850e0eda9f1c2750da54f861ee83b6a7bf09c41c8486990d21fb2449c40f112623ea9eec09f01a54f6e3f6886905ed4f6635492df8e0e4b7a9b1c62b26c624a29ebc97525ba24a29ead2b50f514f4e38687a8a7a304d49e7c8130fbd4b9e04185f925ce1e5a9e6c09f019d4f2e18683a8a79319dc9e3c5bf11c2245a9e2c0f101a14f0e46588fea7831c543d653bf84ba4aaa9dec26b044d4eee13986cea76316b49d3c4f10c194dae17e82fb01114d8e2df88dd11f94d86018813ea64b044409f53218fda4c6e43482f8a60709cc973c75d0d9d4b7e2408676a5af1c143d452d385020ea2966c2730da54b2e39b87b6a587232447385d2a57703bc06852b384f624ba2c0c6f30b014abe23884b6a54b253447e860e82630564955412f825e04c494ec7d90fbd24a62768928a52f1cd4973526d809a4d8292dc03726d549363cf9320926713ac499523f8f364b0a91cc79f24d92c462059238937b1e6492d497f809e4ec24b9c66b2595259e203931a92c3010c94b495f8cd64b4a4adc7772605255e39792b292ab133494e49538f3e49324a8c66b274d253e1e68b1092931e7c91f49458cd64d8a4a1c271137924f63cf93249277058c95249398e4a4b3249bc051255d24d638c92de9257101495d49298f3a4b5a34ac66b0d290e963cf83a48cef19a433b411b8072046a348c66b0d21084e01d8212842b00ec10a421180760842244c03d0911121601e8484890700f42414487807a121a058c037016102b601b80ac815f00dc05740b3806e02ca09ac0490269047e01c811e8197011c0654237809608da11cc04b047108d60258234847b012c11e412180720482245c03d091508ee025823a823b00e408e449f809a127a250c04d09411276026849c894b013425244a3809a128a349c66b0d2521464b388509223259c488484b92e6212a3f9c9730fe5246e4b9891a91c725cc471487392e621ca141c93d0505005e49e8016915324f4454483d927a20f23fec93d0ff9243649e892a90cf24f443348d7927a235a45ac93d11691f764aa87dc9167255449448a792aa229a422c9551089205e4aa881690172554405489f92aa22ca43dc89f10f521c644f887090af227c42b4827913e209a237c90d08dd23ae48688ea91c3243447048c3921a230a412c90d104924be4a28936922725144a1420192b60802436c95b10d923764ad88dc9213256c489489b91362422456c89b1159242e44d892e91ef226c47b48d99136236245cc89b11711df6485877c8feb242c3fa492d921624b244cc90b113121a64858868908f242c423483f921620fa482c90b12fd1f6e4b087da9177258448248a592c2229244ac961112913de4af84f68fb3257c3ec484192be21023bec9570ef91d664a98758914325443ac484d929e1d62425c9490eb11bae49d86ea906b24e43754833926a1baa27bc8bb09ed11be450846e8507212c14147f5909a0a0a100c83504011fce419820080d71fd403547ed8fe601aa3f5c7ed00d51f7e3f5806a802f1f7c00b47e18fc2005a3eec7dd002d1f6e3ed8016a7731204383852101560b2c105867a9127224c44f897d0f6523ee326840f02ee0e8c3ab879b074a1ba43a886e30f6625d44b388fb0c290e863cf83a087531e7c1d443a38f3e0e8a1d3c79f074d1ea63cc87a88f671e6c3d946118f3a184230ac79d0c2918363ce860c8c1f1e7430746138f3a184a33cc6690cf119ee334867aa74b013c9d2534380a24d0a983c04f260d4bbe38c92eea76f098c12152ad80824ab2954c055255117ee02885faa45f0154917528b814a4a2a122c0530489091e02982468497014c12544b780aa12da25dc055097512d602a84b48967015425944b980aa12e2124c053049108860218220a76b18dc92740d3809e034a0a0c0510281050e0288142828f01440a3414580a20512068c04f01a1033602780cc819f013c06740bd807e02f2094c041025104fe028813e843f010c10f42278086089a111c04304450896021822489230114248448f808a123a24ac0450929124e0228492892f011424b53a38f324e8a9cdc7992735479602191e4a46b011491a47d98fb2005a9d9d36f05c14d862609360a763033405080a30df14ebe035811b10121fb2894c7450e9244a254aca95275e2b0c1748a6aa75f0bbc1798a48952b2fc458182e515294d660ab9358a75b43bc899833f1f054eae9d59063088241429d5c443088a44ca9d4c1bb036a026405e53a78e4e1a4a9d2c0a3019d4e8e3ce879f17614e86384939f841e0a829cec64d18f14e6e3ce879b1905328e334866b194531ae3b8877318d54e4e1c49392a7330e2409d835ca72f135c26e8476a72b17e42f25393870e02229c8d03f1d8e0c7c83751e580e200941114f2d9b563c542a98f129e4f3cb46d985531e4d) (ReplayFast.packedGroup 6 0x2e54307523f97f6240c988876316a22edc186948d15dd314e397923e97f7181c331866528ea4b545c083d90ec21e74314948b0eea18f4a47926112ee25d43b194910ea616b45fd8c5309da1c1c308839502ea09e41db54918f3a183437284ed129a0c2c598548f8dc21cbc30685ad15ad522e62b89290c7a305aa43c73509621a72a3ac6070cca198c96a947517014b561ec841925aa1d3c1d983b11eba1bdc145828d031e05f4230846307060c0c03a80ef01fa00d42558582a8eb1f944bd8c9b24c2512e3978aee994f083c33c4ac78616253247dc29d11f62b1a5cdc6e907512b1e563862928da183c580c5ad1895295620c838507ae118247dc29d158e1f944bd896d12064c4441388fb28b2326247dc60728ea18a458088fb178632bc2078b030e5e52343a887b291f723ec1dd83e714a923ee1c284610ebe23ea580c60728ea18a43af8b0117862d84186948d16052c060f783850eba23ec1ad812b16022edc0bb840f03cd2c065e28b63194e0f1496b4af9878a252247dc3f519362be455b948b11f52be639787b30ea252345db4ac78c0e51d464c841907ae0ecc0c78461070a516252ac75d15221ea23a7c3d5282d0a7614e8be50666181c3148967146a1d3c52a865d176e05dc620860e94ab18a45cd474f8666181c4b38a350f3a18a4481931114aa05dc495879d0eb61d3ca258ad694ab0ccc3038967176e28d620d83d928650a765f28b81083a1ee439b871d262e2954a438629173623fc481882726222edc14e87630c522e6c481931111fe4d943ad863d0ec228d4a468a39861a2d4251acad7158e2c0457d93d915f10be63b5894c853b232c42f879d147228d45818cab1876102c140866b09e2032417c9233125e0a7416e548d88160a044a94aa58db61ea217cc40b05f1299617181ef08b92956a438a5517c921a606f80b285f30a040bb84f10e620324a2292670ac251540f682e101ce130412882f9029a21a252acb810c5210743dc87371736240c3f2931112da2a941dd83e707ca1ea436d870d14aa2994186947782ee0e9a552cb81083a1ee439b93170c522e6c3f2896d12064c44a3b8bb702ee52343d486db074e48cc186840b154952361e28b50a8ef0e04230845f06b207e40d0826506060cc410b8244973751dc0bb8ba327622e6a5cac1771729522e55b83c5154952261078322a90f2e04a24c41f28921ee2537c70b14dd2a46382870d1521520e2d6860ea8fb120433d41e983d2326a560c3dd076507a6a3a8b81158207a4a41947ca90b1f8c3d45483958218a431f94830cc2310439b84f925b22a24630870d079a04cc3bd87a912d625a44b1885f11ce23e42eb860d09321ba4370937315de0b9416d548382ea19746258c2d15de032439893b111fe1f9442f88cb12da51fc24c948315121c341e687a8a9074bbc91d82e30f6a51e6a3c82dea90309ac183547f89e21cc42b0547da8ea2f92560c41107fe2b020f4d47503d22e029b9d47915dd07a6314863f03d2198462087370c1e23f443b88e717ca3184099877b0bae12646259463192e2bbca3c937328f71d7c5a85479845208cc3518c8e83d3143432e8be528ee23fc42f88cb03d207cc0f88a0b140e30b457784f101921cc4a2285610982166446a87ef05d608b416f54778c1e18442d684f1183d07a661681e915dd51d65e08c98a8e721ec3ac53f3819213ac17086eb8fce1baa5e0cc75178251845e08b810ebe1e643148b5127e6312aa0ac735282951c6372860ca8bb1c34a2e4bc19782326aa37c70b1815512e2d6944aa8931bd41dc819b07612f064b394488e9f1d3c3b78b0128762f02a24c62917021eec20d9448a8db05dc5db546b8192257aa2dc72728b625dc93054698616516aa33c72d24c1519638587a8a8c704cc2f585d4a89f0c44a274c698ef21dec6344ba782be04fa4b3cba7193124060bb89670c1e1b8c48053f38b5a1dd4185946327e618325d3cc75174e4e6c64d94611702312c3ba85ad0ebe2d441859463246e4fce37086e527e64982a31c77511fa1f944a6897b0dba4982537c70d14dd51863e08c96a8bf1de4119938d261f4c3c1a5545d879e1ea2a2dc66b0ef22532a2ccc9728af1f0464d52b38e624aca1dac28d07692fd627884ed17e907a620881e8a8ab032439882dca89705dc188944aa89b06f40e08fb0a88308a41704ba7974e31d2952c087010618125d3d44d262e18a45c08ba7288205dc188879d15ae2bec2d6866b0ef24a925d3d44d19322bbc3ce862917021044a2a83d7174d5156a198bb6a8a71cdc3dc544da89a31d2a28d4010ba9513e1858b18a89b106c31494491701512e4b3860f0dce4fbaa24cbb715de5106a248c4a974f0eec1f283e7174e0c440bb9440974f2e8c58c8a650b5a0c2c38687a912c623e491b93b10dca2e6c425865d0ef62e9aa24c2810b5a259aa23c6f7059131062d785ad18814bd6099877b25e9511627880c90e621572a21c3110745510693483a2a87f05940a2543d8822101c55b41e989e2032430881e9104e240aa1dc28112cd50e64388758a86f13e4330543584ce0922a19c7b90dea0ec2a18c233220d50be03e85a8a85b0f7c9f242bf857e1be2a15c161027d50a62d9894c8ba716ac2e9542780fa1812a12c7110925508e27e9410a84316ac2df541f89ba180aa0ec4fd0c721892995d32b0b29))) (q (ReplayFast.packedGroup 6 0x189aab3c4812acd563627e861eab1709b41135589805e088aac3c20f2871256e335895aab0b07746fa558382c20502ac0c41b0f7155fe0178242aafb19643df557ba0b2421c214906aaaf3058c0a2557789621782abac7ef269d55ce38982c8aae30c6c33c556f87b24b1aab6c24506b1219607082f5015a4cdc432537f86e24dfaa1cd4c1061650e2ab5c48f08e21782ab4d36511fd559e33b851b2acb230c48b556384de089aab0c4df092d557e185884aaabb126c4b9555b84fe0e82aacc2030485555e27e85070921555633d84790a95554e3588676aaa305bcaa7c0fb03f55536353867690f74e34119892310f60d3aaa5ca7714fe18b454655498b3e16a40788588aa8f0b5c11a4211863e0842aa2c0dd015e1fec44f85530939550e015954181da0332a9fc1650bba0502a9ec5bb0206047aa9dc6ed0de6151a2a6c6a30d9d15062a686ef0a8914be2a0852f0df154e614583b6aa6f046c1bb9535910a203aa99c4bf08d60474a868482aa630d143478238a503124c2478711250154be01b80e30fbd54b633e8533092154ae06f80370092040ca94d4d30fd5549e37886f70a91548e0b680ed25fd144627185a8820f10f40fa401380d20194030952703ea20ac4168809114a548c99f811d0a2217d40098109020e1db44258487121e19e2a93c06900ca0184478c8f10bd954961948128aa4701a40328809114a04740098482903b22e440e45878b7611ac24145818b02161aa7bc7330f7d20dea7b8836aa431b4c0418602aa3f03f42d4551d8a7216a2a8dc0f70b4d546629485a89883020c6205517aa1a0472a8ac30704e2544e1398796aa23136425c550f8dda1bcc2a4550d915a20429bdc6f30dda068c9bd550b810e01fc2d355098d4e1212a83c26b059554160d582caaa0713143f755018dde1bdc16245298a5214ec37c54ff84b200ec024814f25f553f60ab81030b9e04d2a7dc921109953e604b80cea9ef210411b54f58d06124aa79c0f129e315a406754ef82060472a76c26f005e0cbca75c681044553860318069097a5382a74c06700c601a4108883f101e1ffca6ec11b001602b2006c06700c6003400894dca9cf533c10854e58f2a1812a71c5c30bf95386249848f0ce21434109883b0ff602caa6fc44106fd5376056949da93a0472a6dc10502395366031806905a6023411b80b1266e210aa6bc5650bbe12caa6ac0a1019d534e404811ca9a3085411c8841106d533e41f880ea99b0cfc0ff8238a9971f045f4531b85224c6aa64c08d0195531e33f8492a98b025c07580cea98709ac11154c186160d9419154bf83fe085411c86710d161b4297fc04525fd52f63418496a97731243168c72988b16bc2d58c44a973495c4a454b78ede1db45bb54b581b6036482c54b381ce03746f8515f899a131c8af54b1807200f401d8ed2a95f05b40fd54ad8b720472a55c3530289529e3f6892d0d7d4d7614082dca55f134c9574a4b83fe08424a7c2b50441222e9ae894f07820f2c525482388160a04933888b074907a641181e90c76326464d94a703d218ec64c88231936186431483d717822e045778775247625d4a3087e30ebe2d44a2e942d151152a62a985d691f723ec5f854a78f8a2f92a52c1610289528e07680d0a9431cd4a3cc2410d454dce39a86f8a477105c560c72f0f65208e411863b03d1259e0e88df683e70ffc0f9482383d218e44b386590cb6186464c9449170218a43cc8823262e48ec56083b314de0eec3d4896918c2312c6478b510b5651a2411c3ff0f6a31840998c2d18162bbc38584eb0192208c0f58731087a11143d4896b10be232c16f856109324dca411c7311046207c42f88cb0fc615843d48499087651e20f4c1e918e9526e12d92faa8db0f645e0c4190765259e0f4944912ce2f0430c8be5247f106c5eec3d70765259e32c896717b92f066408bdd0cc22f0439b92d4972b16aca31429d883e48fc96a41f1883e0eca0f4c62903d207c431e8b9503e251b40f8829d156e07a40f8949b0539527e383947ca93b1ff4406549b92064c445db876316a2526618683bd07452ade20083f9156d310603e830697eb13b429041f183e207a414e8c9b0f921d6c64b4b0196a2321c1078a8883e704cc3bd949283e351240f4862903e218f40f9865d188218342768c0a83e72fd4580860c83e307a414e81f102ea23f44738b81293219746208c610ef61d6c0f9549987c623fc42f8b8107fe50b41db8279185a2bbc9868a8883e30a745c081e90c5218f4a4c854f0cba07c20f9cc4b28c6325a0f8cc411206209c47e88e711fe23049b283ff0ec23184099877b0bae079c0f981f1140e312c6058c8709da1c1c240851b0cee19ec12d926ca93307a431e862917ea0f8c47f88c126ca1f943ce8761185a2bbc6258c0b190e1cc43348707106a4acc13c8a890e2e4ee2a4bc111028107a60f48c9891f74c2465741e983d223ec14e86290f3a2edc5778177078249a458841e9853a07a4a4ac7c5193507a6a24829d0c0e1f140f448fb853a4c2447d549386ca5246185834ca91f09eca2a548b850e0f7c1d853098f8a326247dcc9b053a23ec984547582660d32984cc9912064c445db8aef07820a0498452d5883e1ee291fc6f507712fee140923291f7181ca2481e919310a765f2829d11f62fec314923f0c7a2e5662585ad1252) (q (ReplayFast.packedGroup 6 0x1a6c26c879127c55ad634290bf04b6453c3c88685217e096c8a796b52d9305c4b63c4e50c095ad68a291490202004c7c1833300ca173c09a8819116a1a1485f824f21de096c8a78069049a00bcb6396b522855b1e01896c589be531ab61c53d2d2e355ab5ec4df09255abe26c84b6a9a705c427286028d0b0ccc0098f8300ca0934080802f29a6453c12a90ef06a2450419582230eba1a1c8a186850b8604d440c88b52d5e5af4af585e6ad7b170c8a7825521de01a412685d9228a5ad623584a10d160912b57d6b522911a16a69802f049a0cac1118687228619c4342875d043e453c12a90ef06a2450419980131f0601a4032810100520c148a496af228a5af409a85cb038e07748a690511c5203b4b5fc579019d5af6017824d04461a1c8a196b5902a202403281012d6a3b942dd811cad6b004c7c1810f03a63fc2b57c46b0b9e04d440a8819114a22d424384a10b6e16ec345914b1dca4a440d582c8a9a70cac126802f29d5004e12694d3002644cc1aa90ef04aa093c8a796a9217d004ea69801304a6096413090ef217e58bc8a754d3849a5ad489981632d5e0e5c1c896ad2292534c8a196bd2d7e07e41268023005e4bfc8a7825b217e1a1c11156c18046006c26d9330ad7f109c3bf806900ca01848289333a66607d2b5ed6b522665aee0b196b6a9a70934b5a913302c65abcb569149072e1dfc0868ee500d201942dd85f52d6a44ccb578163049a043477296ad229216ec032810129a55ae62f894d3a9a623bab5bc5c302895ad6126802f04a65ace12190eead5b1e4c1cb55a9ab5222c2009c10d2d5e1d94b56914f2266094c877875f06263b940888ff1026e0d5c8a0801303824142009c259049a1b5404080132d63109c0fd56afad5a453c12696af06aa43bcb54824f217d5abeb5790ef049e0cac85f56af849a55fab56c24d005e095413090ef22660d5412156ab819e38a2009c6a500d201940808cd319a2136427184e509be45148a39149228616ec08f880d1152161c28785132296355c0d2801320a15aa6017832b29d55a9e12390eead4b07140df8f8302223fc2b51c5bb091e450ab50c47109a6123ab4fc16f2d3b13742fe569983425a648a5569b81c6144c0575699833a06246ab8ff101c61454b4bc08f015d59ae32e87be91a72354469889f266e59acb4ac4c109395a4e13a8088ad23221440d568f8ad238a2b46d68b0c4a1bcc28187b90ccd5a2e33094530cc55a262879532ad0f45340ec9685819a38a2b41c4e10b515a069f68e28acff13842b6967d81e2169ab3dc0eb019959e62b494f8acef15b42d356758a9e164ab39c4d7096559c61379278acdf09a48a7566d89c2180ab35c00f015d540e0269502acd3006c0118088accf00640108088accb13042a88592a9bb4cdca6e5663aa6a0482b30c517015d597e024814b0fbe204ca718134acbb1384b2dc0fb0b4159664a5891d0d2d595e27085a6a7f313842b285d9096520ee29e848e801b013423593f8801701a414c800d042620ec41e87fb101a02b4005811cacab0cb409456538e6a1a7ab28c0f70a6a144204ec15329b5026e04d809d0df1593e2ed9640ac9b13840b285db0bf9001e01c81f5105620b440487ef000e0472b25c683092153d626f94f4ab4f098cad3564986ae4a8aa94c0392a51591e01c8157099a54a2b22c46b0d1e127ab21c08d0a2602c2b20c165292d58fe01f80f30111158e2b1856f0df158f645288b08f7f1cdc3df563b8b0213e42bf95f72a1d4d361de83f712914d2e32e92caa68b4d2c9a69344a6974d2c9a256398ec218fab1bc5730af61be2b1ac1052c6716f4a995631820a0c7c08d562f8d024a9ab16c1650bb60502b15c04b098a1a3c3f68847047158a6019802f092602140945627810201fc24996258066088ab11c1052c43055c2dc961f823a4d5e9ab85ecac3b15d49d2561b82224d0a25dc4b909760204b0cc02d019d585e2bc84b2a4ab020492a5615883a584e33186670a061892b08c2452c1f00ac066560d849e07fc10a560b8af24f32001c8b525f6000c24e560989a615e4a01525f81fa497ab03c03d09924bea488c911123958165f086a717c5580e18e8155023558063fe8896abff0c8452555fd86aa091aafdc80d023957e607595f7812e0332afac043007e0b2aaf9c0df2be3023c05655ef82d61812996c1ff265957b63f787eb0ff6537640494dcabd705c426b8604abd324bc44783a6abcf01fc03e839aabcb0214043839a96472c8c5948481163d578e1b68b0cabc31aa43568c86abbf494c43555dd8ad212d2aedc8a9103157660729320abaf1ba430955d584de088a9e4c70709024f22ae9c56d298957462d7860eab9f24b43f655cd89b61242ae5c4db0925572626d95c781ee14d42d4551d81ee5472ae2c0f70b41570e32a8c22ab8309b411155bf8cea0c8aadec265048956ee04280830d9d56e64819311074556de27195b581fa169aad9c18302fe00d2ad8c64517494bce26c92f28fe31fc42f655af82ca177426b8600a5e709a497955ad88e2124aad5c5030b0956a6404811aa55b057c95655a78406087aad2c26504e61a82ad1c223254e09bc34f55a185160ec2acfc6a327f61a72acec7190595566e07d80fd08c556666bf90dd05324532acbc0f501fa151aacac1850c724bf2ac9c0ed27d956461dc958f8dee) (ReplayFast.packedGroup 6 0x404011801b006213943c794c722864f8c7c1814b2a56022430180d52a5212fc2639145228e1764a7c95eb229954ae0a5801302de576c8289145097e54aa9f1c4e5252a004c08080230036059404480d527c654a425f914529a7177430153e382223fc4047801b09ca008c0b2808900ce054c0aa9051226653e49f180ed29a6451c71485c30bba45142359544a9ff00a4066447d8a1a12f4338847d0922450a40ecee5006220748a485bb2d8a450a94ac049252a3e0a40ec0c3217e3b9401884e5103a452c2de93e7a98e450a40ec4e5103a3e0c0b2963c903b13940098101005e04ac0a593e70efe1e54899831f02362034407888506f60dfc199881d275a4eacb6594ff29f245142609146a7cf052c272803902025b3c82880df2daa046c18f93e722655b5602484e5002600c440692fb0c0a576c8a284bf0982450c8a38531091d5b3e0b78604ab5f1394ad448198b765a8c29e9142859b1dfc1c942c385861bc416641378a9e154cb5540c39dca030c7c1813720a220640b0803129ea450c2dd914926af1e3cb6348199dca030c7c195af252a04dc82881611032004c080802300364d5ca94914301aa022493c84e3228a451ca9980e32d7f143c6ab96a9834a452aad7c1552d5244ca94ac02f0062013402596bf228a43bc09e84d90d3612da342c04d2a5104de01886851dca030c7c181531032004c08080290046006c01795af252a451c271808902ca04dc8a485bb2d7e54a4b64c0d92d095afe026804b228a5b2c8775295ab5e20640618f8302223fc477280e72d6a45240b284e525295ad607381530026040401485bb2a52013402381c3228a5ace71496bf229956be77280c31f0604447f881531032004c0808031010201f406a96b3228e4a548a485bb2a52013402381c3228a38a48a685df2c2d4a56772815301863e0c3c788191dca00e4009802f2b5e18048a285c30bb60134b54914d0fbe53ac94a8551115e1a2c25156b381aa01f40408153002604040788e29008e54a42dd91492c7b1e3c302481981863e0c25e8819228a4d5c8a184c922920594195c5dd0bf9030e061914526ae450c19584c9229200c4263914727f2453426c94f92bd7072482854f982de03ecb34432b818645149ab914309b23b940a580490072004c011802f065657ac03e80d50fde1feca7c90512c7e03ec0768d57228e38a4b218291043e1d9411055eb803649e4aedc16f20a253e626c8031039245342ec96ce86570cac8a454e5a9e238a29f1c07d2c7e03ec6ab8513228d0cae34080c3228a4d5c8a184d91dca052c024812b0072004c080802f04460c4ca9e8807101a204c42092fb01aa0cac94a868b0d3643bc9d68113026a08ec2e580c12d6a4532195c02f048f0cac11140c39dca00c440c82472292030c342432d81c6451a061c5cf0296012401c8013005200bc23585bb065a54f418982230ce2121c45188a5115e030c3f5432d8b9e01240098029100e203445792fb0187127406a854f01865aaa123c819065a3b940a580490072004c01784e526ae450c235881d0fbe091c457822306564a54345875f27c6128240ec3330256008c00d802f01aa2074044424788d61394199814b009204ac01c8013005e1f7c45794f92bb6091ca7293acabb7139434586c10942170c30054f9866604ac40ec17104864eb240cc4bf26ae450a196cee50296012401c8013065a452427293572286576c899881d103217448a694f90bfa0c140b7877f27564aaaa7cc0290046006c06a808902de414407380d9228e38a42b680ce903311ac272804900260404011801b026a206445a92fb093a03542a7808902de414406f80d91aae53e4714481d88d6139402480130202008c00d85c3026a207440a88190d16229445a92fb093a03542a7808902de17e482886d101be039c3388d57228e121428695c4abb713940248013020205c43ca966929a603542e193d0a7c7170c182481d826a20742505357806253d2196c02f00620cb4342d4f522850cb6a7e88151012052c9f1953d0ce20c4c1114013805e093403480131f060cb4899825904c242fc8a7868509b2139426f91452292450caed8ee526ae0c4c1b382230ce24f8aaedc32d226609848a7825929da42fa342c32d226609848a78259217e53b434253e38b7611aca7e95db090d1a169f18684ab5305bcb1f53e380620cb48998259217e09848a794f522863b9412990ef00263e0c034806502020c4c94a875f0d161a6c8a2846b26ae452418285c32b521282342c02f065a44cc130914f04b242fc12694ea865b0cb477296b30d0a0c4c9f1914500263e0c018875f0eca5af48a193572d924522196c32d0d094d5e2e7806900ca54f42dd935691e305c43ca83968d0b4f8c8a2868500263e0c034806500c2093401780312bd61e441cb8393010a05c40b4816d084e452477290510b9e53ac85f824f21de091c345963d092623c2b1ec6710cfe450c23585bb094258f424355eb849a57aa9f1d3e30f225acab65c69b048d5ace342824d005e57ae8a782552d6523c68a185bb11e14f8eaf58685002609349f18397010a01f40b4816d02264144b6580131f065b46b6896d383924532b68c0312d9f585cb66d6a51c515b2e00985e32d4a5ad6b058e28a7c70cac3b290bf049e096c87792f3229d1a1634290bf049e096c877914f2d6a)))) (q (q (ReplayFast.packedGroup 6 0x1e14b5c400f9f060124061914f01d6452426882471dca00e40098cd3102a4144007848b0b29003e268834319a6012400782cc8687334c02480390026040426d914701ce1f7c97d9575102620344798427026a046c2f9836506261dfcaf29132801f16e48a584d10072004c01896a3103214342988d57228e037ca97950325f622bc3fd88d511e602bc2cc85f3001e1ab425042cd8b72452c2688cd3009200e400981010062451426996a1103214c46ab914701be0d0ca9792fb226655d4409880d11e6109c09a811b0be60ccc18982cc99a7012401c8013020200c42e185cb0b9e45348a284d309660e6c2a785650fde54a48a388d52d4614342c948158186453c075914909a2091c7728101004620548a284d319a6355c0d2963f229605b42dc91330f165ae2669c815228a134c7c180490186453c075914909a2091c7728039002604040188343226605b4b3480d501da1faca948e29266e4d421a1d14509a6134401c8013020200c46698cd10f165ae42d996a3092619c41a185b9228e53e6298914a86870124071952f0fda204c49681350d761afc19b833f06861c7cb2c48159f060124061914f01d6452426882471dca004c080803129f253f440a8813101204742dc914b034a355ca97914709b614c4b5154f99dca030c8a7824701d645247c1804909a200e4009802f066652fca7c8d572a5638a4a9991470aa603742519545917201aaa99d6c52d8154ae01780c3229e0ccca5f8f8301d6452426882471dca0404a9590ef275a57ac1a2927107220c4ca62811b0a9e201c45784a2aa570cccabf54f9805e0ccc12183331f060124061914f01d6452426882471dca00e4009810121de4eb4af5834524e25b041c891470626038c9d754bf8d161a3cb535351ad46023428680ae8fe319c433a8223217d122e07387f0873712cc2b29617228e037471440eb891641441cd914509ae00c49a884b3297e3e0c0b2966901d65b32a5fd6d122894d462ee85d92da63e0a075c0eb20a215e48a681c91f064bce08881b08737122c828839b228e13849798f8302ca59a407896cca5e7122c828839b0b2b451c01481c92d4a4534714856d01e2033a1cdc2470186453c77280390026122c82880e72a0620b4262804d02024bec406811b062607d421393ab02e21e4c1cd448b848e030c8a78ee50026008c00d816f252a451c26785951f0601249799145091602240768e2903a23fc40ee914101aa05bc01c810103f205f4b2f83330841122e08084dd228652fc0718d5709164d42a5fc4cf0072004c08095032a521fec2de914b034a063c6ab8ff1011e5a6a9a8c1a52a6616f48a552f38b2a3e0c0b780230036135c04480ed1c5217bc0ef914c8bdf135c0b785d90bf916560b78595228a135c195459582223fc4061914f252a451c0b782471dca00e40098023003600c42ca914309ba58fc0448d5701aa023ca8187fb015e14342474595809a04447f884cf0072004c2ca8d57011e038c9a8969a8b2b04447f8848b2c6a5aa2123c0c3229e3b94017814900ce054c0a5815702aa41447c19149226604447f885951aae023c2f79143103a45142358247228e4a5627094f8903b135c2ee86d18f26180a2f7c03109ba1e4c24986010eca04f4b5642478a265a6c3fd88a7090a19c433a8247217d1656772814b1f06055489981572292054c828805f00ce0524061914f0052008c01780f32c7e135c26e84e1228a450c8a38137091617bc45788d10e8616522f7c46b2c8a127c877868b2bf9122e28796a881873b94011881d0186054c0ab90512b5e4522061c81d018642fc7728023003617bc245914909ca56bc82886d1011203acb6646d1804656bc2728013020200bc0b2817122660c7c08d8807101a210441e86d1252a0ccc1215295820244cc00993ab2a6d1b4687793ad297d122e2f7881d252a3b940098101003600c4a9a811d100e203442088a92a8a576c286952b22861324b0385870916120c8a28671002a136493c92f30da243bc34582392bd6414406c80e71c5259e48a355eb82c205b49d655db9dca4a5440e80312a6a040400995eb228e591c0739051034a452caed84d909be4514b449142abb720740d2914b2bb6450c2878bf8abd720747729295006254d4aa28101023a203400984e32cd2576c8a196072d8a57acb5756c582c2062c08956afa0a206d406c9680abd700a40d296c920a1576e018848eaa8b004c08080d501ee591c8a3552b820200c4a9a811d102223dc94a8013004614d48a39647099a037406a80e71c5217b497f90510b8605847c185cb0b9e4534b0491448bdf207406190bf1dca00c42f7952b229254d62dd85b92286452c26f883aaa571dfc0098101004656bc3ca93ab22660c7c08d93e3aa6a0dfa2f7c77f103a030c85f8ee500260404011811d101e22142f791492b5e1e549d5913326a70c7c1bf45ef82023b9408e881111ee1dfc40e803126a6450c26f85f50bde130c26685c3228a451cb5785350d8212429a9cee50202047440888f70efe4d4a40ecee5020200c46ab881d27c645240ab811d102223dca95877f0eba5af49a99142aa573b9494a8d57103a4f8c8a481572bb6040408e880d00265514a9580d729fe38a2aedc013020212f4271832d2a5155160808157023a203494a801301aa54aeb0391430cfe1b529f1d2950026) (q (ReplayFast.packedGroup 6 0x451c08e881b229259340ec914ca97f0134166800f1f060434772803902223fc40028013297e128c24e868f08d6453c8a1826f04ea42fc899831f29ca4bec4069630a9cb0b340078f83021a3b94002807f0026040401480dd01ae451c6ab8535017a046c14894e6a97f003c7c181111fe2025402682cd021a3b9401c8005010e004c0808031116222bc3ed87df08d6037406b9143228e355c368c535091d0b360078f83021a3b940888ff1000a020c03f80870052055c0aa914922661e4c30185db2d0d003e0028083010e0b342e1800f029e054489986d1229149b604180870bf92056443837e8fe3573c35d400f859a170c00280870106003c2fe9148873712ccb2984b6801f0b342e18049000a021c00980310b9e172c8a2914d09660e6cb0b85651c52451c266800f1fe2043c77280390fde1fecb5287f120a1204e28a8685811a52fa007c2cd0b9645342e791450062001404385c32c2e003a166c815059a204a241c0d71aad0b3624191330d0a45240a888151036001413a914f09a204041664483902a120c409cee5021e3fc40e881d524da38a42b6914c89070d8c342914902a2205409580050202206c08e8807102604d424193ad0f1659ba40dc005010e00c42dd85b92d4653e48a1448390360d8c342914902a2120c828812b000a020c03f8013020204d49d68263217e0c7c939d6b106fd206e1b18685229205440958005020221f4443881311ee04d49d68269229e13443c585f28d0b04ac0028013020249cc899814f29ca109c3428e2910364eb4134914f0f0e54ac1bf887f1012046ca7e552b800a04ac939881b275a098c85f86851c5244cc18f94fd9dca043c0e88ff09037539421392732266053c0028083010e004c0808135103622141be877f0c0953962419051000a020c03f81faa97f035c057527389064144002807f24e6001413390ef04da42fc0ff8275229e2054043801300620d14a5f881b108e08e4a9895470d164514aee8e28a97f040409a814b03a63b940878ff0902b451c40a800502963b940a79133090641440878ff100fe074c939526d800a01fc01481d12d55205640a926d1dc94f9e15786f8a4db043c9368ff0a6a3005410952958aa25a5240ac00500fe00a440a927181ba5a12936c00500fe00a40e89684902b045401c848320a2012409580130062044c06187ef0ff61a1471487f1831e452c0c58d570a2a02340574685800a01fca7f4483800a01fc0de8ff12d4a5a02196d50b0009091e01e84c725f504962a784b28013135c0444005800a0024828810d1f06043c0de8ff0818712f40924009800a059c00480c32cd1049626784c701d74f9c8a740c3821e3fc40868f8301da003e0e88e28801300248a38005005e12f4007914909ca135c26e914f228a450c235812503420674b4c914b1aae1fec28a88a70fe21212007c081000a04347c1810f1fe200a4007914503aa0744b59400f800a04347c18151097a02040049147021e3fc40808029005e173c061914309be453c00788af102604d40e883331c5252fc067854f0945030e0868f830b9e12f4040802908d6003c45781370939003e3fb9698801300140b3810d1f06008c00d929501f65b048a480892286054425e84e309aa453c8a285cf08d6003c45180090b6e06848a5400f800a04347c18101005e22bc40984a1026a0ccca5f4009800a00bc24386710cea42fc0928222800b004c080802300363b94061914f048e03ac8a484d1001e0cb440a8161000a451c07d96c10112450c26a85bb0d0a4512002c00f102a058407591491dca00142dd91430012013402391451c52134c076966880133b9400781111fe220540759149000a0cb4061914f09a2091c01c801300621fac99b8009010203ccb518d570a1a5a5a004cee5020200a400781111fe220540759149000a16e48a582470186453c2688013065a00e497d880d02360c4c3f59337005e06946ab808f015a0a4410f90bf063e44cc00481d72d0900268a0927112750016007881502c20cb4061914f01d6452426882471dca004c0808023003654a408e804d008e0014004880d228a38a43fe88a901da022426991432d365afc2414815865a003c0888ff10186453c075914909a2091c77280130202414440a914724da450c2dd96b526b254a4003807d0efe1e2c0258427226643bc1aa8398a4db04447f884d1002604049369529009a011c0e191451c5245342ef9608a4db00e4009802926a202042699145026e1d0c93653518b72452c0888ff109a200e400980312d4620642868d57011e02bc3fd88012a0623648a285930a9e070c25985df22992056007811103623b9419680c3229e03ac8a484d1048e004c080802901ee20548a185bb2a52013402394e5228920567728013020200c426d85352d4654a402680472b8a5a3c8a2432d801e03ac8a48ee5006220542dd85b92286452c196905101ce037c8a38d5709b62062196c1612d8206941964cd381ce036406f91471c52574c6ab48158186453c075914909a2091c7728101023a204447b87850be916562dd85b92286452c26996a1103214c4196c32d1aad0d0e2ef839a801f030c8a780eb229213441238ee5002604040188f830092003c8a185bb2a520d0c2e185cb0b9e45348a2839b873613548a380e301ba355c714848b8af253121a1c4d1059b) (ReplayFast.packedGroup 6 0x13447d6869b1eee07fc355880185220a64a9a8f82819705ac91a8604801708dc2388063097a002c7a080cb1f5a13447d393f91f56571c68f808f128614342988fa90c1602bc400889b0c650cb607b832c819712f411b800b1e82032c68f80f70a6a531c2d140cb897a11c411b952d29aa002c7a094f91ed6018c04789430a1a02bc3fd87f7108a200ca6392a90d363ddc0ff95b71f06032c6e180f112fd250e0058f41046e250ca63c5650ad23eac0ec8dc2a4bf09cc92f49438b3e08da005d52b1a3e002c74a80112d41149605380a50df1004625e8471046e53e40088fa709a23eb4a9694d5021e3dac02a80450a4a1be4052803503fa0a14a9a8f8305321aae23894f929c23daa008c10f02d656b43b28128801754ac68f94d31f5a13447d394c7046e53e47b58055008a019c03184bd2a623d640b785a90a1a53c43fd880b023a0484008831f1f22250c93f8f831eee0a6400586ab29b24fb46e154f18d0a02bc6e1808b29e154c6a698fad09a23e9ca638471046e4fe4a74cfab039a370c2b493cca98f11c411b93f91f5603ec07894c71eb1534ea9581152a62347c11b94f91ed611c402a8045097a5354a69952d0df2029401a81fd050a5a8429895351f060a64a74831f1f22539413a92ff02da06eaa9ac0fd04e60c0aa99c0fb0b5154c611b85252d41534e25e8471046e5354a958d1f008a00bcb50850d29a6149429986f8a9ab1a642b384b4a9a7015403394d3101a1ff43428dc301e215a4a6a552b846e12f407b853503163d642d185650ad253f67d594c7839a370a11bc471097a3e9426794c71f59032e0318069097a0b4c04a823701961a2c2a784b4a9f312f434395aca9df59f46e154e7825206eaa72c0fb0375534ea6d811d1e8204040528034a97f20ac99b850d00c612f404680ad05220a647b594bf2cb63d62a5fc50d039a06fc7d58f41297e3e8428b84bf09923ea47d18fa70c32176433054bf80ce018c02e8069097a52fc7d195031f5a592c341826f00660882a5fc4bd08e24fe4b258fa709a23eb2a12c0fd0b410c96186934d2bbe0c92a10c70b09da18bc28d533182c24cc2978c0ef12fd49ce3189420a4e313ac28d522189aa12d216ec72505b9485e335871f1261334e3ad8b418ec62d4a4b9c7c71931234e20c874e903b50942a445458a8a152438895ac903710641c148198dfa55322f8c0ed2799165632c861e88fb0e041ad4383870a0d6a1a1d2f11e350cae74092210aa6485a166c49b0d5225ca09bc14b29dd0496b1c8496823f59942a888d281d7058c1a9813e81874bec009c8f30be5003e2c092af2d424a4c39a8584800b003c8a480eb0b8649b4002400f81d6170c166800f1f060434772803902223fc40028087002600c4061811f10365a8c2dc91470a1a452c40c8d5701c65a5c3fd88010fde23640268593024a4512061c4c30186451208fc0eb059a003c7c1810d1dca0014041807f0026040408f9145009a171c8a6811d2a52203c669888520a25adc19981fb084e0e0c899837d2a6e1e1418f914f04de42fa08fc11f000a0b340078f83021a3b940098101023a54a4408804b11ee43bc2fa826704d244cc3c5914e823f001403f8029023e49c48a3411f8062001404380eb0b8612cc2b48e290062003c7c18343229a04440ec8ff081d70b340078f83021a3b94002810101d64514061832b229e09bc13a8137217e44cc8a4831f08fa047c40888f70f1217c223ec0050656453c13490ef009603ac8a281372292030c166800f1f060434772803902223fc4043801300621654a9a96a30fd6355c28693372d2d0cae075914501860b340078f83021a3b9401c81111fe200140438013020200c4195914908fa450c40e826d04c644cc877878b00965ae42ca96a30b721fac286914b266e5b0a40ec47d22860cac8a480eb228a030c166800f1f060434772803902223fc40028087002600c485f881d0b2a5a8c2dc850d229614f46ab96970ff6202c3f79631009644cc13390ee903b0cac8a480eb228a030c166800f1f06043477281012c3d11f60078f83065645240868ee50b7603ac8a280c3059a0404b5c832b0f0a4522195c6a501d645140078f83021a3b940028083010e00c440e85dd2266180c25984b70e6a1a7c91a875d0ebe098c8a190bf0cea0c7c5a040c3801e3e0c0028083010e030c8a784d106564522061c031001e3e0c061914700c60b340868ee502223fc4002807f00260404014826904de09d487790bf22660c7c09b91491036047c40687fd107a292cb06829108fa5a5c2648d5722860cb629a80bc826f003c7c180050106021c3c794d281d700140438031026e12fc26280ea826f003c7c1810d1dca001419690ef04ce44cc13190bf063e0b340888ff1010e004c0189631100e2034457883d026e4534939849d002a11ac10a91430ce2124a939c00500fe00a42a785592d5504de0078f83021a3b941668005065a43bc13190bf04ce44cc0888ff12c6201fc0148137001e3e0c0868ee50072004c02682cd101a4bec6699051101e221441e8807115e001419690ef04ce44cc13190bf063e09a48a7808300fe128c24e8015042a1aa4939432d800a01fc0149685000a01fc01494bf026f153c09b832d228d52fe0078f8302223fc402682cd021a3b9401c8013020252fc00a849d116222bc40487df01ba))) (q (ReplayFast.packedGroup 6 0x77c6d056dd9a8633c40ef8d1887b70f6ca0b56db8b723adab6cc5ad0c9613c430a56d78c9624a2b6ac1cd1b7d5b3eb67904e873301fc03e8398ada73fbc89e860b22755b46ac783b6ad9f3fbc0e1913cad9b16f478b453f8a5a14fc37c56cb90ea0d32a63c66b0ef208cca6356c189025b04b62c5ad2d895b269b288c127715b162768612a27344ec89c85b91dc55ad631596b4ad87212c48756c1aad219eab5fc6ed0de6150a239c47309295ae626e8492ad6b1bf435885ad090213b433b95690c255ace728907d038a3ea2b58c473091d5abe03588d90b255ab60de905c9dcf455477385b922a51fc626787f0ad5705ac09456a986165a12b53c6f30c4d5a969608612a7ef1bd437b93f6ad4705940a05699810a4d828d0d1a11dfa16ec8c9568f8b5a184ab44c3ff08022ac2b43c5410a92011496d56858f3a16b44a5469792421a5ab40d1731dda16ec8b0567d85020c44b3cc23306960b6cb37c85f10f159969ee80d32cbf02841db565b821a0502a21c31102ee16bc92b9442acb35954ad98620acab141c30f565189fa02ecb25c7190a95591e10b82088dd71baca2a538b84664e2cb03564585021cacaf4c79f2bd1590e1de820f2ab6577c9bf563f87920b94b1ec27b274158e696a86f529e14c3e119930f2c631aa49c6562b89b212caa61c7192b3a530c164526b89da18bc935561f8f5a585e37687b8abfb0f0cafe56078d4e4e32a02c8cb10be1c94064945505c21d2411494050abd556e18683c32ab557fe447888d26ca21b433c8787064557f6186827f0742223c446885510da083c9d0832305c60d8c22f53f38e624fca097c049025d001e0a98006aa3303dca8c411f81c6047aaf5c1572d71003625f800cabcb0954b1555dd82d25952001c04d0005576e26a85a6aa6f0554a9b55d389b616a2a31c77b28c5516e3cd945a92671c044994b118f3e2c42400c4d1100156c6ad88baaaa431394a90487b8ef221ea5cac77b1729240632689009127193444952e7810a4b9a4b0c26312c153e618894f8a97b0544a5e4fa384e63e8a998c0512661571e0aa9630ab8b132cb2255af81ba590aad6c24f2bfd548e13a95228b0f130c2c3553d82a254f2108c259042107a632081e8a9971f24a6554958fa25252a30c7c328c1080633782008fe719bc3f9446f8cda11ba4aac0e912a9241e1378906aa5b138ca9654d589b25352a75c26f29d5554e0b7966c91e309d4478554d89be592aaa3c2692d9520ee26e883a9497093c52555358dfa554aa92c1692a49256e394895aa9af1354a6b553187c24f92a64c0d72991253e135894ea96b0374a5a54b381d252caa55c163295529be37f8a6e95231bfc54854678caa519a4a8c77112a125163b8894492571e7c495552b89a656b2a01c4d328054ede10193b6a9f309fc20483a09c8b07140e48e44a9e3107c1d854efa5b605f41db54e998961bf462386ff0ec2313a958d2b128a94c7e05d84fd0c4a152c37c817f0306123498f54458c965112a70c3f10f59537e98c83a6a9b3080c122532784e24c9aa69c26b043d531e4a58875069552fe26680e90fbd0c961de8324a97b173c0858134a95b07fc10953fd810e4aa604083069f470adc181494381e215b49e649078d06088a44dc10502ae52b2400c26102ba1fba319c0ef27d9002e31988011e82002c7d084c91f4e12fc7d184c71f4a12f4302830500fa05bc2ec94e91eb118ce319800b1f42131c7d284bd29de20047a0889b0332347c0058fa109963eb42648fa70f2a131c7d286332b6e063c7ac8f911f061104033806303ea20ac41694bf266e1a1244dc00b1f42132c7d684c91f4e1e547c884c71f4a18ccadb8f830882019c03184bd1f52546c68f85170b4e03ec0788f591b86219e34287f98ff207d2319c00b1f4212fc7d184c71f4a15942b48fab1b8618cc0e68f588c6720047a08633031e3ea2319c00b1f42131c7d284bf1f4620047a081891d2a15947d592cb0b7a18cc3268c508c67002c7d084c71f4a12fc7d188011e82062474a85bd0ad2370c0c58d1f0a2e18cc34287fd120d2006400800b1f42131c7d280fb01e208de11b8f589003002c7d084bf1f46131c7d284bd298e169a008d3fd0d95002e25e800b1f4613147d684c31f4e00447ac816f2c7900460058fa309823e940088f41038606fc7d58dc30d5715b49e242c5888a07d211bc1bf1b85049622181f481971bb437a82c4804f219c417401180163e8c2628fad09823e942618fa700c612f400896510d0609bca7a94bd1a3e009c01880330a1a14c41108291019602cc3fd8881046d032e0b780fb25fd00460058fa309823e942618fa7097a004424b81251f521d840659344824b049430c942f0bce17f2065c5a924aa492c2cf40119ed6002c7d184c11f4a12f428685350a62032c24980270062347c0058fa3098a3eb42608fa509863e9c022806700c601a425e80110ff6220411b816f01f6062430280891d2a1dfc3ca82731f223e0c18f94de846f13147d684c31f4e019c03484bd1eb206ec0b581290c0a0c4c3bf87951f22110c1bf40cb80163e8c262867f1f59004640080b2801712f423882370016123c29a85311a3e3ea40658f4100223a542dc8fa7246a18140b781ba819708dc25e8471091e14c429a8175037212f411b8471091e14d468f94c7255253e47b580cb1f4e) (q (ReplayFast.packedGroup 6 0x5f7e925818f248d29961c0847d06b204ac11481e714ca0b6abeec6f505915f6e31c958cafb3123423b57d78306142431357d58dea4bb2be9c1852fa30f5c5e057cf8d623212be6c4fd0b295f2e2d585eb0eda33844a656518c725942be4c40b01923972be3d3852eb605dc5cc57c5a74631e45dd8b551862324c2d6830d2e6e0be447e57c3a4a651dabe0c1b5037602640c3564589e219acb2257bf81da033abdec0f92f77099418157a184fe102cbc9c2e928a9530648e974097f7102c5fd4915981e30c42c68c9886e3245459741f186e207c4bc9871707e25302bc5c185285957d637b85070a1257d401a565baf3e5e341d696438de65e5a48acb510b1a2cd2375c4212f3d07c60f896430dd6596c1f183ef0f921d845de8a8f18222d5c48a8c8cacb7532c375c6eb03e20f8cbc9558f8c765e42918c66b0e5248c29f0c61f0336189a0f8c1f12cb65e541b841f1a9965e2cbd2965b06e206149f086f704f207c4bcb87cf08762e145798c652b1e16ac320865b28c630c4474974790be5d1abcbc6590c4d5e462ca86f32f195e2ea6597910efe5e5c18281f1084e1f3c5798b8518ca0b941b685eb22925e2c8c05797acb60dc40c286592da107c6b2d837103e25e560c2863b25f95e463e78a8c83e3596c1b894cb030a07c2b2dc7d32f262edc3b087d32c862a246058c87122a1d8c5a846ebaf261f4c9dc8bb706e25e743b087d32c861e7c5448c0b190e2bbc616870f04fe13ac33482e50dd5530631d87ac8dd71cc43754c238b1a308aa1cc65b0f7d4ee61fc97a099935cc45a6c15f2cb50dc63e483708f03414c7c281c51c550dc63e98c9b0fa65e443c084270efe5e54bc997970f3a16b4276862b2f7658e43b0943907260dc414387172a621eb40ba92652d8a063c10588ff11fa4d94460886d27722d345be94c1158e10f466457bbaf260f8c3c054398b5a1e74b1c876117022d446438b0115121dbc33483c928715ee610596c0a5c319ac395823325c15c5646093650cd21c1cb8a93b8af6f1f1c54457b58ca6316aa4cc3f929315ece33487072d8651f2bc8d6430fa6302a3c0d7932f221d8c3cf87612c861f4cbcb8b511816321c57785ad061a19a49a6888f111a4d944a6878125bd5ec654482e515dd18de31b93c0af5f1f1c5a857ada5ba51c2ae1c6532b855e9e39797a6af57291c91e8aeaaf535ea432a864d18495ea663d864b18655e9e3968accaf4b5e945aa83c915195e961e583cd14a1532e21394cb0f9e3282058c08d01ae02c2bd1c30d16195e862008ab4af3f19643dd579d8cb64b2abcdc64128255e6632092caac87590c3e787d319324bac5db57918fa62edab21c7cf2f2a5e4438a863d0f5a1d841f887d315122d445778c8707ee590abcbc7d318e95e563b197938f9e5e463e98c98af1f0f74aca578d8cb21eda740c0c90ca23a02b77d6ef28a95e2e1cc82fea50b13c40bb83f90c96493210bc3ed050e4a1449a821729dd5e2626d8496af0f12045d957858e16301abc1c1772d895e0617982ef148d5dfe20f83e1282d5df60508588aef707147135779ae12152abbbc16f03f553c614394f0ae535b1c2729728aabf1dbcaaf57758e661a72bb9c4dd092d5ad60bb96b4aee312049e3972cabc703b44bf437186e2578a9b1c5ad26c55dbe5c9862b17555db627e8548aed7230428d5727ae4e25aabb4c66b0e5213c449742f98cd60be246ac80b11a93016318862d18095d461889750aecf134406157658e6a1a72bb1c7992ec316acb8e575f8a06188aba8c5ab2ea15d7633a8484aeb718b4a41568f8c5a5a3aa54c1330ef652a40f654758ef651d2bacc0bb06015d5e275892eaeab032417057538e6224baba8c77b13795d3e02980550d455d3637b82c6ae9718b4ba4c64b27615c3e2d6970eae8f1004a2a5745a672164aba1d6c5038624a2ba0c71f0d5a1dac349573f8e261a22b9ec10502355cee01c803d0b815ce63888688962b163458a573782ee5b62b8ec66b2e3952660bb96c526325262938c58d24e15cd63bd894cae6716ec85555658176549c976537faaca2fd248ac70f077a083c240937f122a19eab98c96106612fd63158bf4ae5f184c37483a4ae5b1204a9a572b892615026b5cd6b0a1e35a2b94c0830da95c9e42a82a2ae4b537cb625723911a184cb90c6e512995c7e2d681770dce5b12b8ec77712994b4616d92d10d2520ce4848832ae3719ac3b59684ae3316b439282810f3e1c04b6292c10e9a1d5437357178e661a7ab8ac279125d5c4e0878128ae234dbca2a46e78f3e23f4481894d26221b9c1d456e989ba123ab62c62b2d8946860bb924c9def5ba477b91a0ae1f13c4309570d8f3e05dc960c62b09da4b02b85d0b51c0a077c7b35647850a591ab84c6ef0dee0b2ab83d4c5036d5c162a084d30a895c0e021803f05855c060c3810f0375304e38086fd18255bfe27c8548adfb00c40c356fba336144c6b656f98c565b02563c76f158d5bde82e8e35038a3e2ab7ac0f501794b0696096c4ade7417c7e981d51ea95bc6a2a96d92ddf4b7442d42ff84e20bfab76cdf51eb2077c83f56eb822203aab74d1a10b7216f48c856e79c023d8c0ef90b0adcb10d4a7ed4fd039207147294f9b9c8a3e6ab71c21b06613bde77b85b71df53e6e8378f5703be37ca722ce451f3607346e056e18b764152b6fce8b1d8e) (ReplayFast.packedGroup 6 0x5f160f897ab97d21f345f25795880e0c440bb86e68d231ab434857158f8e2edab86cb17146a2d5aaefc40b129155c637e82e9194e4dd69ba93a0aadf0c34193546d85c60d8c23254418f8e3232960d79d179d1696a95854289770c3413f820f074e577c1934375881e556a166c2cd0f8e0dd416687690f3612eca2085ad2ae25ad433486712e1a18a431e97150b4a120438392c1176d4f5e32693d7247516965c9946d02ea2b14326923b0b4a183a960d56f28da234c13c81752d8a4b0447f872f26ca5eaab8ac63d0cd21e6c3b18b17165e55bca36870704f205d4551872f25815c3625d83752ae20fac5db841924a15ad63b08c86aae35104166876903e212ec1ba8b91157e193491d897525ba24a4a25d2eb179951061ba84bb03e21adc63a97d3176d1ade5ed8b910d6b0f8cbca4375859a1f1c35a94410b5a12ec35b83eb059a1da43cd81f12d6a18a431e970d2ae2321c3348a0b140e302c5a8837509da0c34544884d0e2e512cb8a570d8ec612eab5ac6b5288216b425d86b707d60b340f88761190e282c503876316a20dd454495ff8e2e1eb21bac3c306e91ad616687c7097618ec35a83eb0ec2321c3b18b51061a1eb437786fb0e2e18945448b0102ea09fc1e195ff074d55c63b084baaa6b253447e860ca8830b349edc7c718e94a5e18683c32ab6083caff48718f8e2f9235bc2cd0f8e1ad60f88be486eb0c3413f87690f3619a4384820f109a1d649b2885510e24c4465393a1054a0c8c1d086b70d6a03841ba840d27b520ce3b08c8c859b4a5c25d82cd10660fd420c8bbd15ea1e7c1408761191a19a464d86b10dfa1d8c5ab830d2882319c2d585eb0eda252c3ac884b12b24c44487878d2ae20e82a20d297059a20cc20c8bbd09762bd41fa944118f618ec64d8761191a1bf433482810f3e492c619953518225cb4430890eaa6b18ec9e0c3eb278151061f5817719365c649dac5ff182120ce94b84bb059a20cc5de88d32fa651b45478c7b02ea29961f587630ec22d5c6468709041e4bac9288c110c525b02419d29709760b341f5879f1936299431d8761191a19a44198c670b561db43b18b57061a212c487972d27823042419d2970976326c532863b0ec2323437e86690f3e492c61987230ec62d5c1868af5050203249da8c1109d620ccb9653b588160a04bed93b50c8205d41d49239111e04ac42f944106c1506e929890e94cb4a5c63d817709760b3464d83eb14ca2bd4205971918221d8c31e84f90e2a2d5c3b0830d191a523435886fd111e4d946539535151e11e4a0d4a6598f605dc61997a90e465cdc47f890310be209c9888af50502102ca468a65061a2d5aa2bc38106b14a5e25d82cd07d6107451a87b90f761d84b0f87370c8218a431d863d0ec64a5c3dc87370e3a4c5c74087baa52f2edc5d58bb317322e4c2d693a72ad25cb2740c77f0d961904740929728ae16b43cf81770816183cb8c88fd165e302418682f8a8af2bacb5a8ac4a52f2bbc6478c8718160a0433587072e193a062cf8c7518e630945718c030d5a102c2c691ec859b07c45f584bb03e21dfca2b83f52fd22afc3cf8281252e0c145ec85ab0eda5f145ed863b17ca1d8c593830d059a05d41d4888d129a19a4bbe42cd859a196cbaf42cd83e22afc392876d0bd616ac1fa8bcf0ca23a043da876117c219a4166884d280a2f8a740ce810c46142406957c58eda16ac0f886472fde5c82bbec76117c15c860bb879f291a1b9c44697210c294a5e0f89457157e5fa4140879f07ea12ec94b8bdb0c7619643b1859524965f6c3108b2709d22f3c5f28bcd0b3e05d49ee830d0e6203242c68701075232d495f52978f3e0fd40f889cb0b5a05dc5f297c52e322f3c5e687370cba1d8c27c8715164e0c34a46888d05f22f8c25892972efa4a0aa2bc1f10976515c5c883e32c71515e0f88abf0efe102cbf6830517b217ac3b6945717b650e45e780c91cba4f7449b80d120363ec407681bd2111515e2d5840b02ee191ca2b97ef861a1d8c59357edacd62f3cbe28bdb0c765f1eabe86f30b295f16b9b890326221d8ca46830d164d515e3cf8ceb0dce253430a888d173512ee25d94572abb25cc650545783e212ec5f4841d0f721eec98b8c990e3a1cdc3208c930d5a30c4a2b979f18ca16ac2f5955ca8af12ec0f88be928ae2eeca2cc3d72c71515e25d8c7903e22fa420e87b90e6e4c5ca2b839d2f89515e25d81f117d210743dc873718624c5c6498c9907020d641149741123a4b74b9b44bba8b212ea92cc7cd28ad218639884eb126112eebe387cd0f8207c45f284bb10c25f4c5de486183e221845f244bbaf8e1f3425d9456a3c733ac92c44bb8efe5e7cbce931715de0c146308c2d191e102c2f5849b0192478c25d8e5caf8f5164be357e9883a107c5c854598f9a1dfcbf49458afd75d4c47f57e382ee18b4919889126221f944b797e2afd31f340f8841d17c95d4e2789752af8f5f1c0f887cd17ca1dfca2c88618f7221845db57c78efe5f1c18287c12fca31ec63386630bd6191c8f897e788162bd2bf2c7b90f765f8639b8660af8f1f34be3840b15dd5f1e3e087cd15de0e740f88be50efe5f8457c83c511224c443f2896f2f8e31ec31681772fc71ea436c968eaf8f1eecb358c750c825f1abf0d459050259ac63a8b51185a05dcbf082e32de15f861c083e508bd))))) (q (q (q (ReplayFast.packedGroup 6 0x25cc54286692f2525ce3bf83050f3e0f641fa827f0752223c446885f12e64a5c1e197cb18b9238e45082f907d6238c31d93db18f5238e1ec83f50f5a1d8c37d871711c62dfc94b97b7151d2dfebd78b5691c71d84a2096b491430be41f585ff0ec22ecc5c988a117565dbc2d68bb70f8e5cb4bb88bbd121e17ac47c8ba52e924d2c5cc48a185f20fac2ff8b930ec22ecc31d87ad2aba2edc376972d0f6e5e344878641174a238c5ca42f991425fb448e8b7f062216b43ce876f15e65234be9888d0c820be4a098c9296ff0f642d6876f07ea18b4532c3110f3a05dcbca97232bad22863b783d907ea1dfcbf6879f06222474a0088a118f22bcc607828114ca0c1463285ab0bd604ccbce8c31019219445ca88e5129632e449b8cc494cb19649a594131862326464987011d01228653287cd07b20c443cf876f07ea2dfc6058c610c6216ac2f59751078a2d443b28c870cd2120445088e124e547ce1e28aa296ff1f343cf86592696504c5bf8c0b185a323c14091f2a8032474bf6879f0ede0b343bf94c118f22bcc27e86390b2a0c1463285ab0bd604cca00941ca98353045325797a6963092a60c7cd123a5fb43cf94c0af271dbc53d8a730b5617ac099865128a15d061d0930ba6161ea2b8dd71f18155a1632397d2ac630f9c31d95feabc31dfc182879f0ede0b3464c8aef18c20fac31d85ab0bd604cc3d694010dde1892a60c77f09fa18e42ca83050ede0b345778c610b5617ac09994010c4952debea931ea8030c440ba85fb1256331492b53f38bf650729dac285120d1ac6436832287b30b34a0086b107b24ed45c28a352ff22e1a9e0c63b28114ed6bcb83d98d6250041eb83d8a4b31bb4a87854b09b6169a928c06f025147ce3858e80a3c71044740c66b27e533ae0c2923e96ff52dc5794a6598f21f3463a495d84e24a621ecc6b128661ac4a00891d07b2505c4ae8a8f28021ac448e83d9076605d40c28a6518f52c0603e830292e72a8cbc98b3492bb1e6ca0086b1123a0f643b7895d12e616b43e394170ec24bac5a88c871602302c18597b292e71ac4a00891d07b21f1c928863b18e925763b1891c92b312ac23b491d923a4964650491d8f8225ca3c6c045007e152a3b5c41128611ac635882cd23c62574a608b87262e2dfc3b5878d16f216b43dd8aaf0c82102cb9087632f451e3635882cd2802478ca608b8707d65fd2358d1e30ec22574188876f29821dfc6758e81060a1ac46468c8718ba4c5c2f586cb190a5784b8d91f3123a25643c697408d633a0467585ad12ba0c443b794c10f3e478ca0086692d0a212c48e8959121e4ed498b86b107d618f4b0f46b18efe1b2c182876f2fe21ac4b968c01181217acba0878d23e54ed62d683110f3e1dbc334884b121e0fac9da4e8199d61dbca60895d1d0232343dd86412fa53a0667585ad12ba0c443cf876f0cd2212c48786072982478ca0083eb276a4c5cb35961f0f761ee4314863d0e3a1d8c74053b599365cb49da478d86721e32675d4c123c650041f597fb19d631ec63893172c3e31cc31e8c032e5a243c48d963115c533ae4ae8407298250048f183eb0c76587c646895d06221dbc3cf97fd19d64f046338c110b565b0cb9653c1a3c618ec9e09400affb478c31d940107d653044ae97c7191a1bf43d687630e2e2d5c94b8a8eaff70fac64d8c752feb18ecb0f54c1859a5fe43e3895d0ed25fd4a608c74afeb0b34bfa97f98f8e2e02bfad1e30ec21f1c643895d0812478ca00863b07d61eb438b87632f6e57f45a857f1990e302c9ec8c8eafdf08cc44697e990ee0d2ab54c5ad0b56316a675c77f060a19a467585eb18b925768f19401059a2d9c3b7955d0f5e4c5c5da8bb70d5a5aa45d285eb156a4e343b189212e1a25741b5878cad534c5c5da866b0f5e5e7c5d58ab5271a1d8c48e96a92e195c565b3841315695576b8a8bbca3c7478caae97eca8e325a44b1894d11f251c2aaec2cd2f8a10145798405296f1f3457748e9880a2bd234bc69711d12a9692087e3154a0e8299dc92b26764e328f1d7ed2fd252dc8f1955ca96f49648f1d7ef0f3e0b3498b979f2fe2478c5c28c9318ca52dc2d5894b2fe9478e3bf979f060a4c5cbf8879f28025e5c3b787cd191e31842d585eb1096243c8f18a8907ce46bc1e287a716a247bc31c8c0b0eca4f6464351e38f3e09fc1e391e2af2f0b34bcb57f782ea5072bf9c28110c14fce11993f2afdf0b341888b85059a0c44bcb57e9afda5fa4bf793a32fe631e4aae931719265c6cbfac91d19321ab49c68af2afe71f343e08c9b262e31d42d6862d191e0be444688fd02ee575abf8c77f060a19ac67585eb18bd5fbebf483112fdb2eec3e68bb6afd30b34be2cb852f2f1f345c055d7abae0ea235bc607073a1adaa00c1f110e25004be283e3286550060f8940110e321c45f5557d896255dca7bd61b0bcd530632697d2a80307c41668b6b17220c44a00864129ee2f8cabe8bd92f3e2afc5ed8be504665c6ca60557d83e2500432094f717c619ac1668b6b06221e7c3b785ab109a24845f28abf04665d02a00c1f1059a2dac3b784072fa62f6ca00966b2afa19645e78abf0de60324bcb93dd1cc150063cf81f10efe0c14a008bd8afa7101c188879f0b5a05dcbca861528c71ba4372925712a550060f882cd16d60c442f585ab0ede101ca318ceb2801) (q (ReplayFast.packedGroup 6 0x50869c2862d27a91b9e3738614a6c71decb424e818eea1eca497c5ad090218ac2e0452189da18ac2d6870709021e6c334956912524d8c47f88fd26ca230449788dd25be148428d87270b82096c26780e302ae5f4a588c83d11051a5e34b85d694631e6c18892572579049e093875f28c228c2093c75f024e30bc51897fb0ebe2c4462685ad0c5a3a045f3873725961ee45788641083610745dc943b17053a06518875f18731f4464b4c1584f60ba416e4b11aff61d7c1c0d79d18ed049e3af8c97024e1d7c5dc97fb07a628c43e8838090e31a9c4af43818ebe2f9a093cc150ebe31341408b1114621c143cc866907021d7cbfd8871024e31dcbfc8b831872332632c97da98730324bfb83110502102c91c85958266318a093c75f192e1d7c6268b111462305414087050f3219a40938381afd65d2a093ca3110e25fec3af8a15142231dcbff84fd0c721654a0e8381083a11f4a2b83e5024e332260ac75f15e12f463cf831102661deca284b9d826648e2519cc41262928c63b1875f193921c63b1875f10e23272462d7f12dad21c6438875f189921c65198a3116221c14bfd875f18ee3034bce8631090230bc93887230b1a13ac45f88bd1212231496f86a50d4e3244a0997750c8221c2519c75f192d28c658887052ff61d7c18985ad0c5a2e745188a33182a12045e888ff11fa1f949b288c111ba25b4a4f92df28422fd42e085bf0f52134412d80e302ae0a7caf64bd1ae9624a4bcc8c38973b2c443af8b9d11fe4d944608e8118192e76588875f2e961f4460698051252190496587bb17a2106c5ce580582ee5b1447f936511823a02c01c63125be4d7c3d45801992e5ffe3e88be6affb12b4acf57fb8ebe327a740c48125be1d0ca104b118ebe1d9464481f10eca311a197c8f924a62c42093c63907ca02eca11965109b63a040dd832f024e4dac1614e8187ca07dc0fc8e80addf5bbcba5547f91fe232ca3f57f98c825f6abfac4ab0bcd0f4e20d83d328655fc69e19444afdf1384ada57ed8d9a4c52569c7230e4a2b4abeac08501061b3c3cb57d3ab9e1af2ab4c9292ad2527abe5c63924955f16281865b0c3d5ede2c59422af6715ac37c57af883a5f92bd5c1112f47027c0c3569389c65a4abcbc30b12955e4e103835caefb05bc04484d709c21602bb8c2652edf081c12154cb91961582996c24f26591f16a658c9d0f8a327abaec42718815d5e07a8308a6ff4b7c240937eab0f0f24ac346b1a8ba0f3c10786b112d15cb60819528906f093c41b572389965d72a11c6392845304e37f8c12994f1c246535523809e548a9bcc709194e083c9bc55e98ea657a2b8fc3112fde4df295fc281257e4df2b8dc6312ea15c364668890a9c31c5ca705471850248deb888af88daf16b431694710f521b5c36c894d11fa48da532c5ad0c5a2992b81c74519a15b8e140971126f95ad61f585fe95330f0c54c5643840e092a46fc8df0a41578620383a8abaf0c4420381bd075152deb818639296d509e0409426aae70f9c10c9500aabf1f9c1704a65880e29929bec31126f9557614083a0a98311c42484b9ba4824b745cd8614a9231c2cbab548f8de6152aa25c79f0e5e0a0449754418d622232a00c79f04fe1c0c49753db8f8e0be462553d9a62225f444887e50b5e19143d986e10c294f062c68c20906f07fc41b8214a52f12c42f352738e5a19243d94343868647d2928c2a7056e1be2740c1892dc60222662d2a308cd32e608796aa98bb19aca7d938c972b24849c648e3884a1182438c4990ab51ade174948e8c6f02d427f85488bd70a1cab943d982be050a166c0c90caa39820f8c1f1059a0be45b583d907d617aa1ecc1f1059a0be45b583d907ea17ac31b8b790bfe2db44388b87146a2d9c55781770d6d18de16682f90bd607c45b58871170e1d845be863716da1c1c1ec8a3516ce0fd4b188a5b0ec64a5c5864871859a0be4bfc46b7ae322e022f5c2cd05f25f121f7c0c928fd0be617c81f107de21c4471876117c21adc5ed8b95179e4d2c2f54b9583e20be435b8bdb11c61d845f0864b172a2f349b196d70f0a50322f5cbd90bd6191c9b1944a972b0fbc97588e290e30be40f888708d6f0be40f888e30d6e0fba4b9c36b2921108eb21978c87df108c1dd88e305f207c45c8831107b20fd41f883ef14d22c9c1b5955b111a21b4191820f2ef9108e17c81f111c61d845f0866908462e44188879f0ede17fc5e6897317b616b44a6884b11fa243c49493d90c82504c5f1497385f207c4471876117c217fc5e6870717220f641fa863b0f5a1c5c3b18a69252e2c9a471c1f105f25eaa211c2f907b20b3421148a185025d02419d25312910be61ec82f908362284471883307b20be420d88e311424f0463d8c9b25d630442d6879d073a19a4b96890f2abe1d8cb8648e38ede238c4b98b950f8e4f5c6054b958f8e2bba4b9c8a125d60be2471c8a105f24f049ed48a185f20f6420d891c90c31f0c63a46fb8046494217cc76f07b20fd417c83eb0ec217fc45083110df65c6c430971f180d21862d6879f0cd2212c4a6890f111a5cb4a468ac48df72284188879f05f20fac2ff87610ede238c37d8c71180631d457186690e0e5cb4140890f10962184bcb96a88df70be4450831111c61e7c1f587610f4218ecb1887ad0ec61bb437786fb2f3a5e3431295e102ea) (ReplayFast.packedGroup 6 0x30e698b824485b71c949c682330e8a0b6a5a0caf12882224417f8bb92ff6557241ac2ff177220d413c86e904fe2a2c38b83f129c231342ff87610c5218ec6068c8918ee5b2447f9782906b30e464f944111220bfc5dc883517ce0fec1d083bd168120d664b8c39193e1c8448b82ff17721e7cb5a8761181a313464487010cd2527c41a84ed18ee18ecaff8cd3041e2a2a61ccc9705fe2ee43cf92d52d6a1d846068c890e0219a461c8af105021c9441a52d591222f9c17f8bb90ec64b5261cc4ed09d630e2a20c2ff17720c34c0652d596a64d3457852378c5e1ea28d6c6690e0e13ac41a4c39870230ba508c6a30d3e11d4b1546cb85fe0fe45dc4393880a4df4119936f05b50d865a982ff17720d841c98c9d2c3e1d8498b8c9719121b2c64886a72bfa46d488e8a8b254e1c5c87183210f723c7437a950487270d8417f8bb916a60f148838c97262e324438f8af105022be4447885f05b60b8c3a2874908be46d48d6826709c61b4a1b0c2ff17720e4c5458af105022d4c3dc8737185e28441718361246e32721b0d317192208a41c98a8b15e208cc5c187bb0c82325c5a9876119121b2c1b086a7255a46d478e83212c6255a463b4a118f721bd43768af105fe2ee422f846301960b241b1820b0d1632740d2961e8d170c3457c83c528810e4e5a982ff1772556c447885f192e1ee4578871d0e6e0ba461780c926b90bfe17f839318721a2c64f841b07651a2e17f839318722f045c18af10d163244119872f2d822a2c96a9731142225e442f8939192d41ce13a83968d171a2cc06422184de0882345caf10e5e5cc4508897910be4d94b608a8b2cca322465386a50d162bc496a96c115161a7c64b87350d6e30ba345d66519125b04545870905fe0e4c61c8af10e5e5cc4508897926ca083c33d8ca709962f045c1830b12ee21dc42f868b0eea54e496a8a13141e08a4121907312720d3c1a5824d01821af40a795ceae630bfc61c83b2accb0bfc61c83b3300e6022839c2ff072630e45e08af10e5e5b04545827b2a724b54114824305c2099c132885f12f2284422f4c3987ae0e4a50ac28b077128461c982ff08322e0ca339261185e194c3268c63248e31da3e2c1bf1c75148664f8be70f96325a1c9cbe7187214845c18be705fe5b0454583e30ec61d84a9c8b530726322411283c906ca083c865452197ce5b0454582ff15e209ec5098a0f053a327c3e287cb07c61ad42ff876118ee3034626852119110bfe17f818518ed0e6674a81c51b510bfe5088be705fe0f8c61c42ff85fe28441cc43cd9c9241cc0e28f9e87332f9c96a96c11516325c179839916a60f24180914087335b045458be7192e0bcc96a830122820f343b18c9c85ff05f45088be72cca327cb608a8b075a107c57882e506020e6450a82fe87332f9c5458189073228561e4980c87332e0c5f3973100fa0e6409f8a14ae632f9ca5781fb226605841b293ad2e622d4a50ad3ad22665cc41b28b5285ff2a2c5f38af105ca285417f93ed0c660e649d542ff85fe03ac09f86cd27550bfe221972707320bfcc08cf83038a38a2b93ce3b038a3e4250aca8b17ce2bc41728b8320a21b34319813f1bea5bb47ac80c9026630bc32e8c629423604460696c11516599464f8a35193a1c3420d8a15142205f40c083d72b4200d496d94512e4e02ac626812716a6604c1e78711091a5a142a38c2f08ee15943df572787ae5b045458a35193a1c3420d812707622d4c64b8af104f20f3ca2e82e92e4d6046b328c9f083628d464e862f07ae4b54b608a8b302a60448d85815acca327c3038a350a1a18fac08c3cf301b049c5a956658c9a60324b2d66512c96036c069810b0273224ad092d52d822a2c5a98225079e083c86a580dad822a2c1f1876119126034ab4c5ff189a55a4606580d8ec232241078cd2a5ab2bc496a840117cd5ee632087baa5ab4b5464f841715e14b561fa92d507ae0ec296ac6f515e2104496a8b82ad835b0464497b930131d8464e42cf859e0e52bdcd80f301a60029c1c41127055b061ef97b930262f9c3e287173012303438387ad2a6218a40ba9265189a082cb609816b027605464e9813302f1ad463b5815af72603ec078c9eb027234c5c197b9193e1dd4c048c0d15e24f5c6265811993a603e3e18c96af735ee4c06c41b0e9d602e3df8c2eaf73602460687073002327435a87170f5a54c463b8c4d0c5249940ba97b8987330e464e58098ce202ecc058287298656842ff9808b0170f6c3b19809993a601e64b94610fa2327c20d8be6b00b18a4a418c4cabff0fa4aff4655881e19543d957ff8ec23222bfdc40b15e15fde20e87ba88fb107423e57499e1216f48dc4b8b971610745f8528fa51e0922996c04b2659515e3cf9456824f049c0f88c4b2e925fdabbcc7192ef15fe62d781770c295fc6bf88614a8af192c0bb84f128ae223c47f97f3afe65232bfbc763189d5fce3ab8614903f05dc2789267103e4b7492086150eae4b4abf8c903104e07b2ba4c7cd024d51fe06497490c9651fabf5c4d909695e663cf97f28edb217c96745d38eda174aba5c1f118a14f6e9ed8b72a7830a9407082a097fb4f045fe457f895615fab6bd1f503963a0ab42c64b284152868a58e5105a6443a290c64d0a41505694b84b1282a528409e92e8a8af0a04ba954518c5a3132a1dc64718c5))) (q (ReplayFast.packedGroup 6 0xb1aaf7c5a72a753bee0ac8efa93df2f9c4f74a998e1a2a62369c043008a1c443695375994e0f0c9ba46d38d121d74369530b861a18c4385930aabd3120491e55cf870a1192ab8c7c314114c2e1e2930b0745538e34285532e891276235806b1172538c24e53518cea4d44b91556981de5eeaab3c26909b21a6c36754c189a65302aaac0f109aa15a4b0c84b484230844a67d4cf2b8d47f606e824698bb1de462e51f98e0e559a2abc557240a154c8fe45578ab2155c8fc553791ee4e7aa82c453262952ee0ff806300c2211c41f892d047258341b586baa8fb11ac24e547789824bea17ac27525fd009e0fa802705e9518621f9574a8a3312c3e68c4ea53309d494c54418f862e12432c25105360b4c432543b89b603ec2d3541b82965cb29ecc161292d4ebea5d8c92a74f1384af7539f8bda07c42f953298f1604ba991c78706fd0b1607282c4a61b14540594bc782064eba525c29f14951aa6354812e96cb0c4454cc27f2e81296652c8bc715322d9296ac7790e561014b3e52bd97d652546504b1d994e506caad4a5994b20f3c1e38b1ca4cf1c14c01525d84d209128a9c2e9160d327e18f9536993b00ec12c95748a9b09bc5a984e50a9930de38f8723186d325e0408c9696230dec5888a4a992f01fc3674c91863a0c7c86d4c89a84e595a63bd74b025d318e13d9570923b247464f4c4d923a04ba617c1f117a93036270932897cf07c40974bb997ca1f0c5f44ba78066090425a4b9d8862454a5cdc2e505e6265a1c0c50307012e0e399974e96a7010cb384af184ce090a545cc610c8a31d24f5c05100aa179a4f4c9eb13d200d2507c7cf025d230e207923b24864b4a41ac33f04711fa60868ba680130154004478d8dee1bc43c646e387ae5652365d3052cde0b822ffc311173916560b194968a3b46ec78585bb239d0fee4ba924112ee21b44bc885526ca1c2413f830d0786556c1078ca7257a0a8419193c1064e0fec33d84cb04be222216fd34d0fd258fa16cc2df0dc60b62279c3f90c96207c278828102ee4a1430a84392e8e23fa1c9c72b072513be47c8753274d11f60df8e608753529423243818e6e162217fc6450b5e4f645cd83a912ea1b8c3d94231861a5d020f3c7730ca61eca097c1e718ee0bfc5dc86cb025e327431d94e10ec22a2c644870904623034c06955b041e223c9b2947d189908c60978c9d03ce31dc31d94e115161d8464487090d960bfc5dc87150bfe1d8c27e8b532ab6083c927888f032e4d94aaa412f83ce31dc0978639181a313431486cb05fe2ee41188c2f08fa0f141c08b5288fb1c2c17f8bb90f52148c28e896287031c2c41a88c3288249c464b42318462603a16dc30d24b908c60f38380825f603c57882db02ea1b2c0f38c77106a2094be28c2f01925e44631865103da079c63b97c5185e0bfc5dc8af1106a209416d81752f22318c32892670e6203242ca8b8305021b2c0958231111e217c490812f05c108c617f8bb905022be41d28b53078211f45f3412f84521cc406482ff17720a043658835119a283ca2a825101ca4b54648849b12b608c42b0855f09e613bc267812ea5ab1cc406482ff17720a0436581e718ee20d44668733262e1a8c20e849917ce15842af930d09d6162c54594231819165617f8bb905021b2c0f38c77106a2094495888f2622217c4be92d5193e5f1461780c90e620b841198c912826190432c859503d94b560f38c770e5e519c96a9260a5eb1dc43d942dbb01a079c63b92f50a0630bc36582ff17720b6c545955b111e217c57886b7192d0b6e3659801301e0b6c57852f583ce189463b46cb85fe5fec5dc45218ef25c7a0f3cc4d0a42079c64e88350fca0bfc5dc97830d95175e2d6894c8a43175c2904a1386225cd2475c28128aa4dbc91945d783ce32742eb8a8b05fe2ee441a87e511d613c461792cb0c8205dcc0294e091d720d43f282ff177223ac97a8c2e91d74d2c63185af106a1f9417f8bb902ee50ec30a45d783ce327417f8bb904fe175c5f3876316a60c341e18a13264630bc475888d28ed4c8e17f8bb9106a1f9497ad737189923ae17f8bb90f3e1cdc9a58c630b5e25343bd87b9083a2e0a365d6b51819175e17f8bb904fe079c64e83bf0bae1b643658af124660b9444781270ec221545a9939f1911175e2eb88ea9427079c64e86692ffd23ae17f8bb9077e09fc0bb83f92466223c4759401192d23ae17f8bb90cd61d4c648979b2499175e64b872515e1079ec0082ff1772079c0938b5315e2102ca3082db193d079e17f8bb902ee0bfc5dc945117060c445458c97301e1c341e3827f084e079c9659413185e3244b228af083cf0bfc5dc8311074e223443b883511d620943f28a13141e1904a828c2f0cba318c20385af0ef64bd40999305069a175c0f381ed04a64c8c26180d92ae9541627887232bd21852a28ca8b28a2603c20e82ff17720f1c13f8177106a1f9417f8bb92a0a0e9c3ab86130c1e13c4320980aaa0b5ee493445238ea61d343aa89bc8a3b5e6457843618a461b6428e42db85fe2ee457c888f12420d845c1885f05020c3464b82db19221ccca098641280a30bc9a5838118c61dec2d7972086c30f9c189980f083a0d82a20c4810eca322297bd2f703e94b563298c2f2496318a669c96b26ca329a5a0c3c729f120d617f8bb9106a32745a083c53019) (q (ReplayFast.packedGroup 6 0x12ea5cac7072df127460a589d097130414b01499b82da266a569c4bf28f928f607780cc946f19642f143818cb60e02515c72115a51d9e093876693d719644f54a29824e53aa512c16902d61e5a50fc651295128663cf9442941f102cb904a098e2252da4f7c6f324b127b637893f693d31c7c9c549e38ef24c3a4eec79929210b3620b82cc93b71bbcafa49d78f3a5d4a006c03d00192756380927093a70064272827326692746081811a939f049cb1749cd86aa4fa24e4c0e728ed1f263e48c2e938b1f0c50e49c3837e373a4dfc7c7025d26e60e581dd1ebd26ce69185151f7124a60e581c71ba10846a06892883ff07fc10845758afa15d437c49ad88864c8a4d2c5db287d2686af381fa9337116c98a4997824e4ab24c9c9931b22130c6c54993898213346c6498fa57615f4978456181921c942b0855f0dd21d24a2a498b80325a4a1c8c4c50721262637e86ff17111b560aa831f06ed1a0613686810da9261601b80e30fd9260613683292b125492450c16b024e04a23fcc16b09ba1e4c302478d870e0d62387c6650bc11b4e26384cf23fd18de01c80371a090b5616a82d32231168e71a8e2505a2397a150c70304f60ba415043d582c649d21c8c03b29350b1e95081f4848b1fe4af9407b8b1a2e6203cc2c3059208141114075a0d637cc2a99068808b12cc1cd84b70d321612021d5bd06b9010600c8051267900fe31693d52d1d007ea2293c32db1007601684ff0c6e572c2a54019824e006200dc6ed0dea0b2a00cc9ef00ea00640218079134a2724067804107220c1c02286a50036266c51b89ed13ba2754b98803f05de28a403d898a80370e44020801b138a1f444ed401b872200fc00d89890fa2260200dc39107aa26941e7803f008a1a94b98807500f20e441838e6d13de0074021801b05d2007c4e686a7041e273c85f87332e2e1ee41f9841f0485007e3e8801b808a1a94b98807500f20e4418380191392033c4d2801b003a007c02189e913a228945cd807b841e03247034045872201044d289ef0b46011451b89db13a200fc4c493772cde283a022c5a3048a0e4402089a513de01e403d804513aa271401f8981079e268436986c10f9a274a022c5a3048a01e402089a513de01ec3e889dd007e262c9bb8a290da61b0451e403f80ea01e41c88307139200fc021804500f61c6416386f70b4e151a2d1c39113de168a122c24507ea01d403c8391060e01044d289ef007e010c3c688a113aa271437f9731139a5ce44c0972d0e320b1c38789b291431e3403a807907220c1c00c89c9019e27bc1778e390fa203244f6478d848a0fd403a807907220c1c02089a513de00fc0218a3713b62744b988a250e0a4ddc4c4972d0e320b1c4df870f8f1a0c343148076848b0e444f782450b47266c1eac98f132d091600e80791cda4c5c12283d500ea0e44183804100322724067803f00861c3c45082ef05d227142d18980914338e48ac82d721f11c3e03a807907220c1c0208e6d134a00fc02189db13a228949bb89890b471ee438c936687ab010c02296170d110e461c8804113ad0e461ea8e6d13920e421eac9930082275c03a807b1392169c4d283d5061639b420d83f5141227bc01f80450a8218a450c89a50dfe01dc4dc4519878a2be41c9888f0e8a2e521eace6d083a26b21c8c075007e011403d95ef0f7101de1e288a0808301044e489e28083264c03b8985008201d403c8077060601ec4e4850d0b4639b400c80cf003e011413d9413096a155c1c880c9007e010c67e8e11053238c21c8c70f09d626944f7858d0a1e28dc5158799079e48c43d44041a8a61904064807500f201dc181873109d601ec4e4850d0b46006406789a513de010401f8043008a399c67e8e111b5e287c718855d0a320a6419088c7290a262a03bc73109d601d403d89c90a1a168c00c80cf134a27bc020803f0086011403c9453019232dc7338cfd1c2236bc65a8a1f0a320c8418f8e4d1c8201dc320855d118e1f8c1ca87a90502270c1ea830713aa38c41778a3680ef39b403b87bb0f6e1074ab840779cda01dc03c839108921eeaab8c6ed2e69514e2c68a08943f00fc0228e670a2e33f24fdc6f70a8d27de174963c939355c44e48a1e931f1f444c749c9a8a60fd44d2974b0e6e264c9a587b72f3a27dc4e4864113f616bc20e841b135a26e4185877b2e415e6e3e6812eaed7072c0ee8f54ae975dacba54a3d8fa628f2bb5c7d114115d2e4f78a18ae8f10743dc573580ea00fc02180790dea5cd24f7c75b13dd0e4e1408392ae8b1f4c09749a1931e27344d0898118c62742b9cc075008601e414882e9041e0c0c8644e6daae2287a2abc5571cce39b42a88e64ae6f1d0cbb55735860e0b1aab8ca092ae21f1c3ad812eae6714548ae4d6586420c7c6b2573180860114b9c572d80ea00fc02180790e320a1c163959d07aa0c1a963c3d7258d5c7e3249420ad93103457c56c186165912b3ec62d0e164f544945671890218c49af566f8eba28925b2c409078e2d929afd45d26be48f2ab8d5711431118e1eb8462a8370124a0d4a318eea28c2b32c5bb24194f4602493d0ab7f56fc91e56458cd22532b0cc29b218d49ae385926aac1b07640e88f64ab73380c0ea8db8a06b40d4190906292cf3f644b38f5aa12f066c923460f82ee56e43074ec5a12e5ccc76255fd8e32) (ReplayFast.packedGroup 6 0xba455f57ff8996506abfdc111028536ae0e38daa858f03dc2d44121858e0482be2c5df028d365e3a48d96937f04bc3e68b84923b26fc48e4f2f8e923cbaaccd59916ad5eee28696a0af731a1c24b5105856a5bd287cc04b008e37ba876d0f921da097c1289104a1db43e48768255227d43e6129826104ba43e2bdac25504c2410abcbd04d04a641c2bbed06f04a6412a69acd3104a634d2ba9c31d06424332ba7c435063a0f42ba5c529017932760ac8c9cae770594004535384b24d4ab9cc537285d226644c83d0a8db2f9c6254d23861a0f0c691946d26f1468627691a0ae6b1d147a757338e8a37aab98cdf51fae07447ac560d9e863f640e28ddcab7356e40eb81c103a636e2adcc967037e06f46e24dd19a5e58340de81c31ba134be697960d2b7134be6ea8f3903be3f8a588cd311a0a346469a8d2f02960cfc129831f16215cb66158b99159a14845b7572184a209747ba552982aa54a2a65cfb91cce077c90253d3898e120492d457f8e6e19742bf52d9887210fc8bf46cb8466194424d86caa4ff0364726498ba4fe4b620b6c16d01f6262a982c7130df14ad6316975b256a4f4a43cc3e714d91b2e0648731260a1b2c43c86e9299500660278018ae2b11ac44f88a72a12127ab87c4db2a3d0abe1578205043d540e130803902aa540ab7cc15702b6057475c503b9a720a6481d55ed807257b2b61c5cf020657aab52c16f0bf958360df960c9603020c5804bd18cd216ac5e8569d9bae3f4c0e28f3cad2700bc014828eacdf19a43ae8a84acb309a4104563da1be462418f8f18a573126c4a588e5257158be52d813314f55866095938f037a07146f346458c8a29fab0bc29903fd572e18695caabeb0ba41c945f5899a17d2af9c0ef011135866b08c670c8e31eaab1c6832ac557be07680ef08c9579e27c87350b05572e1858b66ab7f014c134808898bb0c2c62e55b3844e558c1c68796aadf0e142334d4d9a9a55ba322c64514f556665a38645167d358632697b49a9f56646a78297053e35826a7d6191a9d537e1e194deab5b2bbc2c68acc94e716345395589a37a3c342dd91d0aafb02040438302aae32edc03dc07b1725409eab887490e8a409aab8cff70e863ffaab7d0d7053235e2a9ac74522dd53bea7788e9977a23a45c354efae2a10342048aae95532aec20a8aa8a9d71a9c58e53758d4a4dd2a6fc30d163a556c352888f111a1e5c9b2886d06c656fa9a4c2591111193e9a4864ea107423c33a9082a9b33c7433a8f10a97b419481c831f1d7952de7a681c51bd152a678e831f2319529e33a84cb294d290e20b8a42953b105c54e549ba1aa45ec18f8f02a76708cc395841105020c449d98952a92716344625491883e1eeaa30c25d28c10ffe1ff830b0f3a16bc099894b10ea524a653c6a7194d4376786831f21b952167818ef306723b72a3bc75b28ed4f1e24093c7293d51f63ce96a4a8ef28d463b5453867e3d52a28c3e70361005600a8238a887097c0a7878708824aaaa17c085285d2f4e202807697970c34b224bc997962f4c3178bc8979718b43188bcaa86b09c413682c2993f041464f54158206580aa06c03701c24beaa03d7652b794f3e02494bd09864f3aa00c1510986173c9cf53f78e9203a42cc49338cd6126c4994c2fa48e195c9578c2e8dc31b8436e9534a7df59ac0a053db84fe500444783a4a7ab0614ac853c38072054c07287dea75305acb4e53938332492a560c40d15814e2e3ab83a2a5eb1c9c97a53858cd20c8418c96c30cf54daea6097730bc14d9e31684f1007e5c3c36d94dea6a3098ca6c409b813602f2957d48725ca09a412084b10e6a5d3c9a885e1252e04f40b292a100321622606c4f92b2e03bc4e3d2af0b0526de05d9709282126d63478f249347268c1e289b69307271c1dd83d707ca0f9c9b38983134651744b4886d181a4dac4da536787d6285a606c03b007230324a2c62d26ce501c9e948df806e00f431584ed0e02237c9b349119222251228fc4eb0e02163428f537f81ea0c0a9bbc7990b5a4fbc9c2537586c61e5a9b5c03b00720f14ab753678b5a5cea961c327270e0a92606c8dd10da5cec3ab8326971f4f740db4b13971e0f2c1e08b12971f2e3c1e28b1e8b6b04242da811c8e5356b4190883d101a27422adc77709361ca432184f10b5e4b0c2ad401980323032004c01900114d4600c9414a67b0064bbe42178032085a99ac0192cb14cc600c9330a65b0064a77532780324c9a98fc019263d4c8e00c95b2a4bf006492f531380324ea2987c01926d54ba600c9392a5b7006499a52a180324ba293fc01925b549e600c927ea4c7006493c4035803200d2044c0190111458600c92629ab7356c950916d0a264582950c5172e65356e6af8d5d0a1e356a93ac5131a4d49c606497f09a9b0a6c14b8d4ca4b312fc24e450b814e142a918c249286a09a43cb51ff8cd25e5a8fec01909c24c4a2ffc4070bfd1b5e3cc86d6939301344e445d78f3a175a4d6c261135926860b689a0848b037c1224e6d84b64d425b2c70d16c901de18680769c4b07c4a284231878a08c217fc77305fd23ae20588ea903f102c40f4d9180764cb2092c159024936360f893da872301341c84d8b808e47f2691c27f26e932de07694ae94231bcc5084c2f8cae55f232ac72d0ca92e6e383937e8a43101429044bb8786)))) (q (q (ReplayFast.packedGroup 6 0x345a7a7c1c1038e3d3a16ac2d50b4510e627c964a886710e4219516fa2de38c40ef8f88a3db1d7c953835ca3d74a9c1ac519f85560af437c4c29985216346035187a5b210ca377c6ef288d44de37697dc897360c4bda42bf89ae12e2156c2ad057d180e62093fd0c0510fec3e9834885f10fc2179186a1c71c642a440a38146034a652c6690cd6329286bc205044930de3908c36a19f59a4b3381869fef3fdc8f650bf91165e945f4509da542160a82cd0bf22660c7c7724ff7a33e0cec7e44d0b9fee342c718502582ee4f6a7ffd4a921c53dcec1f8f889df33e448bd834521f50b0616093e69dd31bbcba64cf799ee3ba2778c6ff0dfa2fb2419c6771066243a76ad0c91de23ffc64f913e9d8340648f581d91cb538460a98e109d6744dc82c4e1182b261826dbc15302b23be25d8cbb11c46384472081ff1bc52ec60e681bf20492d7e7b98eb31d720c6c75d4b15962a433c783831f21ad2d2e0d982b903692d168538dfd0ab2427258ad0cf063a0c6c76a4b1396260f0458a4afda97a4e440f1936d1bd92ba66db8ec08ab72ce45af8b4b0ab62d1256fcad115be2bf42ad8ae897532ed45d48b9f0ab62ec2867d0cf1df20c848bf4e21809a012c0238e20b06700acc194d0f807200f401b8d0e9a7b611469e5883838e071472d5881829a05647ce4dc9809a3722b3bc0d52cee60a2bdad7b51d16053c75c587fb0063a12c3ec42f087e4632c3dd80b1d0e073c0e48fb6b0bf093412490eca26f451c861985f226d391672281f4b08b0394c224d3db08a03a40708d3c9a0f00e401d80371a0d5bf601696fc9fa361ec0de81c31fa161ee7a781c9205d555eaab93e0b0a361448275879a2de07247c458779c0a3d9c0ee908eb0eb176435146d389821b4ac39ce8b1d7a07746d05859b0b2096413090eaa1ff039406c8e071c7219d47164f7d9efa461c7d7833f22293df687f8f9506723df287fc33b068a43fac38c33b068a440ab06c33b068a410a4b3d60d12cd60de1479833805e061aaf2d06b306656e60e281cd1f8d41aec1b8dfca093602c6f54027887e009a81ed5b9037a070c7e34f45867e5792123c253048d36f60248dbc9bbf377c0e28f449b6f41248358fdd03fe40f2595c1cd1b6d10e6595917f087244da219d05920d610cc83c586f9b9626e47d7586d81ce133caba55b9a04a07247a34f7b80923deaa59c0e5296549fe073927e92cf259cadc8dd503ba3ce2c35c3391ea5606ec0d94b2b0d33cf40e18f8cb0cf06f40e381c92039009e0728026b063054cc18581b81d2606ac2dcf5f1d8241e481e872920912f265e48be8b0a334cc82a8f5520c24174c288df1006e053c265985ab0cb456c8b284bf22d5456e26584c522b5618e12c82612191618677187471e013a2612c831f1d112cae21a843f228d2ca659486a71655617e21a831b11162cb2c2ec1810069616e3f7808d0ff659825acc68f16b13dee026804b1ef536f602580471b796166868825b234d61460249850adcb420c81c503580a609940444f69adca3da41908f909ee740d418e831f206d3b367b98f0104b63b327b9c25904c23b6270bce17038a3dcac2bc2b306015b9618e831f1ed53916b728e449c7b38f40e38dc0b0ab41647fb81bd1f113e160eb81d11f0933de030984719ed614e75b8ea9037e3692c25d79b15e5367ec258d9eb0a3011c6dc4efbadf23bea7a4cf49038e406ac27c1c51f115ffe0e88f8e931f1eec3dc86ed131d4dfe15a937eaf6b05540a9814b1ead5e5ebda9796a2e3131c2434ee99dd245c48ae91372ffe3e22af9ce99038a36b268bc04f2be5344668887431a2d613668181c519d95ffe13097feb097612c0df81bd1b39612e745984983a23682b06d5b92c1a072c0e38db6b08f035c0718e309ac71d0c7c74d0b83a23e2267bccf71a15357671887431c71346e6b187431ab933de67b8d631aba346c06e98388b1f16442c78bf2b08b611406f80e71ab9611669980e320b160a6c148df101ae34cac21d841308a610a843d0871bf9611607180dd19e1610e69e80d71bf9610606f80e701b233f28a8d13708564542c1fd13706764542c1ecfe50e863f72c1dcdfd0e863812c1cc4cf283560de7af81df214d342619f8d08a10f26e48434e37838a072471b5835a27e10ac8ac58339b96072473d583182b2053474954b59ba25a72a59d4b5296638c2be7c6ad2f9d60be82c874320c104860a98120b00b3bc43a18ee89b5760146d58d9c865b136c196582d9be23d540ef905eb0573adcc028da4b053037c06c8cf6b04f03e4a8a58258fa22f845c88bdb17b22dac3348a198ef628624e5c9cb0fa22872ba2d79b2e8a2fa2196c0f70659608e04f81b09b5f3b0474d81c51b5d3abe7608eaf037e36bac10ce931d7207146d352bda57a1f2c5dc580797d20f1c534566388ce05bc0fc80889d4b054cc034e8982aa598c1bf4d9f9b3e3a940e28e88b03f16345e7581d8982470aad6d5ad1589606e06d8dfcaa9b14d4aa658198e36026ac0bc05509a60222c0acde3302707147a3580f83923f22c00c299016537260238dc89d47036c0708cf09b6b3a8c0e28db4826b040c09a5781af026002c06c1c519e5602e0e681c51fa13a860e681c51d4160260e28d28b00f055c0a58f609d3b05340ad8e9cb00b07140e58e96b00707140e58fb6865b599c196580194d2) (q (ReplayFast.packedGroup 6 0x29044388b0b02ee2c22438d3ad053e21c2520d0c90e86430a438ca41150a21c45294ecba4aa49b404d8ecb2bf2523ca0e8660a91f5ddc183873709f2523a765d2552eee026c765863901360c149369255060e5ddc33087372966033401496a30f1e4e3aa59c4f924aa49b41839777291f160cb9d90a4a843049c1f950f397d22f3c5ed942117a93b2e2a093a903652fbe3a28a8697db5ed4771831b1d952a1e54395cb14a20ba45514b2d97de2fb4a758b2c9117222cc124a87950e0ba45768ab5154653ac5754a87ac5e296c523887b150d407eb3b8ea381ca3a8a80cc73725c60c027afcdeb1ebe407a7f6c71905913d7e16b8fec9e9f5e949d54e198dda523a609d4b33035163e70c855321e5026e182809b18261d6c9369255203260bc181858f09ca1e542fe846102d61ed4c4d458fa4aa026c6099019305e49b4b16988f0cb60344b41923f31321d742c78e6d9ebe39b40df98129cdb378c0de8dca9c8360fc98b468b9b96390419f8e228b1f109c3bf87af0b1e1d0cad6807b1852259c6e38fe51e9e1074227803d098e39b4c4081f5057e0924093882d106237241b887ef120a08343ea83c50d16444e1299112b13706c4155989ab11f1d6c31f9345036e57e44e1582fa032026c609968b8f26119a80cd2552d0649b404d8c13247e5a94272962d311e114c22d968b0f72263c32d86f3024e18940d0918d1f5e3d1c6f181dd20313ebe7d7982f1b953ebe0eb81d11f5d46363a195ad00f60dc4205918cb11f304cb52926d2c5a139492a96832c32409c32d80d1311d62761c29831883a0d6a894c745225221948e657ff8e861d24bff8e38ac5b58b4a1f802f070a1074c184c13a4da49541838c12b03f607c5e64fe59c0a3f940e88f66b13706d40d8863f057a185c37c4c138eb64954b419777182605acc0ccb4d0bfa13949c74c138f1e026c609865b24aa599ca6296832eee606493b589989ba624e3ae849698274954b4197770c7e4d140da8b4d18255866b52875b09ca46d631f9618a31b46348da831d1e393fc67148ff103a23e0ac47d88f0e921d0cbff8d5cb11f409cc46cd0b1cfa1d140e88fc8b1133e9472681d12015615671a8f8b03a23fea9c7d277204e06f49c78d638e92358a9c7d27730aa1d149c7587ba98a42926cbd87b211e3d9c0e9983c9a37346c3a28d96b0fb1d147e4583198720d6204dc09b06096066ae787491fb95a2622697769e5f60143a28f2e9eab1f44b44409b813606b47aa816b24da4954c0a85fc97a32db45e88bf8b02b4dc49fe4f55813605ac7aa8fc189c217f27aac09b169a05ac9d4926d24aa17f400493ff09ca1d6c8138df9033e06a49a292770cb63f0431293a51ea93f066ad8bf3180230240de849b1f0e1d1c7e04d5b8e92356ab0cd3451bf36064c464ddf8b3e0bbcb0c4dc79bf2377c0df81bd1b8d4296b4e9899214944d63a18443226a16f4c0287951dc544d68b2879522694296c18988930293f7681381bf1ab9304e7ee874930fa429204dd26d24aa304cbce97e50136112c183409b98265e74c48875b24aa304cbce97e50e6e623c22683e70366026c3ae871ab11f304cbce934524aa5a0cbbb81b32bf2623c73c90a5037e408ac47c78f30331d24c474c13a4aa49b4c498c12a6e30f9c1814c13a6e2069c2cf925518260344c0c538fa71e409ac0cc78f2b9f49dcc0c902698274dc40d3925518260344c4c943f083a573a609d371034e198431d862924aa0eec60980d13131304e2cf943f0f1e0a74093875d24ee409cad6807b06e2304c0e081bf0502252403b888f17d2217cc4ac2ef05b93d567af8f5530294dc6330925524da62549b88b4b06054dc63ad878f26e162663a4969ca6e31984c4a859f24aa49dc81381b3298a4dc4c0cc1bf1cfb38c43a28e7ca6e3531433081c1037e625c3da93712b593d56c448f54a6e31c941dd81270eba18941b88c13303230a427483df0cd201ec3cf9370b12f1d247155895a4aa5ddc22687b90de61892c49c30307ce0c1ac48c75b0c7d623e3a19176b11b45b43a29224b117112c1805889837e06f43a48dcab0631d247af569dad3a3d567aa81bf037a36fa7aacdf103a23d52b56c0ed2eed58666ad94478fa2303a7eecf8b2d5a3fea7afcf5f1bfa07447ee538f837a3f22307c5af0c1d270ea23961913864e3ac17c1d31cb5168e362808885ab0b542d1983122a949de93b982eb10f40ac0de8fccb10b071c0e58dc2a0d3424403587ed117222141bf904320e241a4ae290669c033d8c0ee8e00b0fb408c0de8fc4b0f73d3c80f81bd1f6d61a628184f90c7d611628a8d1ea953602ca548dd2a30f61148c38eb2af27026405e49fb88425e4c147481d8de227ea27fc541005a13fc40e5861834a54eac22c3f3162a2c9aabdc6190c7d45460c28660885f55ec2179150a3b3476480981d91ca960fe20e8e6cb06b61ecc3b583185ae43d2beecf67216a07547f243d9821a0f62bdad05906420c7485e574da44607247e256b1979a2fa43188bd4acd301cc03785fcaccf592c30c97770361592ebbb81ba9b9301246e454cb89ba5ac2a54c1c91d0d511eb0c8f4aa7cf5954b7e539182ca5fea736d3ff2eea5c5c259803304852bde35986af15ed35c6c3481c9037a3ff26b4c5bd2995351e6b48d471cda35c215dd6570a8d0aa615d82a8a6db05c41cb52d984e6) (ReplayFast.packedGroup 6 0x14c429286f908ce1e3c0c3977106064944080829111522c4406c80df19de33b46798cf50e5233e2588cb1101ae37d46f78da11b721ca46f648a99a1e37246a68d651d9a382408d880d0ffa20f445480b31a8e098412c8d509c133da40e28e09063a3902704ce3b06423822759d6031c83096412990b69acb35949a7888110160dfc08d98209acb3904c268d65301a3da2720c0b324b61fec440880b1c823accc108f69064207147044eb38636580c76c84cb1da53906b938d9180160df40e2833f1c3935368188b5f20d12fbe04d839b24aa595c32d873713f65604b7e97af084e13842fe81710f720fd4b27894324f637240a496a524da06ec1f3844b07ca407c3ae878f044e5ae4bba8d07049243b45f78c07b0ca55d4c2849fb87364954b2b87370f72196cb4184f909c217f40b8926d0136593c1838d4d0842301cb9c819b0a4a1be43ae89fb23da0b0a603c75b2dfa301c093875d07e65ae421c4d4d8f720eb41d78c072e721be2662cac517263024afa8b6c980f5394b254bdf88ca063422f439b8f1e0e6a5bec3e716012c268cd8e8921c929066038b1d172510ce3d38be88737026c219819916120e6c5be925524da59a42198a4101362f7c0cb942306065a2a5efc8710f6a57e404d86610b06065ca08879309ae0c0cb314b0987362df420e87b524aa49b4b34843301360264c4c97931612196c30e817f1c820afc160824908ee00d4142820897a3097caba4b098866495404d97930522065cc4c839b0eb655ec5be841d08361ed4afc8099084e2904b278187236a4d14017844f220a0af41558cc509721be4b8b8dbd245e2a1c58a985b240639e490990e5224a12fc06c8d90950f1b4c3a190b3234e43ac0738c9c90cf01ec61495ad08161d0cb7298031cc510ce1cd84271482026cb27926d24aa4fb4c2184330cb6186430e8e41057e62746e4824917a21434584976d21c60fd420d87110606049c3c992771a3643b425c8037150e219c73e4a87aaea61b42608a8722d52f461cd926d0866196c720809b2c9e6274124925527da0afc6e486191482610c21386410bd262646878b7d08361d743c984b90376112c93b8bd121da39f40e295751f7e12fc7dc4b7d873649b492a8a410f2611849b8846488670e6c04d925527da49b43ad8a410cc25f9439b841b0eba1e4cb7e96b9086621c42a085830a8e066c00487190d972c042334433aaf646d422581ba885f1044365439ba4da10bc1cd8a410136049c3ad875d0f2602ec1139757032e5e04c0297b51e9e2c9a217c09b073629040cb926d24aa06643ad8793060e49dc6fc8b7d2d610e6e520809b2c9e10bc4388b090f6a49545ef875b037618643308ecb2dfa4fb43c9875d024e4954936858309ae48d41cd8547060e4a9c38c8cf71d662c542198d4d14993b2e971901927da49dc67b8e7d2f02613a67bd2770e9235743a181c51f1d2f7e0cd83ad0a92438c38a9420885f49542179667085e2904c4881ba887f4fb42c1442f885e1ed404d83ad087e1874093875b07e60aa404d8a41087e196c30c9255279a1d6cc4c964f17bd2f4603d8d5b18522f446004bdf9bf25ac493b8bdf2b5a356c177913517f12f7e93b8e7d088a613a5ebcddf2b5910fe92a926d0eb60c1c8da442f9482026cbf286190eb649b492a830724ee37e4b588793085e1d0c21f4b7d887a4eaa592c3e703752c2e1e18ba89483026c0c58a41031e5a7c2a04b09afca1ee430c950e9483026c0b7818b2c9e29041fa818f2a0a37e468d818d24da49542fe969f2c325ddc9ff865b030a109c20e8451294609243ae8b091cfa0234894980519ee16f48ae4b09ab5a01ec6ad8c290e920a045b689e91811290604d97e50cb61ee437a86ed0c3a4c5c3ad816f2c9e17a4b34926d24aa17f4bbb93970eba45440c6818b030605fcc4e8035049229044cd957d0596591c105918d1efa2db45c28b7316ea2df431885ab278d294e5b780c9155d29063c9845e903b1d742a08493024e00c4b5542f3b07642842a990a88563259c22590a48137026c182926d24aa2074270964d2cae49ec2fe96a52f3a1cdc27c856d02e205acbf283f514821d6c17997af2b020c2423382b107ca1e3cbba8a5286130c0c155951885e7572429c80bb0612367cb4e89c31b8e552c2de82f317a929061829255103a595cbce97e507ea13842fe816b0ada026c27c87372d4a49ecb26926d036206cc29b86f907562904bd7945107ca112cbb786a314a75a743ae8bee94830c1492a881d2cae5e74bf284e10bfa05acb5281b10ada593404d84f90e6e06cc29b86f9075609e43ad926d0c820c1c0d9862903620fd4bce969d14a6049c1dd8a4094a70bbc3e88af294835a745c88741148205dc919889124d21f94a418bd694832c941188bde903b0c14765925524da207404d80bb060657e4b1690a510e24954936816f2d3e069400496bf0b06493c330487189fa50da158c71905621be240ec3051d964954936809b283a1984bf284f910e21e4c40e487188a60c0c38c94512752151a40ec09b283a198439b8ecb2f5e0c14936962d24aa2074852938f0af203344bf84e50056567c946481d860a026ca0e97e507ea198427c87371d965ebc91f926d2c5a49540b796a52d3e5a2400493ff09ca20742a0854725da160c1248d1b03421c440938227017e2fbc81398052f6a))) (q (ReplayFast.packedGroup 6 0x1d6c610816b0a850aee098818901361edc37986230576351a2a1c4e50bf90bce0d593a91ab505c607d96568263026c96583050c0605c42a1816501361eb43dd8141006220ec0179641298a3544a0982bf0bd21dfc3db875d0de6189c3c781270eb61e4ca1f8333292210741ab8a8701ea06bc4a78301060e093405d8e210ab62b7c09890a9162a481c21e8b22826352c4369813117522c4a098c2f301ce3534098900485e72d7c1798b2095bf42046a69012950f49dc81395cf1fba1d1c6a6455b8e862c542ad87d116511eb60b881a50c07026c2a181710c061eecb208a871c1206d2301c603150e05c43d684532eb11eb604d87ad2aa6150c30181651d461ef23d6cc290c0705c4543854302ca026c3d687bb0282590401496f51696114c30147ad82e22a1c171854302ca026ca0985e90f764b2c3db94c507ea0504b208e09057e368437686f50de600bc01486230f5a0edc3c796492dea4414093879305222d2c2298adf1c821d0c5e491d9086e2c4c8cc85531c8d2c4e59c83cb16252ce65fe8b9f184e2fdca4c8b38950f150c0b28e372cda2a1c04d8e370a8605943db8ea3a83e5afa71bca871853150c0b2809b25961edc0a080310eba5ae461496be950f0c142a1809b25961edcb2086f30eb6188c3c78c208a8705c454385429c130ae4c454543860a026c3db86f302e2150c0cc875b1617189c31f4543860a382404d92cb2fde150a157c55b16160aba2a1c54302e22a1e70480f524da02ec181454381361edc3ad86f3259605c4a6287bb1c12150c71b8099220a33dc213844f0f1e026c3db875b28264b2c15f8dc90de6187c9a298992dce2a1cba64e379386188c9a24e0982e2026c9658e3701364b2c0b894c50a8633143a495e49aa314e42cf454381363a8c704809b2826150caa981712bf2062ca908d508a8705c404d92cb0f6e38dc37686f31d960694b4f85429d97026c3db86f302e24b2c71b818b034a188cb0c4ea382e203ccbbb4e878b7a3a22720c743234e43ac79b913103fe40b271bc4e12a35382622987ba9bdb42d470285592141377e66287451b5f52a4b854da189c250926c4cfd12fb905c60b883049b035cd479e4d6581c2611a6a8d0271aa262325ebd1650e92481a0b8c12702e12ea63a1843d05e521e68df85131b0105c604d87b725961eec43c82bb1ab605c45d4841b089606c40dd86392dfa222a5d4c17101364b2c3db88791ab613745eb417181364b2c3db88791ab6137415d8d651752119c0b885fc9acb026c3db86f50dda2ea416488790eb64b2c6ad84dd057649b42fe81711e9e35943ae82269acb2c9cbc08b109753026c96587b710f2356c5d492552596033c016888a9ab71bcc3768c290a8d2ea604d92cb18522ea2662ccc530592ea604d8ba925961edc43c82bb2a1e066c8524d119d4660a2614d2552cad2ea60b28141135b00c444542bb8de61bb492a969f057521e604d87bb1752590443c86331aca112ca0992cb057e167c3db86ed0dea356c213875b08361074227926f31321dfc6e48d8929fa3e6c25c984324da495418182910eba1e3c6148daf14ba0c74a6e887f06f226b4c05868a985301ec1b88c29078a0c745fe8b852be634441b393d29b133e6cb7696df20d60c741b84d6599ee21e26adc0f908a60c1c180818d2a0d33de9fe8bd7988217f243cc09b259621e42cf8ba917ae4f746b296410336119c3ca927719ee36248b748799752026c96587bb17ae4f746b294132c82106c20e81bb27ce5ba443c4cc59c6e5b547c648798b3e21e46ad95e490f30eec662887897af1e3c5eb4d69a5ee0df25ebc75b1aca026c5d487b70dea1bb45eb819b059235a26c4ce7d0e8a602a6b4c09b25964f743ae819b2c8249b42cf863f044e061467b8793230d2f5e5d4809b2c824b2c92a859f31324fb46fc96b117ae377c7978d6915a935966b284e52d49359604d92cb2cba1d6c5d487b70de6063c30f91b49aa31d0c3a492b71f1e077c71c4d4d838606fc7434ba99752026c3db86f30c4e1d6c31f81b29843167c8da4ba981361edc37986270f76353407c845324da0c1a56fcadf2046488c0ec8e7895bf2f243e88adf0ab62ea49a68281111e217ca2a8c27184218ac5fb4d4d81364b2c6a3d65d2c3133f69b7935c963f374469794b50e8a412255ec73f157a2c7c2c687d1186133d66b896f299e713842a04cefa7524954b2b854099db60448284a93a0c23e3c0e28e38855f2a143538a9281370abc04d8bef821e22825f6ce4d038a3e9258fcbc917d22e4455f8077164d2af6a238bc917d22e4455e8077163d2cb603d82812b592c465f6905894d719fc2a04a5d9a4a071467e4a4d9c8e07147ce49fbb0fa3e22157c2af060926e68f489b91cf122a63a18749229d222e3ae96b88a4b10f4b93439b8a1e14543a18d888663071c70643098da655d2157c79301360e6c292818b09c2546c39b819701ee0abc233926d06110abe04d85250736065c15783310f1e026c270951b0cb6062c39b87b9032e0fd4163875b0aca593cbba875d2a3217f413c83af188202ec9458f4f06ba3bc4454888b165a2e42454d54b149a29741188a6a855f1384a8d873709c2049ca8c926d055d149604d839b128613843bf964f24da4954b5285fd2d06595c93d814902e2143427c854f0e6e196c4fd84272b025ebc5f797390336) (q (ReplayFast.packedGroup 6 0xa840199833109e5ae4c2996cf10b2619401c815505ba4aac06c8b22905342cc6a6902c855f0eb4157856d0ad2179a24ec0f1036614ec4bf42af8afe0f9c1d6849d08ae0634226882930aa1d143c782ae90534d2c3ad835b17be20a458f8f851fde3cf419d8ff2963f38ac6df81d31bad000601b87ef0ff602bc342808f00023782414d24b1c81127624e8d5c900720b4092449d8eb60eb4925934b268a167424e95c90352065c6e38d9f0b7a3144301c7c3189d12762bf85f724961d6c4f891610bf202243ae824d07ce552c2a783d707ca109c3bf878f290e180c0c996fd30665ae41128ddf1a1e12e468885d91b92200c732903b21221d1424e90a09007372468781f5190a20b452688811b6a4d4c70b46039a2217dc0d9969d163e180c17485d91b8e372401e87451fca62040fa9575105212fc4018d8f299239d2549ca872dce073c0e48fb2875b15fc21385f70efe170c2cf8e112a36542c0b88d1116525f347ce924f0bb2176c0c98dc9075a0f941f3875d0f1e1e4c11384650972341c21283331d462a4c603929b209e415c26292aa980f301c6ad8d689d4712e468887451d464a6c8388ec91ece0df4b4881349d47293412e8d68990b55d435986af1909301ebbd8f8097bf51045c343ad875a1e4c5ef47818f025dac6df81c71be12ca62cf81712a1617dca8d8e110afe2ca460387b70f76386420e89ad1d9936560e481cd1b9d26b64d69342980f1e4c60385db1abb1e3cb7b87451d0a42cc0e28fce980f15fc3ad85db07ce390460381932d39301e2bf875b0bb6119420d83e71c820f9420e85d91b92344421381b309725bf4c19821f0486341c3ae878f2d7243b46034b298f26199470881711652064c4cb878f163d2ca63c7857f0eb617dca8d817108ca0f5c0d996fd07ce19947088d112a16109c3bf81270eba2ca42ee82272c36341cb5c833306ae43b47108d5d2f5233da6aec6652a9638dc17498652f523456777888922792ca60b886651c22377a543d6d721612076c3f98768aff1e4c3ad8d150afe06a42fb857f0eb62a1c3c7881d23692a1e3ad85f71f723b2c9a58e112a16167c2bf8a87033e064c2fb81270c061d74b55802f04463654bc0969c950f265c2bfc57f032e1d6c6ae857f03462ca47c794c50f1e2a1a6aec57f032e2ca42bf85db03463b2c9a5987a8aff15fc3ad8d149a17196495e4715994230443188c508aff15fc594875b1d4515fe594857f2eda5f3438a457f9652543c3ad857f0bb6342a2bfc75b1652543c2bf8d0b8f6e4af22bfc75b0bf215fc0fd80d5031a5ab459485410a1a170c2ec8f5507be1d743c796b9204e37e468d84691c6e5e04b4b8d5d0ff60744064889f1a165a547c34f558eb617e42bf81fb16521504a9381270eba0fccb1395fc8aff2ca42a095272a1e17dc7aa84f92dfe4a042bf87158e2a4af27aacb290a82543c0d9875d0f1e5ae4b7e83ad0f721994bd48c20965317dc3ad8fb90eb63e543ad8f8f0eb62ca468ad79125792ca6a8585f92a9e06cc3ad81270eba3efc1ef83ad0eba542c09382270f1e38442fc954f257a1eec98b85db06b65e04549982b0f023d54bb58d1516513efec1996fd07e6088cb5c8d949f733e3ca8d4e638ade25fa70fce1f1cc6397c72c868f275d3e76925958d0b3d3e562cf8f8fa6964af27c6caf30f862bd27b1c04d008e39ca74dce9b1f7e3e54a818fc89e9f0394073916c9e970f949564efd8eb618124f8c9f1143a18b44ff4ef1ad42179a3e4c75b0f9136360978d8d18ed1f2609787c918ed3b669a38be89dab303c3e18c108d931b24ab04ecda46a179a765c75b25793a8e3c791b49ccb4a6cc284e41aa960ba471bcd6b15a9384607896569b6f135c25a4da1825e2f9c3e98bd49b2b1c64774854a9b0f0cec19c8f7e9ad72b8c3168af29ab743b4ad398629a8f39bc2628e649a2b389c18f8e0696473adc59190572c66415267bd1750e8a48b2677c6f704124a82614d1f70e8a45524e2c9c51445308695b9535244d2ff668a86851b6519163228a8e97532ea49118d990a2648325fbce111b6d07fe7f1906f1d8e40fc0ff904a979335ac28a8517231d2ea65d48d870a1e36525d4c5150a2e48125cfd5a706b12ce619c8c9e96473adc0828fd2964345a489e8ffd22ea3bbc8b181552c692c4e0c286629617036406f8cf88a87579c2a14b0984d61b4a56fcf0b1dfa0c6c76b49c780722222381c6fd0e062a124a7ced522b244fc19d8f8e8da7049c113454389f2543c4e3854082632c24795409b81364b2c09842f385e6621c0e181c91e950bce7f08f6303aa42c215dc0f127d90abe74291f703ae40b2098c30502620bcc0d5809b0f7604c40b58b4d05760bcca0987b70322150c20d8e090eb6067495d86f30bd2188c093875d0f1e5aac01896b90da602ecb5f858b1a5e270c6d794fd0f4e0aba369c09b02620aec17987b7033a1eec5a681910de6188c704988e8a874ff42fe42f3813604c43db86f30a8606543ad82f31615150e15d809b0f7604c42a186d308962fbc0db46d399ee0aea2a1c7bb02d6541215dc13105760674a6286d28577026c3db813105760bcc2cf8131034205ac0ca981885770aec2a193dd0da51eb61c584668da704c45a6816b013617f42728dde8a8704c467785428c07049c3ae96ab0ab700c4249454381361edc09886f30c46) (ReplayFast.packedGroup 6 0x158c00080df01b233ea2b1c15302b23bd2000c8bb0002360a209d1e103864052156c4cb098a476a060cd4d1ebe3e32058c40708262aa2049c7c30181006604981a70126066c04981af0032158c04987ab2e89006600c8563016219fcb9440b1855a00642b196c702ca5ca4a138093016218d4211874081631c442a380b105610ab62b182ac8e831eac48e463587d618fa2bfc46b097e12822b1c78f00310e6e45784a085e32c8469794b703922caa058c4f9274900660588019055b024c27094270b5232249a5863d123902c604981a70c69006604981a70bf217dc04985c30736176c2ee82f124ee1d040d692772a3a143429b85270a621d748488019016234cc830905f20ae41546f885592e2a1fec34240b18afe1d14850909b1c0a37b456988b1113e4cdc40280b105d2532200cd2771c2200642b7854f129e418482b90550ac611ac56988b1114a5c8c8198127055a435a4a7c24d0c6e15fc07087451d92428484d8ad313e222c40aa933720e22c8c136904085e3024c31a82f10e83167c3ad897e85e317dc04986352a3a0e6c2ee85db035a18a42e1850d0a6e14c43ae8d0f05e261943a0894f1a221e4c09389fb1482299c8bc81cd1c71299e4a888ba9483054c0ac8ee2917701343f5806b114a22e445d49fba2c60734716495184b6098487692a721791d068b481cd129e38ba178cd0f0bba176c3bf83bb0b8611143a28741148227ec4a78a67097e11ac5fb8c2905e2094412b88690ff61ffc44f88a7120a12842428679121e242448d896912a21ea43ea4c29897e013422280e525f620bc9ad4bf79b3607346804a67a42207347374a41a43a07344a78e7493f7054c0ac87931e0127c6026925892ff425c31f494f88d2384245dc46b2a12128231ac093033630a21cdc09303360e6c93b86350e8a5a74b3f8cf48c6b3624b3f8fe48aff1d146a2439b812617dc1cd86350afe06f40e297331c2203c42b785a90a6e25fa2bfc6351b0206fc3a2857e8c6b5a74b3f8d708aff3624b3f8dd287370c240de90268613358c4fd42cd85d2299a060cc3119420b3457940938182024c1f58e25025d03066d080938f1e024c2bf875b018217dc1cd83090bb61774610879308ca068c0c681f9204e18848da81d903b613fcb1d80cf312e3b021cdc57f0126067c3c984648613024c3c9857f07ce0f943ad8427018217e42fb8465034606340fc875d204e0d6c184924b0c4a4e94bff8fae861337e48da89f12a1e150404487b92d720934019822517be0c243a18749129d0c267fb87451ee5024e3c7857f07ae0f9422684490eb6109c06085f90bee0eec93b875d1852064c0cb8f2f17ee34f401c8c852496024c2ed93250bba3084aab8357039a43b49ee8e21061239f2049d791249634f468d927717ee30a40ba8df907ea07d4415882d266e22ec0499773073618d4c3c8c210e8a603a31ac5d91d3607149ee8e7c87371d0c1cd8b3914820dc2049c6070a1a13f4a8788690c6a02bc2a2869d0f86024c61b8ca527b62ef2642c0b5236930a693b9027271e070c2ed8c20816b065cb7e972a803b02d400e42af89820aba28cc4050a31301ea7e96ec9673038c9864b2982a63bea591c0e130012c860ba8dd0963f1e74bb449ad82aa4d4a1f7c64b07dd25669c992468dab096436a4889849e533240fc64b103d04d60a5813490a30974c31482982a63a72368c4db0da11abe12794ac8c1713ecbec450182c2541227bc451196d12762808958875b1c4c98f42af81c6538a10bc719042d0a8e37b932c818b30cc2c68c10818315fc3ad85f90bee0eb4925934b055e01442ed80c101e20064b41916107ca0f5c1f392ad2f5603140d1844d05461274adf826f09ee3fec8aa81db22e913de27b860b03b63ac469690031fd60a6418f8a568c173614b1e90df0532295a27bd02b1e6a46946cc912f2c2e43a224ecc2919ee076c81687451ff50a8e2fb805101e245842fc80190eba1c0c92597ab255a09342ed875b26964e6c2c584272a960a8c35295bf04de1b149d7866b0e3e39043a58941093a0b54304864d072a09fc5de449d9ffa3bbc89e90f722ae2ce486342d598f61f0c63c42a3a4965eac95680f12d0614343ae85dd0bb61dfca4393af05463904234853316420b547f78ea91fce3a1c7fa42d585aa182c3538c7088d303c473142d58c16076c7ff8b468547583c11240c58ade1272060c2af0bba176c1d6924b0afe1d6c9a5939b0a9e162c21385f90bee1dfc1dd879307ca0f9c9568829034654cc07d818d089a4cc428684f9049a1d742c487030e3a4dec39a84792d7226b401984690666089468380c1018a0b54adf8c2919ee076c0f18de6818b291c5758aa326be2bca060d54b275e390471b866b04f62c7c06080c51112019c357874b128221441ca82a3015e1fec3fb888109ee0df4b694b1f9c4e36946eb8c9f1c0d222602380c11a2a078c0ec8ff2905317dc2bf83ad24964d2c15785dd0bb61e4c2fc83e5255a0f9c1eb80510eb6109c3bf83bb08ca1e3c3ae8b1f1ec6260c41481972c365bf4c198d1106665ae41128cf711121d148ad8eed22764d248624889a166073474248299ec606cc07b95c901120934212833310521d148ad8eed227638d482e80d911112c7e1fa92ad00a24d14aa5850d0b3a02241268e411c6e109413d833306ae388413b820b044a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xae41f383ed269600041dd83eb951230b41f58c7487db1d6c0008c988573196408f42b1a4862b0200cc3d707ce0f943ad8001077600641f68bb716a2312c64c8a8918160c34318840f1531006615883d707ce0f943ad800107760fb45db8b5118963264544830d00325f2c63a862d03ff07fc54c401980022a243868c4b176e0eec616971f18ea047c31c941d0c8217640ba8197081e0ae43528a6b00310ac615883d707ce0f943ad80010776167c4bf924b268a0fb41568bb718ea2d446258a8918160c34b3e87b115310fb60008c9a87d71c34b4243318eb63282158c3d700020eec3c782b102e25f7ca438c8f19361c9c3b88bb7112631d2158c78f07ae0f9c00083bb05625f2c08f941d0c8217640ba8c9b05720fd4232838501622e0215ccbb7151230b4bd3827f074a223c988885f12fa4bd464786a104525d5457742b180020f941f383d719360ac41c282ad176e31d46258a89170218b45b242b188ca1d741fa82ad15222edc63a8b5118962a2413f862d04610ab63ad8c98835b06b45db81ff881a2bba0d6cbc508162c1200ccbb716a22a2458e8c86800300041f5801907e20c02049c2ad0a9100060498f8f0002024c685809300024f84379978d257900060d68019012600040ff85db268a18fc15c866506024aec1f683df13865bf428582a90f6a26e4c0f95ad08022af20ffc0010126006415c81ad0c7e4d1495e92bb0f763104c2b93fd06020fd4704860505220fb41ef83e9132e1e3c3c9875d2ee62af415841ad835a07fa15cc16f262907fe0498001003231049fe83010c0a504415c84fb111615020d6c639035a066c00c81a701260c0495d83df257a07fc3dd85db12cd07fe049801925760c0462093fd0c0a615c2108291012600041dd83310e7e1d0c0ff86410bb61e4c3c78fe5149a110c87941ff86621d0c17887930f1e0d5c0ff902f1bd60734c1e41ff9a9a60ec0ec81fe86633abc73685db0f260d5c5d88ae8856361648cd8e791b26439491292031e56011c06b84cb02aa0c7caf642ad89f65caa049c09300020ab41f380192ad24d2c225845908aa57bc48e85f70bf24b6468b93ed019a1e34014813f17be3df43a18d96855b0ab4000801908b2112c049934b12fe0ac42ed924b268a24744dc87430f1e2072158c5810bba259c0cd924b268a2a4a156c0190126000427c8459055a176c2ec858309fe0ac2156c0190126000427c84590b0216142ee84ff05e1024e00c844b08aa0cc40498019089600042b185db055a4c5cbcf83e7160255f41eb83e50896116431f93450c0a0ac4c1996fd29a65ba43ae93bb10ce26e2156c5630bb619041eb83e707ca0064225845908aa0eec76a80b50b1a259c8438faf2af6065c0c9984113723e3452e82ad0a2e03245cf841329de395a2b1c019089611643dd8ed5016a16347c680c91cf6396c0e78dfc81270064225845501260cc6af780d08127024c0438081302a0062049c01908960cc43dc8001012613fe37986ed032e066c2a440938032024c22585db08b2259a209c68727790cc604985db0c820064225845908aa00041dd83e507ce0f5c3328639283a05d40cb819330865db438893bd055b12e4213891d016a1dfc7c680c9055a37dc411841717790ab66d58e3d03ea20b444089ad066236ea05acc330f8630c2049c01908961eec0008093016a047e27e93e0816b0f5c00c8459123a0ac40cd875d0169024e00c80010b861774bed844b0f76059402883d708b21154302811f01ea06bc04490350f1e56941ac8f8d012653bc70f80c91865047e286811f0222066c27f8186823f3e340498c3301920ab45a28e031bf6047c67842adaf5203247ed81c11bd1000600c8001055a31042708efc87d35b9c6ca8fcd038a3a0a156c001003213847c795b480030064270951f2d6a006427095b52696104c1f48001055a0f5c1f3801909c256d4925844b08aa03f481a835f25ca4d2c22c82e3077624744e28bdf24be1d747c694ef0ac619042ec967f1c3e15bcaa593af04f61de4119839313d2314c5df456f9f66071498e45638e06492c9cd92e50bce15a4c1a8a932a964ebc13d823307264b84353911b0c122eb21f4c4e102ca3bf400082ad00321384a8f85db2b1a04442ee95b509f20f5cbd585890dda1384ada934b2a3e247400ec75d003a061a156c19b000300642708001055a1d6caff8634855b0ab400c844b08b21384ada934b07d2104e2fc891c87d31384ada80fd206a4b9433f856e855b00640b2805123fa09ac2ee95a524be138407e9035000256d4225845908aa547c1f583e507ae0ab4956934b036614ecae48689123a1e342b142ad87ae0f941f580190002112c22c8455255a059402885dd0bb606cc8fe826b2b9252c427095a5049a497c07e90352b6a491c9a5854f06b20ab4a7795f91c3e104c06c81bf13e2405a000c01909c200041f4875b0c6b2c0430240018032112c22c83e7000219fc31a956912cd19feb3f89668c6b1384ada92e50adf0bc4aaa85e68ac72f7c2b194ef210a411ca5e96e516b1158e838904d0672423a000c01909c2547c29b95b50a1a115422c844b2a3a14c40d685db0bba0594028925f01fa40d48fe824d06b200042b792f0855b53bc2b14001a696153c2e18f8d17be10440008fd9211a03060ec8df680032f7c7c684111c42343c06082ad0826) (q (ReplayFast.packedGroup 6 0x1c14bc24545836e0eb605d9344801b584c093800d075a1f240dd810f025205a436542d585aa328222ecb0108b9150e2a285428a6714ccbd944e7ac16139a1d6c1270cc600340dd810f162605d432087c9025205a43d58c4d1372508cb288a4d08f20eb43d3881d14b21182548c4d12ae929661fa8a250d4a1e8c52c87c31f1a2ef44198c8c94b32edc5778833190d23ee20b840f156918d6560863515a51246a6089d90b06124447d93ec93b35734ae988fb806601fc11147ab98ca2eec5aa8ca115e61dcc47d453f977a0f145ab42d598ca313c5aa8c93170a16ac185945a801b003433140b785aa31d2006c205016e0034333817f03222c4c3e48c4d0f56143421f8b59117614fc2be8577087e22ec333854f084e20744ec8a592ac61e5a52ccb1516be039c59481f5105e235c2c984cd303927662ca838529de10941e6481d96aa2d5c3e18b508a7f02e429f923513d910fe40e843f079e4d5240ecb55162e0f1c52847ab989a20743d58b59312622ea3d5cac115a618d421fca8d07862eea05bc0b7040b1d7c62640b7817602dc00686670c3a064458981750c8208145ac8ad3087e1cd43d589b996b218c476a8c0a887f2d6421f88bbae9216dc2dc8f04887f199cb50843e840b02ec3338b1302ea19045608ad3040a1cd431a87ab97762bcc6508c6b11f518d631883c517250bde05d875d040f125c24a80872c49081605d8b1315822b4c0068c4d016e18740c881750f92109c8cf82c1040a582cb5082071522458459584bd09b22c243ae8a4315d22bdc2c48a1b26162762103cef7162a2d7c5888159063a0c6c9ad825d1da6368c6c5882e840b199c30e843e83ff2f9c0ff8ba1078e29da006c66301ee250c0c880990f92199c52685652b921eac5cf89b92e96081410381271c4200345ac842717ce16dc2dc8a5d1b5a3b4c78f8ebf1dee03642618c9c801b081c102850d0cce15944a182f720f6393c8e190d91e1246e488680d902a616f4127800c85ef0814a58820703fa199c2b2854f149a250c5898427158229640f88be7161222ec52e8b2917461094199875d28f20d74a4b8b012b7618d417b4ba3ad9a47725cfc6670aca187458995c9149a03dc4a181910f9202ec8cf82c1285e0b1c288973f024e525c25e8dc915ee2cac5accc510c06312a595c5b70b7236b475f81c51d312bdea5884270c6a2bdc83d914923a620a45e84af795822b4c57b8b099d8616f484a4af795d216242de83c51dd63ccc3a28c9895d33eec0e28e6895a72d543188b2e9583313c5d083c516752af607a919f2f252ae615a8b08955305440ae8f56953b05640a68f9695273f8c0e98f649523058c1c297fa94df17ec08884192f8129ae70a8f71038a40fa533cb4d07d128e651c845c93e334c44f88d44948339ac73f8dcf1b6229047394a398376043c51c4a5d8b3a166c8b04a4d8ad6199a43ed25f0f2d04c690f9203026216ec79548638f2e31323d5d3350f56199a31ac63501ca03647194635a0b6036c6ff42f7a1da388452e9865149a18d411a884110fa218c1be82f715ee468a52ed2ab00d646448d19195220222e4ae24a4da23e132c8964a43838e072c6e64a418b765b0a3d5c503266a1eac9914a398376549416149fb9cfe072c85549f18d1e34ea4dcc0f72f2525fe0a78f608c6b61941698634929f0e143cb48fb861a230a248c4912982020421f48bb913e103c54e83cf1485227e207841715711f263e483f091271d6c5f3488b8f3e2f2a2e9c4990ba5219e64b8510903b02040428129262520163af8b268f9f096ca5347b1ac2618823d5c56508ed1e3662093de87e34af41f84741af622f92393d5b117790ef61de872717221cfe1e28b26877b2eec5aa83bd17d11c9e1e083cb162d1a2678d918b063e4382343ce0303ba3d9233fcc990f9e2f9231acd47099612fc73a460981ee5d2a2b1cf3f1bb207147ea44fb8826380498e44138826071c0e28e5e88273ecc0e58dce87f3130426391fa87db097c12e91a885730ae482e80e11a810ae607280df1abd0ab626e8cf283ff2f9c62740198eb6006208fc393140900660ff8001193200641eb965b07d900660008c99189607fc00c85f90bee2edc1568be507f2104c57781270cb2326408f82b90c62302a209c001176e17dc2fc801903fe32641f682ad941a0b8c225930f2f3e2bbc5448c9b082e0a0438683e516a25b2403b888f0c52217c92594551859047e5db8c9916a2047ca37807683ff07fc1f182ac87d705d495a42ad83fe000415683eb19350ab61eb856283ff07fc320800107762edc6258c75055a05dc316926917f62bba0ffc001189600643ad8c75176e0eec64c862d03fe2f9430483ec83ff0f9451c83bb08960f9c3dd8a8903fe326a00cc01909f60f8c1f5c0012cb6312c64c83bb26960f7c1f5401989f600640008bb717ca312c209934b185a18d4ac78c748c6b16b42798aee88270004625801917ca2edc27d83bb193218242098c748c1316b49a58c2d2d0a1b6c9424413882613ea2c4d787172515be1fb955c8ac74c245dc44fb8eb6006400083f191f60fb6a4a8be4803300641f683f0888703249d943f18eb600041dd83e507ce0f5c1f88413af22066c21143f1a6964d1464c8a6f07e2104c56b8c1f1746515c205852288274d2c1f543f1975e2d24573840b00ed0fb60008c4b0032) (ReplayFast.packedGroup 6 0x12a639a84a90d861a7211fc6c5047d296614083f7312929362d58a4094874cfc2f94a418f3e0c34a5c4a39921a1aea3e9c5ab1115142e3e98c4a88eb11d428549fb97ce2f524ecd38b2e5d25464a88b9892eb1f445ea496faf362eda160c7190582151a2ebc97712ea5eb42eb42ff861a0bfa290d375298d0e4e290844107252546566937d16dd252e2d594fa91c74edc351467f8cfe04ba1fec36506160ff4a634741af021d02158c40d0562252245dc7c3176d190e3218c2c90fb43748c248798eba322a434c3ad00ed2196145820890c3462c7da833f223508fe11f96528c9f193c8ea485190f24732393c8510e4e434c12b913e8beb3f5c0ea8f5885e717d4179908c90030c547ec81e11e711f1e20e845f06b2099461c47c1811a21923d5c8291d4a3b0a393c25f12a102a614680a88e2b50bcaa74713807200dc68646e5810a01f42d34645814a60da00ec01d1fbe42240e98f60801f003c844800f1fbe075c6ff461581f652ba2fac2f3152515ee730901d03a23ed22b9d3ed0b01151626f95be8a7f134426692248a77130c26891e68a5327ec8f74511a29a394c16991108923008401280bb051e14a223ec491038211f2248d01d039637a2179c2f330ce3d340e78f42875b1bfca37437381fa144218ac1d503b63d6a179c1c1037a3ed216ac1bf037a370a00ed44d1e91003e007901b037e3972007c1c103963792006cea11b65001e1fc87c9003a001ca048d60800f007400687c9000e2f040da81b707b257e41784007803a1f24a04800d084e001c8ea90b12452056c09382d50a1a003c0c88d9901be07d441593370d0a02cc1798e8285ab48a4858815b0302109c0078191169a36647e680df03ea20ac4169337267e500490c8c4d103642c46cc80df169a3f348ea82d52c5e299c179c29b0c6645d216acd9905220a1c05680b3011a3a0c9ee863329e615ecb1b857305862ea43898490801f06ecafc83e914de2a1a003c1270f92003400e9409000e2d34007818102fa04a4aa5807d160203346628c071c820bcc64c41ff9a86602467f41219cc23ed40e2908c801f001c0c8801d001a1f2421382910242474483f8d7f02b6037c0fa882b266e21a459c850d0a2e472c00791bc82431f240038191003a0a1c469817d02424bbc38c959d05fa04a404281ff0b4e024c10c968683ff4a0c16a41218f920074a049344801f5c3c16186ef226e4b244ec4007803a05f43e49409001a109c0dd8127001e474483f8f0d0b7207fc00391cb01ee30fc090859514de11740a041219f56301c2e793cd0ad24712003c15b01ce133409081f5000e20ac4168809267e04dc2fa8fab06e616548c241ff8376234c2fd95f9180d003e0dd801d0f9250240ff954b05e6313c5aa8ca118ca1dcc6228c7902ea4e6c0068e37247625d496e86152db21b94618894b001e0c5418c85951dfd0bce1e78b470c5a2cea16ac7a705a9003eafc9345003a00343e484f905e616042c286ed2d7e4a1c00742f3abf24d14626853b14ba14d40b982f316b22cac8568a4317450bce9a28c4d14ba206caa583af10fa4a0c66282d51c820f3c5a841ff837600743e4940907590076006801d03fe3584baf841283ff00340ff907f003a40440da8b4d037a3eaa0ffc2f303fe10fa179c01d036a003429f8b4d05e514fe006801d0c4215120ffc75f03fd0076093801d0a7e05d421f87150e4e5664322830d04fe0e9c988896f0f56328463d945d0c5a31423d5ca8b0f864a7a38ac01d087e003483f91d123aa14fc38a8f0d0b722d6238ac10f169a5e8ca7e463590c231ea00ec1270a7e35840068c4d0c6a02ec38c81bb021e007231ad34523aa48a456086350e2a5f0479a81110b763f3490685cf2d42486238ac10f2f46299a29fc127001a14fc38a87aa8a3b22ec28e47ab887e59545ac91d523a21f1c2dc8f0d02fe04a404297db091d14fe093800d0a7e1c5692484128c6b31945d283c5167d14fe400853e8b1347548e885b91e1914fe0068c4d266a1d74b2a87c1092a1f1c560853f0c6a1c5229fc59f241a488c29f85888c6b2b043d586350b563192400c00d24911f1e8de8b5923aa16dc8e847c181765944b1481ba804f097401347ab958218d45698c65191632645dd87730cd21c849fa46cbaae214fe1b883c51229104eae18c670ca230ca006c00d07f31d6c1bcc12f18ee1f1ca36400d801a198a0c1caf50f822bca06cca6d14e62a22006c7b10f925024006818301b20de46c6838b11c50de6a77843f14b103660c187c9281200342138333024e10fc8e7907d189a1dfc1c2918316b203641c2817f03761b2c09440d982b60644afc8f0b1ca200e402380d903ea20b44408379100216ec64891d72ac646ea0c1c61d02ea1f24a04800d0c82104c0c180bb282206ec4a18b4d024e0fe43d544138f9250242fd800d29de109484584132bf218cc51c4183824e1f240bf81752812003432087ab030606ec5a6812900fa4fb41fcd6b30a7e23ec3e187a5176e2d4417bc07715dd060e3e48c4d070a00340c18191189a473c5ac91831e1620742dd8c9105ee46ea0c1d5f90f9250240c88c4d070a1dfc33381830c3a00342138ac115ee2af48828a4d0aee1cd47b1879716121d7477b8ec5026256ec07383f9292e290464e81c51edd2c263cb875d2ac12bde3e4956f1899296621291b09373))) (q (ReplayFast.packedGroup 6 0x40c2de811c87ff1e6438643f788c2119c1fa938087c70fdc67e856e87c3224c1b643c987920f8a1b6c3f918a20d2c5d083e1083e2dcc1e98a3517aa2b541b68a770ec2311c3b18b3b07920c2c1b283e3ac7e4e1ca4443e187f231441a58ba107a60f8c51a8bd515aa0db453b82e508020c048a083c90ec62cea1b6c3d307f231441a58ba10eb604bc3b18b3b2efe2dcc18586b5188628d41b683e10e2e2b545ea840125d61d84a708c470cd2278c1ff8c49187e1ccc9a59531050e1be493293b708ea1a8a1e9cc4f189625d41e98a7706962e843a7834b17420fe4628841b0a162f521e9cc4f1ba2313c1e9860316750f4e1a58ba107f20f4c628460386962e841fc8c5108360f5cad08ad5079e4c5cb1c8c4904961dac5b943f98f5e0fe2285cdcd189d0d2e1a5812716750d2e1a583f987f2312a1a5cc4b0a160d2c3ad8c4f15aa0f14140860315f2223c3488c490e66504cba3864116e61d7462394050cd230749a5979d187e286462146918a160d2c3ad8c4f15aa180c57c888f29d201dc31482810a322dccba397f7083a1cdc3208c1d163e310cbe386908c07102c56a434b873a2aa428594e915aa0d2c5b997472fee107439b87330c82307462486910cd65e7ca2b8c42869704bc56a830d06d60d2c62486ad28bd0d2e0978ad50502142c18694130c820d2c57c955b12a6313c53b963118850d2e399836b0ede223c446887712e60d2ca028133045230749728c3e8a17312c5ea850b0fa2313a285cbd50eb6142c09743f998a20fe430146919896107461f97af2e8e049c98b979d0dea2b546248c1d0eee126c348817526022e843cf8281126650745fc4691983a2b54064841d262e312459d8c4b28b22e84140840b061a48e49e5812b111e60c449083850d2204ba6e8cbd51b9b1f446254dc7974218b45d54bfb974216b45d546df8ef24dda2ebc6df0bad21e633488788b631d7409743ef8f3e4afa170c4152562519a0f6c64b09e21cc40648bfb0502102c0bb88eb103e223c448924d01ca217c46588250b620b841f7944503da0944260814d27a1357e0db81b52bf21fa44e1494b8cd61ddc4a5895a95370c4454d447d8c66119a18ace531afe472c8de808d1abd0bce179847d0629370e18583cb0dad36d633483fe83e751cc0f94db3a3e247842dd8f1a9b5b05dc20597189b4b178491093610bc536063ae8d8127750b76064885f119651143a482dc9b470f9c89b45218616148462e49738ede25ca6d0c177061a0f143d4803f12c61ba4be14d9f82224c949f492e69b3703c49e64d99889e11541d84d9787964b5a2ffc0c9050217fa235c46b0941175e2eb92608eaf051c0a2802900fa033a009c90d00251a5e3ab86969b2b094412b90b89b1f0a04a024d8d801a5b7a348c71f0d21200695d8e6c8beb17d40e181c91e810c5617983151002619c7a1447d839e2002060c0c108fa076c0e781e31ba911f6060847d1fc6075c70140c19b1a363c0608fd89b1f070c0e68ddc9b1b11f48464d5f898e357a5e0c4cf178102c619980b0862b070c18a4d8b862257826c0c0871b01361e2fb85e2981b0124a2143ff8ef60ffa3e7c03b0f9d1b862ce8c0c8dbf1b7c3704d8582a24f3a34bc7770d2d28662038a189b07039c0fa4d8181026052013c159004d35c626196c29ac71ccc5a74d5f8a26038cb4d93390b310e6e1cd87de9abb03f4270932695330f1c54c4d5b8b76506a6a6c43f0716601c5c849fb8bbe05122d4c07300da16a21b6c12f03e227ec1b68b729a8f4aec4b34587aa7a54342c34d458822102c5b34d41a87a2e024dfc9bf170134ce07c83029a6344dc16186ef2592088a051c6f90aea028a2b1c5631a6237cc0e88f569a6306fc0de8dc09a5f130424f940f0b2d34b6832833f208d348eb9390629a033d040e28dda95ef05846804abd881656b2554c12f03e22af42058ba0953b5ae457b497f95522a744bf906c9a2b294c7244d0b84ba095c8654d098a064dca000c00101350b2616193b5059134060a08145005e55b267fd1370dde160a67dc4b10bc933de45491cd0e8a451a67accf502a6056c7994cf5a15e055c7644183830604ba46cc8d927ed31163c485f2974f2e9c6224cf3a4c61792678c5352d4119feba2867e990b321477c8f9f067e441a4e2c9c5141932de2f092630f2d32962b395da9577342468142cd859a2aea64fd0df22aa0a646c24c8984c2444a642cef906760ce47bb4c6b810e12d2622c69b24b930e6c388d871f3119265668ae30c922bd21a2ce931db60d1477a4c3781b603a4726482982aa30da3d5c8290f5530de0a78e9498535fd401a4c1f9e6a59949144bf7a43e3cac2dd920297a33cdc91585bb241d2f2e0f88c4a8f573a943d581511d152f063a3859897632ec485184c921252ec626684c721292ca659496f917612efe01c803b1d9d2aa60ad8aa8975f13345d74bb1a0da05540ac8ec2975f13248db4bad8bf217dc0444b9f8092011c6e145a38d86168a5acc04b008e3872595d86b1ead2c4eba98ed106363bd257bd52b0bc929ce539918095a709bc10f4ac18d321ce255ec12f03e22b52549d81f17c92a2e01c80c2950f13342f94a739e120c7c86c4a6f850e1c5c89b86ef0df1197e0ab8e9480f31c6403c464f8cbe193a533ca67163929b63bd96c08e1b1c349594a6787ea348a520c6691481) (q (ReplayFast.packedGroup 6 0x3497182872a721c6437c816903de12e405d81bb0a56343c97786330a4e610c3148935040636f40ba95a104321434148839d0a1647b4292866508360db4116848d1056091c99b8895086a5d3c0598abb16d5091e415882f266e02cc6ba8d53048e35e2116c1ef1a4607bc21e810716d62f6c5e78abf105e0be4116801f139251fa2b3c5ad24e114960f798430f6e07bc25c97a91c8a20ac99b880901662ff46948d6f282a35fa0b4c3df2a724bbc1438935043202ec30e8195025205a4b1496ab0a8256dc23e448d83ea0494292400d87be0a8ca9c92ef0c6656841438935040608640fe803304d602ec006953b29ea589cb5c8287060e366423ec7970a15003697783df050e24d413580fd060e366420d84532d6a0034adb965710c5003697783df050e24d413580bb0e324a0c2cd856b0ace1b3c0068493087100361ef8287126a4bbc13580fd060e5ad496395950176143414881950a6200342fd8d9f1899003668780fd011205241ce81731f36301c23e8c4d175a35840ff800d1c06412c7b2909f01ae3d12151d2ef07be02ec38c861d050e530c151898b0bfe50b417e8181006a12342a38ca50c15003606f800d01665804ba7461d82fa50b22ffc0bb07be0a1ca61893525de09ac38c82a318820c1c09480f92b2e06c4246985c8bf318c4a3241f38ef607ca2abc13b0bc914be3bc834c87d3112c1f9432b8aae3c9c2dd832a87471dec526434f9f4a61147d4434d8e5608cc968434b9f8e467419f9126846f08dc28586fb2f3a19e43ad834f069a047c227844b083a114c17183f5024e0d2ca0987b70de61c741f486931642301c1d18aa716060f0c04d8a490bee17e498743a3874624ac61a888f04661db21f4c7970d4a189c0ba8af32676324a1a5c6fb0cb208dc285875b069e0d341fa8c652f3a30c4188879f05c61dec1a58af310f216ac14094550fce1d621d1c2812e2224aa11bc1270a161bec1d184530836107408f8679089e112c1f48639046d0fa63ad978d084619643998d9f25ce361c603930f087d08de1d184530836107437d83e90c525e7433c834f069a112c1fa85ff0f6a186411b87e90a5e467c0d8423785c6187411b813318021c2c3118bd315b5188e55096e3166518761e2859f06e220022ffc453083a5e7433c834f069a113c225941324de167c31385fb180e0f141b8868b2b7241aa1f4c6f30c2e1eda1d1c453083a1becbce8679069e0d3422582e307ea5e441f483a310e2187409385ff069618c45978bf30d6a2b122ffc453083a112c6af43a388a61074225850b0df619e41a7834d07460fa432097912f3a1d7c31281750bf65acc1e28aa3166a17fc59f43a38df60d343d387a30c4a188c1a586310a160d341a5875f0df6112c229817f074601f407a94e68747142cbce844f0f2e56dc13986a5069a0d3c18883f502ea0e8c4488825111a239c44789132f225e741a782e307ea0c0ca088c0b18022fcc56287250e9616ac50f4623869a0d3c1fa86fb0f4e5e74bc8809b24da4954b2b83032822302c1a5971b18c10fa6bc887b70de6188c2fd83e88df7142c3ad834d069e0c4417183f50df61c34140948d111e224442f87e528aa1c5c0bb834b14ca5d6c3bc864128264b2c6154717869630c49a5936318c91c36285875b15e60d3437d8177069e142c188834b26c62b6c9a58acd26ce1d7c8f946fb95c6142c3ad8c7907ea0d341a7850b0df61d7c3ae834b18b62d1c63896a90ef60f1452046fb85c64d2c3af8c25168e1ad61e296e28d5b18fc9a289c28d2750fcb0d84228d2303243454679af3a4aea11bc2371e810d3e1a786910cf20d3420e83f516f22abc34983c50ebe2c32349c2812fc62dca348c679069a10741fa8693069e4b2c348434f8cf21e841a746938cf21e841a6841d07ea196c4df869185c61d7c5578b6f28e22c3233cc41d0bab142c3ad8b8487a705dc32584f12fe50d3e20e89be869b107420d8b67089e112c20e841b08a60fd4285875b024e0f4c1a782e30baa4aec5db834d14c62ad421f836d173209ecb778bab2f1a196421187331b3e301a2ead34b0ba90d3e285875b069d0f4e093850b023e113c225841d08360fd417d82fd0eb619e45d68797176e1a949a582e307a62eec55a8b990192257c5da94130e6619646e38bab29265bbca3f8b9304f2126447189348cf31d6c2eacbb7069b026c3cb875d0d4a0f4c04d8ba50ef604cc2d58bbb156a2c5c5d987990dfe0c2c33496c10a4247fc4268969176a21d4472936528260d3433c86770c820c6c9f885d48c07504c39998748a5f17ec0a381b1036a00bc01496f5051e14ba1f4c3e90f4e301a23ecd8908fa36ba285c12f07ef07c41b6434f88362eea17cd0431c3607147ba411f883626ec227844b083a106c22983f5023e26c45c182e30a160fdc1a7899905f226421fbca2d05f227ca1a7c28106221de4119872b07ee217442d887724820d3c9698053009e180a285c3111706014c027875b0a1628bc4ce877904661cac14083f710ba216c43b9241069e4b4c301d5d703a237ba285c3c50a161d7c4c6450b878a1dfc188804f084e0a04285877925aa08cc39583f710ba216c43b891f24820d3c34992d3029e09841bf887f024e202437d973d037a6122285cb83024e26a208fcb8305c6142c08f89948adf420472a81c51f59142e20e89b088eb) (ReplayFast.packedGroup 6 0x2e6c10892df279247e44878917099a23e447096c5125e1e840478117144215444798647273d1546071803711ae1ff42cb80ad0aaa1544498846f04fa005a3d0c5ad0c56120449781570b7d184e2d6827f061a12ec1d3888f11224d943f2923d0b7a184a1e8c64d07a11e36b8389c28edf18ac1b6476d8b5619ac3bb92b88ed716e475e46f98c824abc6b045058e6a5ff2144c2890a0a1be23b3c0cd05e11d8e1b68c8d172a30423acc2c32a02062c312472dae0206da394c5e30aca1792165d29126a20b2a38bc81b14aa05849b483850832234c1eb81f908be55f481a450182ca18ea010c0210a010036010800c8e2300846ae416d804205b2386c0212139168e01085a28df700845d646b5804230a2349c02112b91a2e0108a5c800f00840034679804233ba31ec0212cc50bd601082f48c7700848fe4637804256a22d4c02113a514de01092988a4f008499e449180422822183c02113b5085e0108216851f008499a411f80424c9a044c02124bd01ce01092fe80e30084987406f80424ba2036c02125b5015601092a0806b008401a405380420222028c02122c1013e027960d1a59013e5958f5a804b2ba484a4023839237da010c0210f5e014a010c50b00a216a40108a230eb60144037806d00aa008c027807100e6169c39b934b07025f9408f95810ebe0094867812903f706cc22681b8823f272c506402580a2560424840219446014403680730eb607ec303863f0a4e14e429b85a7170601c4039873726964b2c3dc86f92cd20fd413c875d0d9e1e5c09391e5060e00844e586371475008601080252b02047c161828e8c6f18a451389ab03d21c1411889c0860f09e41fa83bb08920eac4e589c113ea5f8c51d41fb80aa013c0fd838113fd07ee028806d00e6168431c89fe80a30144029c3e11389014602a804f0c7618dc50681fb13ce1cdc32d865d00e2014c037807300da433cba3863d00a226ec4fc89ff136205dc0998f431e8e08dc3a48f3c83f701bc03681fb060d18ee3498678860f2834029863d170601bc036804f00a201c403989cb060e4294867863b0ec21d8ca708a050d1626ea349c995141a014c4dd869307c22872349cb83140a19ac02886ff2f36515cc4e89ff136227ac188842f13f11a2e4c389a729d6280233cca0d07c2272a029c99517062814506868b0cf218f4036805300e208cc88a874921e20c1c3a783028d172834285841b0eb6272a33cc9b1083e3d7231ec99507ea3d7420889b08c6f16044f346278c620db2311c3e72ac91846388976c8c17199497286628c071e4483945ff8a06187c0c792448b0b114cac991370dde16122ebc1b7197206ea2bad29702ca521cb63878f290d15ae1868a9a8acf13e42b342858e320a1437c45678e321be2295c72309d616342ae45258fd206e2279c5ad09e51406a11965109b602eca8595b5141201e225acfcb037a071481486331cfd0056262868f002a1282246c0e528c111ae843988330dd02860508574887b03cc0fd4435a0a638ac0df8ff287a316b43ba830b0bad0e5e7d581bd20fd0ca6088942a862b0434aee42f989865882151c29f0e510a0e19495a6848f265c0d84219863a4f8ca0a4169a46a1782083c12704da57043ae839681d7138cadf40c78a2a164c46a811c816f527440940b38aca500a049c13303f90036151828707be54e430e8719001a1be427492e32b420fd49778175126a080c10c82e32b2a02ec0b48093025603ac28081bb0c7a02cc320866510e2593c2ef841b29e21a8c3b387970d4a0db405b80c7020e2b8c5798aed157e08b63bc8dc2820f07f408340c796f2294c06341fd861621ea083cc2b0ace31ca063c5ad2fe102de5518b35169e51ac58640b385460a1c1ef95390e32003437c80bb2b2a4b8c0b495a125de024c28081bb0a56149c2748633126a080c10c81fd01661edc97785010176610c1ef81bb0c7a18a409583f502ea1434bd4836d016e16b4bf880c7186230cc3e18c2c818f18443f2896d07be031c0648107045a1f2c21e8314845b2d5c6468d971941041e57a86110fca25ec14383df05220e74939872d24c21d340838be9258e2e12083c5ad045a1e94a3e82830fea20bc44b87ff020e0f4408c8bfc845b1f0c18a40b3a5de140405d984307be187407592e32b2a143414890f901661edcbd440b3a14e4264bbe906f1d8e350c263815524b5024e1ef95950546003497182872a721c6437c816925de568449a8219017608b417c80930c7a063c21a841b0cca02ec1ef82a32a724bbc31998430a1a0a441ce96dd180e5b7c12380b31f361ffc18e8437113110d61ef9595054600cc14389350432080cad095390e324bbc319800d0df24b8c0b482f90176024c0c7822d0a5618f41358291086a091c25c98430c6e36f4286848d0cca21c42e1846b0d9e180c5d884b50166496c3fd880b102e15ac2928eb904a63ad2292c525020641d4b0190668ad73d5c1298f528a4b274409a813706ce16ec83644b59a0a34e468c8d3f1a6a356a235d79725125c5c035925b096a22e469c89f108d634ea246c7b707e110d61ef92ef050e24d413592a885f34b8c97780bb07be149cadb81bb1336114caa8847c812706ec0498453010a4c52116c3df054600349718169017607bc0dd863d045a091e977828707be36641f894f10f1908b61ef95950546)))) (q (q (ReplayFast.packedGroup 6 0x13402b8065098a55120acc16506ae335c0ac81c1292e331a0acc5db039e33920abc25304c209646678ce7139e3332033d4db198d0196336866b0b86177466e84c50941017e128825519a216a467340598cda19a4243848922e212f4286953319bd015e02b8ccb029a32f40a98cbb02b20c5202bc2d100ae0ca465e814b031232ea02bc2d100ae33540aa814f19761fa465e4057824e331c02f8cbb029632f40ab8ce1020a016402b80650cde19b41918cb101e6019c49288410fb2025465982a5059a333a033c2d111e2339c03380650cd619a418c432385a2331c02f8cbb02ae33844788ce7020a016402b806700ca19bc336866b0cd2023c3ed892706331aec35c877f06324db202fc2d100be016402b866f0cda06840ce8ce31962023c3f48cbd02a2042c67087d90fee59843fc8cda863309c4b8142d185a233840ab815102ba32ec65e8315862a3352168c33300b2015c032866f0cda19ac1688cbd029632ec1918ccf0472210c0c4831886470b4465e814f19aa052c65d835119ae06240e98cc68633331c08587db011e0c5e0ce8cb0861f062466342d18666016402b80650cde19b4335830f19660b440808111021a331c65d809502aa1f6c66a884306aa08e466742d18666019c032866f0cda19acac1953f0b86337409384a1116e211c11c82d0861f019c032866d0cd603b4a7f95832a7e170c66e8127094222dc42382cd05a3333c1aa8cd5255a055465d42cd8cde19ac11c8333019a00a49a142a586aa550c57842a18af60a840ec81d51b890a866ee81df1e850a5614a841508222bd214acaaf082e2e1a149cce9072909f621781330ca2126c34b423b8b7204da11ac271127508ae2e181330bf63da4749831b1d190836705831f1b5105e620584f10c9605dca2b87530e9a1d54373403f822600d2001c2350456000c3ad83f080072a3c115875b007e000c8a98cae800705e401f829507ae2a3c5ab83cf02f200fc14a823b28ba25ac42a936512d231449af847f0aaa097c35289450456083c3bf85ad000614343ce829321b609f40c781a1034a3fa4be88ecf1a92083408c808f01c202bc3fd88b30fde1af4150899e84fb1c5c13e4293879e16b4338879d254e4da4106829319290a561668bc48527181c95382252ca654e4bd483ea84fb1554171846706c61ac41858745171900fe11d8b57151e1c240bc8c510b5a1e74303827d079e1554a2e86a512d625a44b1885511f24e8413c86e904f600fc3068ab5160a05d4353930115fe2acc5368ae1290e192213ec331045508ee115875b18a218b4650423582f2000c0068bbc84570f8448e83e116ae05e462885ad000619a43ce8607178a32bc0978b05001a1c143168a970aaa09eca2e86a50d5225ac4b48cad13ae239c5638c3d171a521cbb28c6f0df2174a108c3cf151d08366539469171905e60bc8c5082f718b46d0417987c232841f0862d16ae326c65086fd1b41000e628800301230f84650400382f2000c0488b570b5a18ac0bd96c502ea50b2001c003177905ee24088ff11fa1f949b288dd12da527c2e0832128c902461088c168007000c5ab860702f619cc115896301222ffc1f08c1b180a0f143d440918456258c46d88bd000605ec33a8b57041a19cc01d830d02f20a44276823518a216b43158bf5125e1e842df851b01c60c84268823b0fd64cdcaf880ad01225c9211dc3e1147d08ae6288c1111f25e0a00bc0172bf505ee0bd8b57121e08aca4f8c50846b18bc1e2946484572ffc10083e11835080618683c5271105ee5ab817b11f25e0c628417b8c0e2ffc1f08c1b0e0a30146d0417980062d5c334879d046a31442d6822b13c2277c5388b970e12083c18683c304fe0a4c10093a127820a9412f817b04fa02bc08c87fb064e12ec422886f10d605e49b29253109619ecaad847b0fba1fcc1a382d1047508061e1830d041e1c242d6885310aa2424436888b12d619ec19383230b7a1e0ca2e8c190eb6306a0bdc27f07860c3410787090b5a1fbc3ef87fb10820a5408b830f054a214c427890910da222c9298323074e556c3c1817b067a271c16f823b0cf6080423d87d884771a3411d430f84fa02ba14ac27f07860c34107870909764b0c0bd80ae85271acc60b427d8786023c27a8612845731445ab8a8f04560a4a11acb570ce2181c608823528ee0f5c3b7863f151e083c1498c59079e09f2149d671194109f686d822504fa54e211ac23506d909f60ba8762846b2fac5478b572ce257a448c88572c7e2c1c115c75b18ed08461f08ed48007000c60841db8c8e5fe2001cc510422191c5ab855118a207c43ce85ad1736084431593c909da47e407184cd25be243c47c96c5122e238449787a10902172408b808f1232215c2c688df0cd217cc47a88ed11de23dc48288af266e02b4ba181db03aa083c11582a10006212c1878317046a128c237899f0fb108d696f8919113a243c37e92170526111c3ea4003841e4b7c48c8857054217cc47a8905108e23cc487891b0dfa1d449bc82950efa1c7c90b827d0faa0dbc00182350d290a561b38a21018508ae45788730dfa0a549c28319063a485c3be84a3069211bc02587d9045601aa2e4c4810dfa59c43e692672be24e143fd85c914851e360da92ad0f191546628855118211556669945c8aa316b45ab86690f3a13b4240862b0e0e) (q (ReplayFast.packedGroup 6 0x40465d803900ca335417a927919ce333c268804b019a32cc06d80952539019665d8029049a19ac334806519ce09bc0758ccd199e0c7c41b82d3019a32ca032ccbb198e136c1318927101220e444d821519c6333429897b88027019c04b84db00c233540098ccb02c24cc4044824d04d6339c666806519c2098c4938839042a045a032c06700ca50fa009c09700c23354033801307b232ec0868ce10a024e44126826b198e055c666410d812e0184033801303de04341ec95c9037504362f48cd50a620dcc67387972651004e04b806119aa136c032801319c1019607e81650a02022481a824d04d6339c667806519990186138832c8027025c2e1801300c61344673808902720182031c057273d018604b806709863374be2847129aa3394a9681cd25e232ca009c5e9012e136c00985c300ae23d4476933f107e24b4457882d04c6339c044806100c65d740fa4061997607bc04b866d0cd60b34250806101be337410a8cb108e2553466640138b8603f402b815f0d260224029903519aa339c126826b199e33340328ce10f1613440098262812f043466a81150286025c2e18ccb19be338426680e7059b33846658057273e4cfc4014097822a332c04b8cb3059a04440df8cc6859b019c0a34097859a32c404b8a3c859b019c1ec8115028e09d605592f282870454665810d19aa337c0b284dd0286339c96c8cb304ea1e3c30042758bb608f60e68ce482870594073806700ae19bc3368261099e08f4666826b00a6345c07a8cb31962011c01b952f011a0a943ec8101028508f6130806700760a949c883d9198e32ec0abd4cf042904560868cd500ce045467084dd0b5201b41668ce7191209ac6678ccd287e019601d866b0cd2019415294bb116d045607c8161021a335466f8057099a045481a8053199e0934139826b0096339c66682630076242c496806b130a037465895f719650456266816100ce19b433584df09a6339c66e8263124a22bcb5b84a0821b019c0b18271021a0bd4c0b8ce719ba0454665845b07a904560338115022f1fa465d411599be039c336866b022a32c4afc8cb30aa61d0c6974115822a02ac0f7816300ce4c940d8410d81de32cc07c8ccb02c6019c0e58cd7089e049c9ef406782ae333c18c816306a6335c0338cdb021a093412a825119ce334403980f901de09d4665410d821a32ec01c806719b60c640b18157199e012c08b8ce10666015c337866d0cd608e44248841108e22e411e826d05a233441968cdf099a54bc3f68cb101aa0374c0b8cb319ba53142a7849e865b136c07e804085a30c6411e826d066619bc3358157199e08e4420810d197600e40338cdb06a6335c025811719c2015ca5f8cdf09b64cc40208ccb01e209d60e58cb2847b0ccc337866b02ae333c11c88431072019c66d831902c6045c6708669199a1abc148823d099a134466f8ce7011209d4668832d053232c211ec3330cde19ac0ab8ccf047219a418c810d1092242c4238cbb0072019c66d81630096045c67080570fda035417a8ce70f0a1aea086c31902ae333c199866f0cd619a408692ad2a4a0c4c666824f29a1019e18c8157199e019c65d810d05a2093ca928ccc80cf045c67084c906320d4c66b8157199e0ccc02b866f0cd616ec0ac88ab115a211c4088239047a094416b8cd1196603bc9f680668633055c667811719c20ccc337866b19aa094c11c8843114a265c65d831919b60c8e2648158863333540ab8ccf04a60ccc337866b0472210c41c8997197608546668127022e3384424890b04c6339c26f8683120e00cc24942158cde19a418f8214862b09cc03942d1866619bc3358157199e08e442188a51082012c08b8ce100ae19b4334803d09921f7c24385b719c606840d58ccb01be32c2131c66b0cd21e2c13084d10d75055e1ab8cd706aa335408b8ce10666015c335866902ae339c3c5826109a21aec493890b125a2294443837d06f610ac214831319963344956816101f2099465d8053063e33344b082b51962056466d84d309b6337466f804d1309056633686690b76121a0abc15706ae335c1aa8cd5066619bc3348127139e4ab46668cbb063e085441c887f085a1b5208bc11702b2333c0abc35502ae33520acc11704a6093c12a8cd5199a339c3c984e50d01045e1318159066619bc3358117199e08e442088430096265c65d80390cda590466381050fb6023c6589641199632ec01c816500ae5a8c01881b51076336c7e08cdf01ce131c3ef426382b20ccc337866b022e333c11c88491172265c33685c30bb617746728cdd252a129466f854f0ab232cca628d9b03610566199866f0cd6045c6678239109222e433681590b86176c2ee8ce519ba4a542528cdf0a9e15649e28cb282b30ccc337866b022e333c11c88430096265c65d80390cda4f6466381050fb6022c04a95411965045e199835506ae335466b81591996045c21680570cd619a418296a50efe1e3c25e837d19ce28e4441411782b2332c1ab8cd706aa33544cb8cbb00720ccc02b866f0cda19ac2e185dd19ba01341318cdb097e128445888b7115e229444287df00b203542de8ce32eee109c0c781a506ee331c6588117011e1f6a131c16509ba0b34668842904c64d5c67342cd84ca01b2131c03902ca019415288b701aa221402986d504c63332152c5dd19ba) (ReplayFast.packedGroup 6 0x32cc03288ed150e311407840b7807200dc18b8cba80bf02746658cdf002632f402f8cb303a2331c0c78ce300ae062465d85b9016e03de0c58cb080bf004c65e85cb00be3392078c78519aa548c673409d99be13340098cbd01e232ec04e81c919c902760098cbd007202740e28cb300be015ca9b40f199be13340098cbd037a07146638cb3032a18cc6718cd1032232c401b851511b2027202fc05919b6004c65e85c30b9e582466e40598cda19a402f805919c2132419184851976041402c8ce10cd219b402f84c9090e16dc671832319760684075c0dd1995016602f866d0cd203c466f84e101ee332c02c84850a1a54ca02cc0f119be138407b8ccb02de03ec029824d00b232ec26584bf01d6339c66e884302da2d4c41c8cd5042a333207bc0f101ba337a078c66d0cd2017c26384850a2632c402c8cbb22e216f467180f1034a332a078c66d0cd2017c26384850a2632c402c8cbb22e216f46718013197a06640de8cc680b3017c01e866d0cd203c467384cb090a016466580f719aa04140098cbd0092015c33586690e22334412f80e500d6242c3a286b881ef0164665866d0cd2017c0788ce7099612140b5803d002632f43358261023e334407b8cdf09c203f431d903504d6333c666878711121aec485884880b319a4336805f01e2339c2658485033a32c428b805881e305ac02f803d0cda19a427280f1090a143408a8cdf0112334408b8cd5023e54cc665411f802632f402480570919045e08a8cdf0f2a4e9a08ac6690cda017c07880f70909041666f80f78a26143c65881ab19c503c60b5866f0cd201a426384bf19be33740448cd101ba332c07580fb10862d4c41c8ccd04260a6418b40dd802632f40de81c50392331c659894319c9017e01e8013197a22ac451884700be332c06e84bd00d2132426384cb097e338466f8ce719ba041465d80f701e204360e28cb2820b004c65e80490cde19b408187d9038a022ca798cb281ef004c65e866f0cd605ac29b95bf19aa20d466740dd80be332c456803d013b004c65e804900ae06f40e281c7198e32cc66b863319a20394035825d04a2097c12b8cd5199e339c666820306a24fea033c013037a32f202fc8a3007a019c02f8ce10b76019465d405f9156211c07588a70ff622b4451803d002632f402480570cde19b404e8cdf01ba035407c80ed01e601ac6688cb31962017c12e82572b5e02346678cd5199a0a443ec8283020632ea06ec09d19be05bc455884701d6228c457803d0cda19ac06e8cdd093e153c2a994a31965037645688ab002632f402480570cd619a426b8009049a01ac06e80e91966334496c9035023e09ac6738ccf19aa52ec666409d82de22ac42380eb114622bc4968013197a19ac33480fb09c2014c30296a5049a1dfc2e186bb0afe339c66e816d2b7e0272075c013197a19ac26484c7099612fc6708cdf19ce33740b780fb01d605b404ecb53199e33544448ccc80cf22b44088013197a019c09b8cba80cf228c01e8065802632f4024866f0cda06740c48cb1198e023c08587d880b30684671401380ce045c03380650652331c082801319b6015c33594a50b860164458857f19ba177467085bb2a2e0c8a02cc06700ca0ca466381050026336c01e866f0cda22941918ce10bba016466e85bd009a338c3ed8097811e069465840659996019c0328ce12c36269466381c319c9019603387e91976004c66d8057099216ec0ac88a5115a23bc40885ed013a170c2fd8cc68027019c3f4806519be004c668866b0cd203dc0b0942b012e243441e810d19ce097c26787470d7104360178cbb022a3354093825d042a241c666409780ce03dca15802f02c2025c66387e9197620340868ce7022a335409389072b8e333208ac1270c050436479806701ee52942e187e9197600e40098cd100ca337c074805704be0a946708785150d03de0098cd100ae332c07b882f058903de0328cdf00ce19b445a80f7287e26942e185dd19ca4a5466e40f7916a019c3f48cbb199600e40328cdf0026334402b866d0cd6338426680f719ba050c25096bb19a903de0328cdf19c2133446b809700ce1fa40098cd101ee170ca01854f12a903de6708cbb198e588c67196a10a7a06c204bc0670fd232ec01c801319a2019466f80e900ae0ca49f5961b0bf6332c66a8ce10b860974266806311ea23cc41f892d13924bec10a826319ba012c6668ce7199e080caa3406580ce0194670809719960ca426d93430fd200c4368848f0a6206e204bc06519c2019c0f7961b26861fa401886d10361019626d801319a2015c04b8ccb00ca043407b816319aa04540a18cf119b9050e072804d0986518208ac01319a2136c04b8065021a03dc0b18cd504ba332c0728057028632cc0ab8cdd009a04542e386ab19c9055e0a18cb3012e019c3f4982329e5050e658801319a2136c04b8065021a03dc0b18cd504ba332c03387e901ca015c0238275028e170c08a8cdd08e2535c11e41158cda19ac261839a81ef019c3f48053264a03dc0d8410d807200dc65d8cb102be03dc0294065849a020c03f80971996136c0098cd100ce19bc3369325027e1fa46638029020232ec032803919aa0bd493c8ce7199e134402580cd278632cc04a87d8812f136c0098cd100ce015c337866d02c24cc419480fb049a331ca1587e90052))) (q (ReplayFast.packedGroup 6 0x14c85c911d0d8e088a02dc0ed066603e402d93b7254649bc01580cd020b114c98b826508b203e422d97bd189a07dc2d180530f2e17dc26b84a90d3a199c00d818b0541016e078812700da0c740aa80ed01f2114c21382e3020a0cfc0799415101a203c3fe888506fe26b412690b902124b3c42d924112560c0c14882b500b63552084c71d0e5e1c943dc8b62820b0c443cf831d02aa33047bc8253068203dc7db878706fe21fc4048b8902364b4c084925681ef094c18e81550b523ec43c4837f10fe202441c8b891e86564c6e280f71eda292c0c58d2081ef09cc6998291056a348406b94dc81e71e1c3c4911d0b52445a078c06d01e20f840798127063a2a8a079c0ed0666116422d8453024e2a8c063826b276e3214a15802f04461d7407540f187c22ad4076845b08a611648bd812715460f1457940ed88a611640678415082250cc57a40ebb0962bba058c333016223a2067c40701e101b60798453066601b4194845928560ecc01480eb08b6033ca4280f906723aac1cf80cd01da2ad2079c453066601b419484590766116c07580cf290a3a9c1cf80f188222ad2076c33905ae369a075c45b08a63bd40678edf04a603ac22c948500da0ccc097845306521164a1583b3005e52942e1845b024e3bd40758161084e03b478b879702ba28a40448f15150e23dc063881481db1d6c07c86fb05f610fa06ec5a30f2e177435040cf866601b4a15802f254501b6199845b08a6033c09393b700da116406e9771080e03b47498e8d06360ec458b40ed8676074c0ee8eab2b26369a036c26508b203e422d8453084e3bd474b814f276e031c768825901d60dfc0978883110e243447b806d1e2e1e5ca0081f724c63c4a036c06d02de18ec2d484dd097a3c5478e94d90e861afa075c7870f123c742d48f1681bb3bcc781833b1d29033e1a280cf1dbe0cfc74b40cf86760ce4747409d98720272063cb13293502de3638796816702ec16189b72ef2136c038409f951e1f0c546409da23230e47d9833f2311025e27295be811f57e40d8406786aa099cabf89cc80cb56f401788a080c7119c1f8405f8222273202cc35f29dd015e27096a48027017c0338cbb013e338403180dd1996016467185b9002632c40c5809d198d004e04f8ce100ce32ec02c8ce30b72017c06e8ccb01f6018c0098cbd0206019402480570cde19b4335823b002e201c045808d115e32cca798097019d016602f805919b6136c06e8ccb0a6203ec2d0854f013e33840318013197a019c65d810300ca0124337866d0cd6069465880b319ba129445887db011e063c66340b380be15940638ce4813f03ac02f80b3196602dc66e809f1962004c65e80671976040c03280490cde19b4335854f0ada33942e884a511621f6c04782bb198d02ce05b8cdd013e32c40098cbd00ce32ec081806500be016466d80490cde19b4335808d0fc21f6c42388b101d6153c25280b3093e03740998ce700d2332c11c816f01f6151466740eb80be037407540b7802632f402f805919b611c49fc8ce5016e016466d847100be4fe467280c7002632f40ea8d9b198d03ae0b88cca818f004c65e805f0ad202de0ef8cb2816719b433584c5093d027e02f80592b92336a033c05f01d60c3c02f8013197a07540e88ce50d5632ca031c5c300be016466d801300c632f2032c05f007200dc65d8cb1033a03aa031c5cb0b9e33940598cdc80bf019c03280631996017c66f8059002632f43a686dd0ea6071c0e4863319a2027c3a484450a160db405b877f0b7e20c446d890512e21ecc3eb40b780c6332c02b82c4813f019c032863319a2017c670809f016e2fbc65d40b780c6332c6588cdf0a2a039c02c8cdb002632f402b84451b0620ac41793371012235c59c8b2313a22f041488ccd0626558c673409f80ca019c04f967a80cf004c65e8063021a332a032ccc700c6019c665406380b2336c02f8ce109ba337c0098cbd0092015c337866d02de018c663810b00ca32c401b80e3011e1f6c3ec87f7016e32cc0768053049a1fac26096972f76337205bc01303a232f2032c065033a32ea04ec013197a012402b866f021600e43368017012a32cc08e8807115e022c33581d519ca5efc24580978a9e129466e406580b2336c02f8ce1034a338c031806529965dcc3b086252689019601c805919b6017c67081a519c6137431b824d01e6018c663816f19be004c65e804900ae19ac334852d00ca025cb528605249e17643bf875b275e50442d195a52a9635ac6738cd105ce1fc204bc013197a0754672406581e6004c65e804900ae19bc08580390cda005c04a8cb301160332031c05919b6017c67084dd00c6170cb524063831e338c0318013197a33940ef95931965018e02c8cdb00be338426e8cdf0cda19acb52818b0bb232c466e80e30a2a130415784a1196622bc2f888d12ce9017e0098cbd013a332c02f810302160c3c65d405f813a332c05b8cdf099a004c65e80490cde19b402f8097198e0194659806311da1f6404680f680cb337c04e8ccb00be025c66380651976015c0c585f11962153c063818f19c5031e07184cd0b72031a04bc065197602dc2668013197a074c0e88cd71966025cb118ce2812f13340098cbd0092015c337866d09ee335462288ed012e1f62032c0b7099a016466d8013197a015c0c48cc703a2) (q (ReplayFast.packedGroup 6 0xcc6a1593e908cd0cb6542800315050c8e08795dc8633361c0284317a82202ec77442d182960b42187ce9f038a36c217ac27b0a5d0b9e1378052832b065400342d7851a00d2168c04900722f1a166c5ad0a410b1698192cc857710dc21942a58b720db2151c03128550a86a098c9685073aa47fc85bb1fe909d671487491c99099ead08d30847b32448688321230508ee7768ee105a636c2031d3e50316018a11ccfcd225e0cfc8d24063850e08f4031823b04725a2c0c783b684af00ccae0423984ae018c2eb8287058617ac11d826700c605bc12b92a7226e08e40fc854c84cf11441d842398476042c2f5806304c207e41438fed2d0608e41db85852f523084bb98ba9181509860c296d0847708e453783f080c708e41438a6f00c60ec411d845107e108ee14385eb0586018c1db8fed14de06144c0934080c7505c11d823914de018a11dc23b04720a1c7f68a6f076e0fc446982570b0a0ca40c485e3030a063cbd493450c9e098c40e423b847a09843cb82871fda08ec1d884510e2908ee130823d0f2e08e414383b1076e5bac11d85e3000d08ee14383b71fda29bc11d426184720a1c7f68a6f0dde44dc2f582c304de138c36782610b3e5524258800704760eda131cf35063a4692130c4e32a65095e3af823d847229bc626423b830a18fa11cd1370f6d08d619487e9037508beb6f8ea11b3a07246c64217a43e2fdc7e292131ae23caa10ac4cd0185084e68f8d770b9e35ea102cfa50e923e0a0fac93f0e95077637f817883b32d34a4b81b083ab1a8cb15869e83a73fec3a49022804f09fc01341ada9be2a8a0b6c669061a1e7c2d5884b0401036e0b680db090505b671480e119f105763958233271a21ec49181d12abd05663cf8a1282af1be4bd4401584aa00520a1c4f90a6504de11b898e823f052c23a411d8066141208dc44f0469045e00b9314822b085c006410d8aea55da085c45f002e1182084c4f90a85041627d896681f31bec65b40f7a0c63d6419f904481e305f421240ed830200d2075c1b12af606ea063cca90006320a00bc127002e116422d845303de0b8c0769317018e03c4b1c974701ee1cdc1f080eb01f22bdcbcf81052f3630c463c881f17750416082896f185a2d4463a83c511d504166408bc3103e30ea07cc0c708a6005c078845b04ca0d6207bc453002e031c078845b06b503c61f089be818f03b400b845908b6114ca1980c701e20d6c07940f1818e03b422984592866005c07880f39a8a2aba078c12708b603b4956845301e6031c98b875d01e21ee439b86f508b250cc1ac91eb04ca5ef449a806d162a2af4ab840f388b6114c07693170eba03c43dc87370dea1d6c3bf8127002e116407c8427161a0d641ad87c723d60994bde92ad15ee00cc00d893500da5e7c37d8495034a4d141b88130818f116c22980ed262e1d7407887b90e6e1bd43ad8127002e11640638b0d06b20d6c8f582652f7a2bdc00d893500da5e7c0d2934506e247a2063c0ed08b6114c3ae8459024e031c3dc873728661d6c00b92bb170226245c28aaf16ce01dc3d38d1481e305bcbea40ed824e005c22c845b08a60de43ad881d013a03b4063c35906b64ab405880c681db0de43ad8717035a03b45de840b1f1903b63e1889e81631d74953409d97be2e0202dcb6908162ac200bc05b002e1164229818907660f84229845b002e0ccc3f481a102ce02c404e812701d902c6229845b002e0ccc3f4820508b203c464280b10f4e059c1718c4d087e0bec038806d19422eec5798c991efa1dd4140874305c20d3405a84a9192503c6102801702ce03b619992a3005e04a202dc12708a6116c00b81a106661fa40c4923f00b6027422c961f08a64c5c19980170fd2116422d8c850f4e0b8c0678af3192632645dd8b5505024e0c4f4836b0b62322a036c0890c761e5a02dc453262e0ccc937401781e2114c22c8333002e016cad0845b024e03b4036842707660ec43a7818b2ee2534c642812f01e6359c7c990cd054643f2079cc850f0e03cc19f80f71f6d03c6229845b08b2005c3ad833300b6568409380ed07660ec43a7977129a63214063818f013a1e9c5aa405b86520eca00bc3e101e203b4199845b08a6005c02d931724de43f41198bb508a64c5c22d845922f6324c1e28127169d016e076845b08a6005c078833300b649bc87e8233191e025664a87c31925016e07680170666116c229845922f6313409381f7087e116c07c85a30f2e0bec03880090df612a43509559294a528c082401781e203b4036833308b2116c229842705c6016c093810906225574447888d10be005c04a8229276e4b3c063872f16ad025619980f9190a441c0b08329294a50ac1a090070b8600a408080cd1c9202548d785db03b246ca04accd900261e24a148e892bd6435425e826b00a5005e66c801302aa00e4199931724de3214883816106525294a15804b068208bc803966b0f7600a408097bf0bb627ec4a68e49235e46ac2d9809508da005a084c33302124c5c93794311769042619980f9162e031c13593b7190a441c0b094a5046631345da86fb0b461e5a02dc06d00b6049c18e8b1680b703c4093831100da0c740aa80ed066603e4229842700b604ac0b0942b005e0404951811b101e2214084812f189a1e1c43d8d630f7104260aa877f06fe26b4126825304c2) (ReplayFast.packedGroup 6 0x67e5c887d10915059e63a864b1859058e7e292751f7901ae92a9777060a067c03587930215054e6b08060829b2db431885d480a30144085406b833e01aa06acc750c863182035d7772752059c00b819d0342062406a92fd247e3584331806a8237027c54440d581aa107408d809b1702026c5db84c918ea0b74630411b81aa107404d8b812f3a5a949ff8127289e03966168c8f15de10bc63040d5884a06240d0819d002e059cb0a86211ac24ea4035c5fd00c3138427282ad17523084605405f8716042a011c1df0045017618597e8808312bc2f2403d82d618ea00ac75d024e00f43cb877f255a0db400a804102b6170c06a805d0bbe019c89191311dc243d402684c304be2a2a02ec15b0b861784a9583452d02134422285f3267e20b49ad401586da049c956879702c61d7401e815b0b861dfc02e827100be03f40308053068a12f426a85f300d623d4476884700290176025815b01aa03942228251023600e401d805d1e6e3b5c2f9874504da089c98d88f48237030cbb384c3068a54ac90d40e5809645dc77684d104aa2a2a06ac0e51e9e0ae4b4085352f1101061b6803d02b61dfc2e1879704e2017c07e8041097a17cc47a884709aa019c4768061024e4ab41a2806b002a0f84770406b9e4a16ec8fd405f8f2e049c08d92ad0eba0db402f85df2a56307c0e7842a80bf170c01e853f02b64e7c47a884711ee23cc476836d0f2e049c08d92ad0eba019c350805f01aa039c9129213002a449202fc8d70a7e056c02f91232262449477083910e8616ec85d859922421434103405f8096017c0358039140626d479b405f84aa47dc0e581c11d0a18cc8164015845222bc3cb82710b86126400a85e50d420ccc1818d9f169500f63ae81270f2e1dfc91590ab007a4824a9585e5242a4ab402684c51e62019c01c815322561a84347805f22e6046c25a91ef08622f8a02fc0e50e8a0c8a01ed0ab24561d7409387970efe11e40a68fcb132e3cc40a984e722e611143a2803d009a012c90a912b0bbe017c91481c3205100f607284cb007a174c2ee44e78f2e058c8558127023609c48f785290382073c68b80ef205248a44a184e6896b1e5c4a7845527d606d20a6c1270eba48ac85587970efe04ac0a684b522e505360a68049099600f42e980e5088a1d142eec7cf2bb2439c148958a8ba7096c12a90e7254e44aa2e8c0b51859172e6438a890d6213221cbc5f5072e40422e4c1cf0691045e08b875887831cac3bc967885370f0414d43e18b7644821aac3e106a902561f0809485770f8415d409f87c2027a075c3e101d502761f0809c80b70f8402d45c787c220722e0c3e130d10fa61f083e88b7f0f8435645b387c23b620c1c3e1030516c61f08d4c8b530f8433f45a187c224522c2c3e1217d0ef61f083bc816b0f8405a457f87c23e322bdc3e11c6d15d61f08d6a8ad30f845ef456587c255ea2aec3e12d61156e1f092bc8ab30f849d7455187c22ee22a6c3e11715150e1f093448a7b0f84aa5453787c24e72299c3e1152914b61f08ca28a4b0f849d1451387c22c3a282c3e114ad14061f08c8a89f70f845b444f587c22dea277c3e116ed134e1f08ac289930f8464c44c787c22fa225fc3e118f112ee1f08a1a89530f8450b44a587c22c6a251c3e118fd12861f08b60893f0f845aa449387c2324a247c3e1156112361f08b7089170f845dd448987c23192243c3e1181d12161f08c3089070f84579447f87c230d223dc3e115a111d61f08c6c88df0f8461d446d87c22c0a234c3e1184d11861f08c8088bf0f8465543f387c20fca22dc3e10c7d11661f08a8088a70f8453e444787c22a3221fc3e10e3510de1f08c7c88670f8462a442d87c230c461687d1179d10ae215842d23be16e4788442d8b7616dc78c442b974647ba214d2f907710ffe1f086ca82a305447d3814b1e1105460a8865e877f14741b6432384be5f4a14fd4c5257644da14dc3e1151a0efc5f4423d847a2b7a0dbc1b7064606ea14cc4f128ba25ac4b184ef07fd031e1f0875d018d0a5e14c829b1ab20a5c6a5429b853e0a6c8604299a1aa450414c8d7287e30f8421f413f86ae04fa1ecc66907b10fae0018b5a87b31decac343d588d24f121e9ce3f1c1e0c6c72543c38b56056216bca1505ae0ee21d9d7b70ab90e7e0ba8624864f0c9c58e439b97021d7cbce85d5155e2dbc5868b67019235143288af9111e217c46597a10a56296c1a98b6c864f083c384827f07860c34447888d26ca2154436923d27424f04a448327099609744e341db8f3a076a008c4df00210dee5e496fb23250dde353894a86930d2476290950b723afa1b7c7730b564fd21b5c1bf1ff90d566408bf11786315458184f318750d4e1f3802085ff05dc17f434da3961d248a641d584fe40943a9924c810705140a38083006200bc12181d485bb1dec3cc81da843b087444788ff07a5087614082dc8437520400d40b38e3202ec1f381b7037207dc08b81f90166188c377854b09b6014c10d821d0ab604a211ac2350a490d2676285b70b7a3b0a1a2cbd1068a482c2de8f32868b16e41a2434780e25bd21a2c5b71e4503ee27180fb00a5076e18884070b5e518c0ed85af2f290cf63928723153d0b1e0e581c11bad0b1615582bd09c6169c163928305890cee0c793e6867340f47e381c50c6639ea0cac1930329))))) (q (q (q (ReplayFast.packedGroup 6 0x20a402580e10fd64efc4048335068216d44a68821015e02340f240af9a3e0384025800b0fde1fec057850d2d060d3a024c0970efe01840c7816f031605d4226806b002e109c2198163009244cc7798d2b21f6038412880e500d610cc77985bd2d4a13748be404982de10cc213801700d611340c5818f00c21dfc04b816327b220a402490ef275a3b94129837d10fe202408f969f22850126035844d27b2025c414816f0866109c00b818b031e01843bf816304ba01241be833f1dba354c070824301cb0394a0d424380d63b742de96a509ba4422024c16f0866109c00b806b089a062c0c780610efe025c0b1887f10120124686811f2d3e35d2024c883009205bc072940c82c70124389910f22963c2c6be9183067e052c07093bf01cb12f42fe409780d607e43bf806127b2063c0c5803f002e109c219809701ca058c0a7822b04323bb47708d130f824fb46d8422b84a6097487a4163a20635b489d87c127da390a072c7a701ca0d7421240e5884e026c2a6813308e9025e03093d9031607e400b84270866025c7ba8f811a3a1f049f68dc0812f01ac0fc812700c24f640c58017084e025c7488e8f1a061f049f68d9c812f0c749ec818f0316005c02b96a509ca137415683091662100c0b1406183f205bc04b818f031600fc00b959301ca1074121822b2d4a198c6b08060848700fc0fc816f012e039420e8378845701ac093841d06664f640c7816f031600fc22681f9002e10cc3ae82a124da5a948f68727001212f426e82ad1a0e0d0c6e4822b1bf2346c1848f2f01c2052c168941b0fde2c542de87fb10260f4a115c2c318160fc41bd885101b630341a740e5884a090c01998332f3a59ccbba926d049100fe22681f900d6005c21981270836106413080e5276e090c0159539019a062c0c7803f04fa08aa030c4dd00c108ae9db8d4f0a0a21f452d850504c608ac3d38452848749b412140e5889a07e407293ed2cbe0332072c44d0832106c130803f024e02742e3830b24da07e400b816f00a6002429384e509c21a8461080e4807f1064a52841b089a01ac3318667030a502c28196a5034a54e49cb80a9007d098632082611ac111b63318d611841118663387c3091110ce3c9843288bf2b7457d8acf0eda2b5a219c305024e117c21981f9086a0e34952445f88660e1428544358df64db2219c1270f262682217c741229510b6c3096be8853144472991cb238a154c56744039366145c2878d2485370f2c213829b09150ec604e81e90afe1d2434880b486872c442e3431ba7322e9c2ab42e78f2e119c36286c303ee07e40294269883a0e14134846485ab1964bfb84232826367a15dc18508510a8627085a7249617f214ac7972b6602dc173428b85160a1ca6980170dea1bc49788563067e0a5418d85c6852b3cec7a881bf1b7502e6b9882d51a01029e053819b0171029e05385e3038f1d7c95640a786da029c0b481c6845b42243b5908a817302e4085838f070a4c942f140b98f761f22053c36d0686029c05c82950b1208b45848ef702160aec60f422d8ebe0db41c283bd0bc60ec437b875d26d608b214ac7bb052902e6053836d06861eecac6842d080606ec08580b9071e0e149928318814f0db41a187bb05425634216819708060f5ca778385129e178423283830222061c09d80a701125c12201c36d0b66100c63d862d012110b60b48c1e85430db41a182a12162307c9b5956b1de21b1c00a42a18f76150c9ea88fb15ea102c5de422d8c3e265c2a18c1f038f172421541c18eba049c11683d7002e112c1f384550f761e5c584836d0d4a07049f097d70a064c1c060819b0326171c21588fb054107061b6845b0a8604348588c1f23ea071c956819303823d32086cd612f5204342f084a7277508b63e492cb0f6e08b43798a9327c210b41b68bdb179a231455f42a1951e32345338bbc84db0a843cb422d885e1eec3db86f327c20fd4a0992cb0eba049c1368435083e2e04166836d16a2323c1168c74859b2e04093846d0372118422f84a1086600643ce82cc886b109c1aac3550647321c5778c2d18ea0c8c5db426d884e1edc37993e125960db4136842d0fa210c624584bf09e6120a136c001085e109c3dd9413083e48c41ef83012f0243dc3e8849304da1752217c7b70de64f849658167084e10b432587d1097d0f2e1e587d107c3049c5a843db836214e40da43c3830a116a1c8c0172fd90e2e00b8d4686b716ac3b9865327e90d6633483c2803b153cbe4893727ba528c00e43238e0a05e2181c38502150b9681c8f6d038a383215cc79709c64c0a134c385129e0d6c1ac826915ed086e10d913684cf0f7c1ed943504cd0a76b40836c84fb0f7c16141cb839658e41eb85a88397107ca458717060209f4b1c9449053a1eec0c9818d02fa0614b2782b9039614a42d9853d0af60b945ce905a83970c043a0836d03965b6c82e42c7adc23ada0ebc435058e3f4c21a82c703ae37c20e5c1cb1dce16cc20085748573107c9f6825f00fa4fba0e5d155039638d213ec41f0f76107ca458717060209f4b35825f2c720a74146c18d0e821e0213ec41f053a1ee40c297e084e32d741138b42837309c423a40bda85a0edc0dc828d017909c65c0846d08de089c22f426d8466120a12fd41927ba0ee212ac805025d089e119872b04f9070e09991ff2d95) (q (ReplayFast.packedGroup 6 0x7a415d4015afca003e3dc87370f76190498b979f01e6003c00a8bb50cd602bc5db8b991756067c3af8383162e2d9c1b695cb0dbd005600a979f0b861ee439b931718ea03945778be50992323c6168a0707960e4c0f640e5af3e005463a800f0f721cdc98b838317022bbc6478443185900563af801480af1f442414015af3e1ee439b8015093e2a8c59a81dd168d00561b6800f01e65e7c3dc8737262e0c3402b82810816005403386ff078a5d040bd80e50ab100561c18014820b124ca2f85d4802b102c00a405789062b8c37f817b06d9003e079979f024e015c05786ff06da003c55a8ae302f62a8a007c057015e1f443ae8127001e5e7c0798525262e04145da8b91162e2fec5d986a7060631745b341058f721cdcbcf80f3024e02bc02b86ff06da03640079317081605e400a8c73168e0c0c072c51916f103666128b9902f62cd2057c0572f3e1ee439b8483015e019e0338484815f03cc24540678816087425f405789921ee439b979f01e6015a007c0f32f3e1ee439b800f00ce1d741aa4067801e03ccbcf87b90e6e02bc1b68015833e005455f8bcf043a2f6a00ac7d108621212007c7bb0bbe176c0e380f30b861ee439b877f084e01243af83e7002a18a40d3819b035e260c232838527d2019c1c68791005e00a410f80d31a2203640728e21001e075c29d8d950e8a33d406140d9802a01240d38465070a1d74079979f0f721cdc98b8d4106460b3200ac3e70ebe012421383bb0f76176c0e380f32f3e1ee439b93170efe00540d1845702c207e43cb829513de1d744338b090a8604c4ab880d9157a327a00ac7bb0bbe176c0e380f30f721cdc98b846506c60e149f493eb0f2200a40d980d306da5cb400780e5085608b4ae480150b723cb2079c1cb01e61ee437a93171b3e0ee2079d4330f721cdc37a83d707be0c041dc825f051903a6abc83a8815f02bc3e48abf0822102c5b581cb1721039606780f281ab02bc20b8abf081e105c20a80c10f5e060a060c7af013a1c5c02c40af815e1f442008aee815f1004241409f8fa22ada046d6d1089a5642026c4650093013402483d7177a5f9c026804907ae2ef4026808d07ca0f9c02485c70776024464d809f15ea2be4447885513ee1d74646408d809a0de2024c04907ae0162024c04d009219041dd80af0efe0232057c0c1009a0b8c1dd80d5025e02bc13f8375111e21549d080e18eba140206ac0c107ce111a060c0c10f860f9c54440c184fe013417183bb0f8604bc1f285c706ea223c42a93a1010d02be1f285c6814f1f0c505812f05625b2404bc775064e021a046c76907ca2dfc1588182810f1d74643404f80321e5a026c3f708964c5c22a812f0f721cdc09b804d0032000415f8c6115de323c6168227093603245c08e590e2e102c5db404da62e36043cb404988961eec5be804d08aa112c00b808705e60de41f383e50326066c2e3804f04ca55a4ad3806d1f3608bc0828afd063e01240e681c91b75013e00b844b08aa01345be808707ae0bcc1af809d29de013c43081cd039218cc6e240878282525c06080ef29fd01865de80599176122a026c4550896005c02c8061009a021c179815f027604e41bc81690f2e1784973875d06da04342578db305ae53ba043c04d002e112c03080c101de11541bc806baa2603e2030c44b002e0de400c80a680b30de400c97db0381012600b845508960f941eb80490182065c535822f02423e6c0ff846b063e145458b8b2f081e13fc3de8b568093115422583e507ae0f9c030956900b20122030c0ef0f7e0342026c01906f1004e0b780130bf9012634485c68027004c2198049031a042a025c5730825012600984330216005c26e803f0026069c0d1968d0f62054a01fc01308661eec08581a7031a5a32009c1f900d6005c21985e9089a00fc0058305024e00e404d841d294a2e04025804d0f6a5a9404384bd09ca138426e84d727fe0124c2f875d18d23dec009850d283a21c4330854f13da160c2b395f90da6343c0578b11162a03a4995812d06d23da47494013883a2e0463483f500c207ecafc80132f3a150c04b808d015f2cf45a484a114ca2c6204bcab515ba2b5c9b18ae6811b528411d831d1c86440c169913a80272e04a27866103722edc3128799137213a422f8c2d0e6209c41e2801307dd01865c0944f0c52116c32d81b90f3226e422f8bb700ee09c459b404d809600e404d841d294a049c01f816f28264b2c3db82bf037201342fe40578eba0c8a026d4a302e210745c0844d002e10cc04384dd009210b41a584292ae20f141b8404b8072026c005864125961edcb5380d48073002c02580391ac24914209404b83f20c14093800b007e11341fa80170cc6199c93680572d4a17bc27287b1034a023467b83f10eba33fc161960f044500e6030806b03f2049c01f844d002e109c219816f230a3bfc89e803924da014c00484bd09ca13848cb8c2107da46742e383f1009a012c074829102324c82030d6a500d6049c005803f089a0fd400b84e509c201840468cf71e5e0c742e3408d8f6218a4630804b0b8e326c5db82db099101862368c610b8e326c5db82ff18e9012e1fc8c56809310749ff824880170c1403093d9031e062c0ba844d07ea07e40358017084e10cc0f7877f012e004c38980491f063e447d48f771d2a347c65f800b2e42) (ReplayFast.packedGroup 6 0x171cafc80f500121dfc225844f002e109c3cb82730036010c042814902be027c5af8a7300ca0664003803d0b86572458a927f00d713349994065836a54745af8b1514e649fc2668059041a011c0df8c9d1fd101663e290008087005c227844b046e002407a95f90f2e09cc00d85c70efe109c0368053062a12f405b803d03562ca455c8bbf16be2c5493f8d831056202453993330b8605140a0835702022d64aba80432196093c87d4043993a3acc767403d86da4ab428e401b8f2e02e40c8819902e633cc0034009846e112c22781190012006c15a82bd001a171c14383b72f1649940c885430479006e08c844f002e112c11b8009003600f414383b70f2e106430e800d2f16198c332875d078603ac09495bb046a33ea01ec1190012112c00d8419046e005c14383b7001a5e2c01e87e90bc6065201ec45b0375006e08c80090896005c30e800d0bae5aac1e194508013046417e82fb046e112c2278017084a171c01e801b0df6016403580090cce010c5a680e906ba5d940324009afae023c066800903b202bc063406b846e046401e801b05f60bf437d875d089e171c2258017056a57e405d968300d6023c004858102724ab4057d71305e101ae15582bd046e013432086670a0634240964059846e01342e3844b089e005c27280af00e2023c32086670a06010c15e82ab233e342438e836d01ce01641b783c50cd6124a021c5d70c7203aa00dc03d046e046421282fd0896113c00b894f0eba006c08f93bb2b76136403585e50cae4ab4021802101d5010e08f82b50085047e0a985a280870aac3ae93bb2b76136403585e50cae0d5c09e873904120c1c8cf401b846e0464212875d129e00f42e382fd05f6112c2278017009a001c31c83730246021426c86c3026e006c0d58b1501ce0ffc329850302ad006e0ec801b2e120d740219611005e160c0948667023d04de15a89cf026d055e026812d03b2006c1ae96110b0504b68cf871d06da039c02c836f078a14b2091c237023210944a7803d0896005c003863906e601343ae85c705fa113c03893bb025a199c2b286170e6a467c39a864101d6091c091835d0452090434d870d017e039c02c8773078a255c24140e7977a0f1404840ad9b06039c1b6882b105e4cdc46b80ad1326165c2c9857f0e760b6442e885f121225e496f81e7191904b600386392ac20dcc2e397d7019a0db409695670d320d74ad58a1124a24ab409cc3ff162904b62c085d108260ffc5a2832b02be0ce201ec2370232109417e82fb0896113c00b803d025a253c3ae8139010a56ec0a98663000e116c38c80bb02ae058cb5e85472a765c24a3c95a282c700b4b7e80cd048e0bc20abd52b2526151a0a9c0850aae12c418d41398b46498c18a81390bca1c3c956813d2f82116c2e087190176151a09cc00708b61c6405d82cb026f07641ae412d846e171c08c842505fa0bec225844f002e1bec331808f00e20024272812d255a04a4b8980290ecd04b6063949703b206d405d845a818f0d7408f96110482501c95d408f82ca05ac08f8633011d00f611b85c702320bf417d844b089e005c036942f018e059437d803d0cc60f6c319811f9f360c7411740c782320bec227806d285e1c6411b84250dca162c2e382fd0896005c171894f05721d7435282c502ae1cd4144872d0c52047c06383c51779047e02c83c509921c842bf84bf0a020cbc37e81f482330fc408f8119046e0e74096879b0b8e030429b877509060db425f923b0b5a25dcb6080e0825b112c08c8131025a111a098d409030a07a4b68412d846e15fc13d8b010832047c08c82370896113c1fa82e30baa06143ba82e12da21214320924718a6051414583b6823f046411b8090823308dc08c8211046e171a08cc7c30b8e0f3c544410db06628a2079c357276d03a60b5800881cb03942bb8ac081cb0a9c15b925124fa15c433240af89ca05ac038409f84d64dfa026c46118c100fe0779514803b013408540158d4e1402007c03f002a003c98b809f003a318456d8c5f01361f445ec875f167e14640728b74813f00fc00a800f0f721cdc98b8acd185a30ac04d87d1179e1d7c59a851901ca2dba00ec015262e03cc5768281007e1ee4007809f015e1d7c6b183c5061a026c3cf87bb0c8200742058949111e223442f88cb28aa158417185cd0b8a173c13480e919822532079c0af0ebe00543cf80f315460c341b683770eba2baa079c00f013e02bc04d8015073a003c98b97e5044e03941cd40af813e005498b8aef191e19ac3bb840b044e2e04181812707762d44526836c813f00fc3bf93170f7600540578be507960e7404f8c8f09361ee4577871d0c82049c0648b51061a2be41f1888f111a2244175844508820bb446589212ec620940f583250abe60e44ad40af8c821f4455f8be30936102c12a8af9111e217c4658560807f00543cf839d001e4c5c01f84830912131c24993b90ebe127c1de830d12922234bb0836c807f003c98b803f001e1ee439b93170baa03cc2414015802a003c3dc8737262e120c05780f3891212141138492815f005424581cb0ba900fe1818385009209a401f8464802b003c3dc8737262e00540578ab5176a2e945db8b990136067c1138b6701cb0c0c0248268815f33ac05787d1001e1ee439b9317179e2afc5f18bd9044e072c5b540af8f76))) (q (ReplayFast.packedGroup 6 0xf82035c4c915322a245529741118e1b641d983ac80d31074007406580b2012c5778009007a2edc010850b09922e0420280650cb23184ba883c528f501965db8aef17021014264831115322a24bce8c2d0192019431c94230e320f547414065850213243cc8c0b075a478ca098c8e80b300f45db8aef00961904010804d881613240938b512fb621a2025c009009619049658166809731d401e8bb7009631840269363170101360258c75007a2edc57782810012132420597e307965ebc5f2404b98ea2bbc004803d176e008428584c9001e4d2c1fa8c2d2762240c9888af916a21d9419140098f92326c01e8bb7004213240938b51078a0c340048b8116ca10243ba8a89137a10942d68c7507ce00f45db84c9078a00848d88639075a0bda004c03d176e049c5a8830d0042132400483e71512103c54c4009807a2edc5a8830d09920f14010850b06060fd40048a9915de2a2403b82810e0a0eb4bf18c87092231d201ec021073a012c64d87c9007a013463a83d107c101361eb81308097142c26487990396003c5c0841b17ca012c0c2812708462d44630830b0b5607cc334808680971324285800f08362f941e5802118ea012c5a883dd00b21904026967d1815016657792cb02ce2594616404d8992106c5f283cb03d21ed408a8301085d012e2d684c90a16003c20d8be507962bbc0e58b8100421e64185836507fa323c39994130eba19042e5967d022a302a010c4c90c5a31d43188c0b09fa18a43d380212f3a5f346168c610ca201345f2804b03962edc57787310192049c5a8830d07c611141cf882280970134264862d18ea18c4605862900425f3463085ab00962e045f2850b09921e6421095952f1e0f7c5a8875d15120f64643404d899218b463a8631181618a401097cd18c21e9c025850b281210745778bb717024df4446875d06b2321a010c50b0ebe13243e4804d0c5218b463a94090096006c3188c0b09fa142c02c8a890e32504405d965107ce0b2401084db084a119c4a797cb2d49016626487a70f922d44314862d18ea50245db94951936012c1fa8631181613f45e5861f0c82029c577404d8c5213243168c752812012c28583850849012e264862d18ea18c460584fd0c52142c0268bb7001e326c3e4805115120164630877300be2d44025808680bf0f9402f4059899218b463a8631181613f4314804d176e142c00787c900a22a2413f949519361e9c5058bcb2f96493c3af80d52f4e05d45a88059012e0e9202cc40f0f5e05d426487c900a22a2449e931112fa079c32a8c612f9630b2028c4fd28220f9cb2884db2b360142026c1850c49012e107816c808b1dcc3e940438e32438ca1d854a8083106c007403d81820de201bd4c5043603bc89b401b824e002411b8378801300243bf82370896113c00b801b006e1c4c0d88633007a044402185c30082171c8318ebb1a6e37d45af8155008e035c079904504a601149a18d9f0f2e41ec97295b7042a41e2022c009089e112c00b80430082418c01e8037046e006c2e38b5f01e641141298d37036218cc6fa80d7008e3aec0aa87130efe109c199813b009a4aaa021c01b0896005c01b81b1007a044431981bb001208dc22785fb02825a8c20c8357010a01f43cb875d0b8e56ec02186391ac2182cc198a2910f9010e2b2845b2a3e2c2430d836d2b12012c20984ad0089010600d844b002e00dc0d8803d022206ec11b804106ae04fc2128b01001a0f0a020c237002e006c2258037036200f402081cd00860ccc6cf92e50ba203242bf8aee808708dc00b801b089600dc2e3803d03620024227806500d217a402c804280d3005c11b801b089600dc01e80650b8e170c00481b10c662c2c3bf844f084e1e5c594808900b22c540358042809b013425e807080cb04ec04e405984d600f400b801b089600dc0dd81b1089e4c9420c804d05fa1bec07c87970c320432026c75d2779010e539964f10f9010600d844b002e00dc0d88633001200f42278b0b0e261dfc2138da91c7638740aa825300820ccc6b4404196b2170c088877f26864c946cf8e4f010a4b94ada80c3099a393201ec01b0896005c01b81b10c6606ec004877f046e113c21384b91a46301c30c86650b8e198c2a780430b8609ac05880eb25ca1434973806d308600f45f68d83105a20bc44088d70b2601a46c8403d9d7634dc6fa8f5901ee1a149978134806f006c00482370896113c1fa8017084e0b8c956803d008202e41cb80bf01de4aec35585792c3a15f4066854f13da0134014808b01425aac09480590f2e25fc1098b0106660d743528fa3006e0a44982822900ca023c8318f591fae41e483b907b04b2038c6c2408f848a02b480540659fd240dc0de8f6a8083005c11b803d021e5aac0ca403da55a002411b844b089e005c01e80590c665c4c603816b144a4b9c2f2875d0082559c08784251602039443280ec80b302e41cb80ef25761094355857913da0eda01ec44f255a00242258017007a04a4b898029147a02e201ec07d02d6289408f92e68037002422580172bf2006c0c892ad0171006e00d82370b8e002404f95f90896113c00b8b5f008600f402c8065063e36a40df8eac80cb382c0df8fe880872d7c6918399063e3da40e28e0a807b066404c844b002e586cb27964102ca044420c85f7068e5f6cbe0401b846e) (q (ReplayFast.packedGroup 6 0x1e3c02040ad806600742268451001a049c569818b031e06140828329003602dc3c780ac818f1994bd4806301122b4c9fd80b79a9e296c29e823881131e5c0b88c2080670624019801d089a11440068127003606140c7818b04fa0224049c23d0b8d02262bd853d00120ba41a1408185ce48c2019c01d089a114400681272b260414194877f0036109c101818f03160024044818b03ee07e40c78185040600cc0828329003a0ebc22684510036040c006857b0a864bbc14a853d00160ba437d875d153a020470c85690d3e4eb404a87a7002a0bd2044c09300ca02246b68e4322061f048c140659a4e01947d4408984ba053c0448ee10432443a049cf8b227643d4044c33f0ad101966e787c11efd008e04a85690b8e1184049857e803b007400b850b17ba040c00683d7030a063c0c4818b2b421d7c085838d04ce087c14b853d23623c6401190de803b118c0938105009256840848bdd0206003400e94d3160203f417280b72e26031c011c3210b8d0076285800d17ba0614011866300920224ad081052546182c0be803505f60bf400e8065086a0102011c10900922f740828023291603f2084c63317b9041638b850a82070024006857f0a16104438b856881fb4fac22e932481ef27945109467135d03d629b8090816f18cc99280b681db13042669166810309bcb2c40738d9201ca037cbf700de3ca42de920080df16e42db8f20807f142c00487d100120034213819f001200fc24180c314b2216c920934d00af049c24f403f801200fc00786a50ebe5e741fa800d26964b2c320875d0fa2109c1de836d0906122424f848b097e1404b548281061a0b7c37e883301da183c2238479017618a421c403f81ea1d7c213979d001a1cdc3bf92cb0cba026c07b83f3001e1e5c3ae83512956015c01f9515304e0aa415980fd09f215c423985c10cf2150c2df810f06da085c3a1834480af52ac21383f30102040c037845b0a8615b402b406f8b3a166c0374057adee0bbc02b4103a71e60cc0cd95c11bf20c5c2a140818c2a52bc27b81a3034e02046fc81090a8503de965865d01361e5c1c4838701ee4b2c32e809b0ebe109cbce800d0e6e003c3e8875d06a2594c08185850a660c0400a914e8207109c081951514664b140db845b0e321b82081c4270206041405d95f90a86116cb59843b2ded041603c845b036d040e30a94af09ee10f467f80810586095c25b40f7a596197407b94ab001d03de965865d01361e5a07ac0090fa21752079c77b03b503be24484830b5e1904507877b0ba903b624383bd2341005600a849281d35114b86948c81cf05dc0ea40e587ce55cca8093b714525c5a071cf991c86074480140e19f52403c0e88e5081af0f2c39f40a5814a061c0878b250c890356318814d158a2fcc1138c08818340347d381d11c9d008e01180c0815b178c05640cd877211341db40ad8c8235842ff8412804702b401140c79b5661ca011c0231b8a07347ad40c181820482061c48301921212060c9290d0d02de1e69885016d02e67978008816f56147ac40af815e0b0a058d13705864c14aea40afa60a088a056c023039e078c6dc40a78f2e48d4b5e82a30bc9028e7f88749311102860488b57151e4d7c646409f8206173c17c4099883a025e007850a811f53dc2f0408b8e1648da020c5e30bca12ac332400d801a010428540118cfa0042006c00d0116015c004408b801a2afa044c181076900de163905a801b142c0078041011200343db86f50dda504c965841f07ea00245e78be316d60324119808b12be0b8c3a083df25de00dc947859f303e388a045c75d2c09022600694130a16003c20f83f50012025c093808a803f231ca22400d801a142c020801f285a1d0200fc50b0082007c04f80990a160104007841f003e131c00687b501420c0453483cf011e108c32d814701122f3c7c180c9075636fc3ae80a3283a10fa047c041098e29a41e7800f083e2dac18583130c822f6c0478bd90ef61b5c1b6408fa69616cc04740a1801a50b204cc61d003e142c00787b5083e0104004830114d2026404fc127164d026613d802f16d6131c00783f506160f3c002800101322f8c04f86a50d82318c5f0409f8f2e2bc434f40998a5e4dd41e0401f803e025e3e88008803f142c0068127001e107c2ea849f06ca0c2c00f408b8baa127c1b2830b0926041435380e0803f127c3ae8501079250b4223400d824e142c00780090f6a107c0c2800d0fa20bbc2ea84bf093e007c2448db501c1007e0c284bf0a16003c0ba83f5269612141b6801f2de2168413d8115088d00360c2850b008205d4320808b269616cc5ed8bcf06da023c00f800d1525023e5ed84c7164e2f3c14c8a688117061428580410b66142c020800f083e05d43208bd917b62dac59385af0f3a57443bd830b11fa59143ae8be081132dac0998bd8810f371c245402383c2008a036c9a3095101ae283847680cb367c2fd4059853616c201ec03d02150136210800e801300241b6404b850a0a3a01ec01b08cd0066007841b2f3a006c16a97910cb2108c51b94130bce4f7400c8db7067618e40cc84670b3e03fc18c402182ee05ec1e2830d0db61b641d393192d1d0026010803d176e2bbc025804d00ca0164025803d176e2bbc14080090042142c264865b185a102c39880c900d22f941e5806b061a) (ReplayFast.packedGroup 6 0xef459395df157d00e602b8127098e2c9c010836c8067131c0118039024e00cc02b80d700b605dc317926b011619044b188f924a627641fa87be80b7049c263805701ae00cc0118177179e192c9354057807200345c8403380662f6a01cc55117d500ce2ad92c10aba008c263836d0ab6142c007800d07ea067c01c85f90a4600cc4b540398ab6003409383bc8067008c2ad800d033e131c39189dd05022afa013c091003f008c380801f004e0ccc01f8033002200e42458489098e1e7c20e94390b3e121427586510186120c295828108160a4c4634039866600fc3928039083a134a01cc7250e4650e423d4033804e007c199803f2f5e131a013c48b0baa0c443cf801f091200cc00880230e02101c09980570b3e121427587230ca200e466180c30a56372c46488c7119e4aec4138877072a3e240f594750502009a01cc5d5091204cc2cf8485013600e40118b4d0bf65294abc8147028a1d5c757803102020214259805b00ea142c3c48b0926b2424a02dc1470062051404284b30eae17ec2ea8489090a016c0618de280b719440df852b196a39c446485c502b1015ebce80328073167c7e185fb294a1d5c81090a3037e39da019c4bf003e12242ea80f30915007e00f80330132131a019c333007d007e9a5859f0b42008c38080330dd6149401c842100d2033c2458ce909061c941408395090a007c25f403989d613b4234403381124d2c01c80330906008c380812700d2016c24282330ef2149438091e30192015c140852b094a0174464406989ea01a42464033890600cc093807680b7104402d4077a696008c380807728264c5c320801b090a14942cf85a10046032429588c7119e23343f386b70916032401184eb0e661c943808513050203a48d6839508b210dc65a941901ca4c1203bc47f094605e45da40398072131c03b80898032142a03bd34b00461c042458485090605e425f406989f605e424740578c9612fa01cc03f06ca015a011c48700121f4401180891821008e5e6808d1726008c01c8c010a1601a416e8b6c80732e4c01180090dfe4d2c562817917e5008e601836d00121bfc5c9850b001e1d7c00c83f5083a2b14bce8b2f18020a0403b8bf315f203540118039111d0236044800d18210226243807b8f860022039ce1305a642ea035c3e700790196a8580fa80c71ed400740598f860312029c00d0ab501065238aa3090615545754035888e120c24f8c630a01004601a8cc9001200d42c5942300a60e440208639283a062c2a094030c2213f42a485f103124f640c6809b0a1a0034008875f07e20162008c00d002204bcbba81272f9e0fc48e38f0f23a6475c04f8fac80b3162c3a482751aae0abc8a240538a1600d431c80090136162c020941d00b2065c2a094030c22543c0c994230a1a00343bf800f06da049c1f983e9084e1124ba395b31a7a1e5c9f98d0727ba137c0b980ff0a8a014c12687491b922ca407691392d5e55d495594530b1d016601a941d02fe18e42c5942300120104006850b00b2019414d806280cb1d2404d850b00b201940a08b4d0d9a3b948a482a5229501963a4809b0a1601640328797024e4f7467686cd04e604a4bab81ba80cb0c043c888a880b300342c5803d0b2a025c00d93dd00b208143a48275038a4142031ca69098e0f1c5c840418cb65f6a01ad79d0012168437f800d00f60db401a8629024e0dc41ff87a912c6494caef95ac806b5e440198009001a01ec28585a1006a1f44c0f80690ebe56b4596839b06e20ffc28c937d2e3630244478bf3004600e63999404806b308c600403387ea025a011c6512f3a2fca009c50b00170074226845100360414006800b2a72004c3cb80390bee03343af86f5050e1d7411280230bde1a74b2182770c79008e00e844d001654e42288013019a0a1c006879700721d7c3ae8225003600242fb8105011a18f413b9643290e5ea404440138ebe00cc005801303f207dc2d1801d08a21134004801b00c602343529539020a040c0068ad3006a1fa4011878f0bc500d61a18055012500ce0058013003a114422680090036018c0469539001a06840938ad306861d7403240138ebe0074226800b00664bf422880130342010408981f9248e528c30b81052a724fec00d800d03ee069431c80a90b3e01cc01a806b16a60ec41a14041803a002c3af844d08a2004c00481f9020a54e49fd86a502060034095816101ba010204acead1d2a07446d4401380121d7c0098105001a025435281030045025600e8451089a006c17340338ebe0074228800d089a002ca9c801b0066116c0d080090eba4bbc110834300cb15fc174832d0f86111a019c78f006501562bd82e90a7900ce006800b003a1134228801b020a040c21380cd00121bc437a95e304f2198c3ae953927f6182c33286a5192e00cc3f4819d0e525bfc2a1985503a6038c03285690afe025419b815c806702f40198729025601062b485c70afe07f404a40338dee1bc42d289ec80170414194801d089a114400d800d006606140c7818b024e002c0638008801700742268451001a049c019810501e2060401a818b2b260ca41d7801b023a092c0208797001617dc31e875d093a12ac35a8277040e050c67f822480830414019801d001a03c40c08035023a092c02a844d024e062c0c28329075e006c05880ad0cc6)))) (q (q (ReplayFast.packedGroup 6 0x2d1a002c033004e0f94224878f07ce1d74ad986a5083a0fd4002801f084e00340158197035e06a45948041008e00dc39b8043028e00c4b4996bd296200a43048c13006a0db4017804b1dee0d2403782e916f22d1c4fe836722be55d2025c36d005e18b4174829c80875a7402a89c2806f009c0158197008e0104019875d083a0fd41f28005003e003402182f12d3a190401b4047808200cc013875d083a0fd41f383e5003e003452d8a850cd2012c02340418066009c3c7875d0d4a10741fa83e707ca007c0068040809700cc013875d07ce2a14334841d14b6007c006804b14be286453a404b8066009c20e83f507ce0f9400f800d0059011e1b68a7914c229141d18a4e806f1cf41748ab50ad609fc1d0888d008e039c278803708f5011e1b68aad15b20d64572403795922b2c16e8aaa805700ac019802707ce1d74381878f0d4a10741fa83e5000a007c006836d006a00b401782e92d3a3d2c0a381b3006218a4b5e87a9006e0a0c4b581bf10be3052021c033083a0514add8733010500ae019802707ca1e3c1f3875d0d4a10741fa801f001a00ac020c0112f3a1c0c1b6802d005e1c94174874b128224fc92088590d6e2542017cab5035a2baa016d66f14b6294453d8a470746298a015c033004e0f94224878f07ce1d74ad98193000a10742fd819b02ea1dfc35283f5003e0034b7e98332d7a4fec4bf8d110066109c1b680351dee0d24092882d110200ac29e80870c5a24f462d8c7116f20d64446402badee08ac020830f06fe0c7c0394027800a007c019803d0a16003c00d802b005a007c28580270066003c00d8005007a1aac3c88cf6805b33b43a287910add00ae0138033003e142c007801b000a00f41c287e929565bac3c882470cba06d46a88cf6804f00cc00f850b001e006c002803d070a0e3c01392cb282600aca5587911b4a33da015cc0727ba0e5a013c0050066015c01e4005803e00cc0fc80170086025c226850b000a026c2fb865d0b4e1e3c67b40058066025c002818f03121144021801f089a142c00687970eba009c32d96fd2d7a0efa013c033012e107400283290312113400f8151002e010c228850b05ce1e5c04081f927da2e7c0c580db0e261dfc213800d004e0814025802b0cc25444008917f2382451c88584c3067e4efa015c6590bca5bf4bf540058066025c228801f089a142c20e801703ee00aca51802704ea33dc05180470f1e1fa40a283310eba012c0178101000a029c02e8a291a1630dc8db8baf1e0e45fc2dd9528805700cc04b84510086007c226850b083a005c0fb865b0cba026c3af94a50f2e00ac0d0819d025200a400294ed2a820b0c02a80e0805700cc226850b0eba005c22882e70f2e529401580950146219c060836d0b7616e4016853101c100b68048fa103a2392a015c033089a142c3ae84510f2e005c2b685792bf2550410281fb005a00ac22d96bd14521434025805d1e0e2c548e08587236d01763a4836d228616ec772404ba2921d248e440438066010c2268096808700cc00b801f012e107422894130a164b2ca51802704ea33dc021820503be0d32021c01703f207dc19894a50f1e00c407c8c6b0bc1009e01981f903ee595c0328796803f049c1dd803300ba009c0088043009601d400f81a5033201a42cf806d0cb239b401e94ab012d01b602e8027009601d400f8199034a00cc3dd82f10a160064a55806a80d31cdc32d83812b561354a8e401f80660174013801f0cb601da00fc0330776009c025805d008601fc32c8619003e006c00b838b169a03aa00fc07f0c82003401983bb00ba009c021801f00da167c03a879900461c040088da305865d1c03e8069276e13ac0648cb50a56388c71882cf118d01fe019805d00ef01dc28540758776017401395f900ea034406992bb28320a7c03f802b0a1202ba03ad79d004d012e013979d0776012ca5195f9171d012e013805d0086003400f979d0b3e00443d3807500f9010e019835309fa18e439b865b0095009e02e8043010a003425f848b0a1600ccbd785130f5e003401380bb01de01da042c0330a16003c00d83f500865ebc04d800d0a4a0eec0428ba517562c5c55a8b670b5e572c3bd8521176a1d741738bb306c6070a042c3c5167e2d1c0798b0c80fb2e641e28b3480ef003c3db801b1b4501b6392833d078a2ad2021c03307760174285800f083a006c03b82c3276e1bbc6d1934b001a010c03e81f900d601b42a1845b010a4f743c6406d850a041a021c03307760174285800f083a006c03b82c3276e368c3db86ef001a01b49a5877f084e0344042850d25da0a140218089007a1d740d0818f00f20934a85826f05821e5c8138d1b01725ae423885db1aca5a5c6e483090ff607440a587ef1cfa08642678e4681131d74ae04043801a00cc05980430149021601984270b3e0ffc2a1845b1b2645b489287c11cf101de02e934b001a02eca628023003e167c1ff870106da150c22d80d900eb39e40648069a3e62ad202ec00d07e1016e74081e709dd015e3c9850a80a72f5c3a2874322b9013615696a50bad00fe019800880731c0424092df0e86146a019c0530ab600cc01f8333009a142a019c0530ab600e45ed836d006618e4be6819f098e1e6428592c1001e2f6432883f50b561d7c5938057061a223c446971d17c61ccc6c78abe80af) (q (ReplayFast.packedGroup 5 0xe7447d97e680230004002836d07ee142c2e1800b073a19c401f842729de009c00a888f26ca230400c8023005a120496f949f0d4a082c00f86290022002400d801705f60bf435990830df647740ad93330b22037c1b04011800218a401183e7058602ac0cc895906c2002402c8010803f00041b68015111e4d94002803f0ce2002c1ce850b004e006401192df293e096c01d820b0d4a1204016931112fa23041f394ef084e492c07b802f0586540400f94c50c4a187c2ec85df0322062c3d58349004a43fc548402f86da0014240803f00364aec8ef8e570057189c061401f807e0f9c00282c3019602ac34e80091032147c6154019800218e42128050802b006401f802707ce142c00580050ce2005431c941d2ca2508c05d81752a56136c11a8d8b272a01c413c92ec802b0004005839d29de142c00a801f0ebe2d5a00fc001003e024200ac36d000a008c24086710032002c3ba807b0056121461792470cae00242498015011e206424c89108057001401187070cd2195427589792896120a013c00100160db41ce94ef004e049c03d8029800200145ab8a8f041e0034aad40278a1617543af8001088e024425484bb07ee0db4005839d000a0fc424f94f9041e0fec447946726ca1214a4f97cb0045002e28580270052002401f86e300460db40c283d72da21904a0486290206002c00e801b2f1600ac3d68001000a120433880a1005e25e49b287c3093e48f4223402f8e421f0c02d402b80025e2c002803f0dc6008c383836d09020f5c0c296d10c82502431481030ce21d7c32b80a1145600b401586a50cee243c4b88e810ad100b6bb98495092e54acb4c85e4805700fc1eb8185000a1b8c011836d09020074b6886570b3e006c029402980020182013c001007e041403040058a161d74002401f95f22bd200cc001013900160048001191a1f0c00285008023491ca0e85a0801f000407a81771185003692982008003002400080058eba142a000c00d004e000400c800500660044097800f2596112413680d0802300cc01383e700221f3422340118032001405f80110a15003628580270002006400280bf00660f9c1f2801f001a003c031974707ea11243cb836d0d4a1d7401a801114a2298c01680210cb229fa008c033004e000400784490f2e1a941f3801f07ca1d7401a870306da0fd4006802f0e4a0ba460a885b0fce1f8c4a387a90e9618b400880288033009c0248032800b025c01380330892001400c804f0a1500660028033004e112404d847c800b142c3528033004e0fd41f383e5003e00343ae878f000a4d2c00c8703006a0db406c968514fe00a60178c7118c6) (ReplayFast.packedGroup 4 0x1400c8025041e0044005836d000e319c244800d1681001e000836d000a0064012820f001609fc003839d06260fc4334877b0b5605b45188090804b0004003811a8033049c00c40158012142c3bf8333000e1d7c012836c800f049c004850b06da009c000803f0022005431483e70c4e001c0114015800200141b6802b0dfa002c01486e9004e005411885c6805711e42409651004500a6000803f00220f9c0148639000f1c64b28942301760d4c345804d000e005c16487968053008c1b680010022002c3cf80050cd211842e385ab061a00a40488773008a213445f9365007100a637e83c525ae499cb9b896a804f0004008800b000a19a40488489093e1c841ad40198002171a008c36d07ee0044199812700120064012c00100160e741f885c7002a0094aad95df148d0096005801f0f8600a200fc005007e109c25d8327088d0066285803f00220e1400481270032492c01f83530b3e008c1f380250b1a00f41b680050046120401f83e70ce207dca518117040e480c0158e668033142c1b68011024e006400f803f07ce0e1400480252fbe00f2012c0010169007e002863900461204314803f07ce002437e8385001619a42a789d50b1a167c45f88bd12125e64a4f820b058606ac58a8aa2803300fc1f3850b0022006c18140158002))) (q (ReplayFast.packedGroup 3 0x1dd4241801d00360034977802327ae0db2001c50b00021f0c01f8005003a006c006801307ae1eb4001400d8002001c006400b8002001c005800d8c6a12fa005c36d00022f9c0058333073a001c002803f084a003402f8002801b16b4188877512022994007857a8017000404e836d00160004008800d000a002433887c3024e0faa008c001000e18d2006c001000e008431a400b890600040488007097e193401f836d17ce0024093849f0e4216b4002866927ea1dc424983850ce236b4005806700460f9c05d806b047e005c03c400b80020a04048840d061a0c4c1b681f1073a0fc400f83a0800f000400a809d0002) (q (ReplayFast.packedGroup 1 0x2443908103000e03d474089791242581c249885f003a006c00982e91272305411480bf01864b943058cc50bf60dac82f400d8002024401f81050baa) (ReplayFast.packedGroup 0 0x24000800b00c2000c002800d088d00160008003007e04142ea80050906)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40373 : (runProg 6 (evenMask 217) (s40373,get4 s40373 0) p40373).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 29] [60] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h87 h106 h112 h120 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40373 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,Z7343,(R u1 Z4 1)⟩,⟨Z833,(R (R Z4652 u48 48) u112 112),Z7803,Z833⟩,⟨(R u15 Z1561 15),(R (R Z5673 u48 48) u112 112),(R u15 Z1561 15),(R u15 Z1561 15)⟩,⟨(R Z2292 u106 106),Z6942,(R Z2292 u106 106),(R Z2292 u106 106)⟩⟩,⟨⟨(R u68 Z170 68),Z3583,Z7451,(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),Z5170,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1729,(R Z5833 u120 120),Z1729,Z1729⟩,⟨(R u122 Z2601 122),Z7028,(R u122 Z2601 122),(R u122 Z2601 122)⟩⟩,⟨⟨Z387,Z3739,Z7583,Z387⟩,⟨(R (R Z1230 u87 87) u120 120),(R (R Z5307 u87 87) u120 120),(R (R Z1230 u87 87) u120 120),(R (R Z1230 u87 87) u120 120)⟩,⟨(R u117 Z1909 117),Z6729,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),Z7126,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z633 78),Z4138,Z7692,(R u78 Z633 78)⟩,⟨Z1421,(R (R (R Z5490 u48 48) u112 112) u120 120),Z1421,Z1421⟩,⟨Z2025,Z6846,Z2025,Z2025⟩,⟨(R u64 Z3057 64),Z7227,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3463,Z7383,(R u65 Z24 65)⟩,⟨Z913,(R (R Z4671 u48 48) u112 112),Z7834,Z913⟩,⟨(R (R Z1600 u79 79) u87 87),(R Z5715 u106 106),(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R (R Z2344 u105 105) u125 125),Z6964,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩⟩,⟨⟨(R u65 Z213 65),Z3629,Z7472,(R u65 Z213 65)⟩,⟨Z1098,(R Z5199 u87 87),Z1098,Z1098⟩,⟨Z1789,(R (R Z5852 u48 48) u112 112),Z1789,Z1789⟩,⟨(R (R Z2663 u113 113) u123 123),Z7050,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨(R Z466 u14 14),Z3789,Z7608,(R Z466 u14 14)⟩,⟨Z1305,Z5341,Z1305,Z1305⟩,⟨Z1949,Z6755,Z1949,Z1949⟩,⟨(R u53 Z2808 53),Z7146,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z691 78),Z4262,Z7723,(R u78 Z691 78)⟩,⟨Z1469,(R (R (R Z5544 u48 48) u106 106) u112 112),Z1469,Z1469⟩,⟨(R Z2078 u112 112),Z6886,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3158,Z7249,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3498,Z7409,(R u68 (R u65 Z63 65) 68)⟩,⟨Z958,(R Z5057 u87 87),Z958,Z958⟩,⟨(R u64 Z1624 64),(R (R Z5757 u106 106) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2401,Z6986,Z2401,Z2401⟩⟩,⟨⟨(R u15 Z289 15),Z3675,Z7503,(R u15 Z289 15)⟩,⟨Z1121,(R (R Z5243 u87 87) u120 120),Z1121,Z1121⟩,⟨(R u4 Z1825 4),Z6197,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2694,Z7076,Z2694,Z2694⟩⟩,⟨⟨(R Z541 u79 79),Z3827,Z7643,(R Z541 u79 79)⟩,⟨Z1350,Z5384,Z1350,Z1350⟩,⟨Z1970,Z6789,Z1970,Z1970⟩,⟨(R u64 Z2874 64),Z7178,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4408 u120 120),Z7748,(R u15 Z708 15)⟩,⟨Z1504,(R Z5581 u120 120),Z1504,Z1504⟩,⟨(R Z2161 u58 58),Z6906,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u64 Z3265 64),Z7276,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3543,Z7432,(R u4 Z153 4)⟩,⟨(R u4 Z990 4),Z5107,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1655 u128 128),(R (R (R Z5798 u48 48) u112 112) u120 120),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2449 u79 79) u112 112),Z7006,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3713,Z7536,(R u4 Z346 4)⟩,⟨Z1155,(R Z5284 u87 87),Z1155,Z1155⟩,⟨(R u68 Z1862 68),Z6549,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),Z7103,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3868,Z7663,(R u68 Z577 68)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z5413 u120 120),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2003,Z6826,Z2003,Z2003⟩,⟨(R u122 (R u121 Z2977 121) 122),Z7197,(R u122 (R u121 Z2977 121) 122),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨(R u15 Z724 15),Z4511,Z7773,(R u15 Z724 15)⟩,⟨Z1535,(R (R Z5632 u48 48) u112 112),Z1535,Z1535⟩,⟨(R (R Z2236 u105 105) u123 123),Z6925,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3325,Z7303,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3413,Z7354,(R u1 Z11 1)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z4658 u48 48) u112 112) u120 120),Z7808,(R (R Z859 u89 89) u113 113)⟩,⟨Z1566,(R (R Z5688 u48 48) u112 112),Z1566,Z1566⟩,⟨Z2297,Z6948,Z2297,Z2297⟩⟩,⟨⟨(R u68 Z174 68),Z3589,Z7456,(R u68 Z174 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z5174 u48 48) u112 112) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1737,(R (R Z5840 u48 48) u112 112),Z1737,Z1737⟩,⟨(R Z2609 u113 113),Z7037,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨(R u1 Z396 1),Z3749,Z7589,(R u1 Z396 1)⟩,⟨(R Z1234 u120 120),Z5313,(R Z1234 u120 120),(R Z1234 u120 120)⟩,⟨(R u117 Z1917 117),Z6735,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),Z7132,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4174 u120 120),Z7701,(R u78 Z679 78)⟩,⟨Z1430,Z5497,Z1430,Z1430⟩,⟨Z2029,Z6861,Z2029,Z2029⟩,⟨(R u64 Z3071 64),Z7232,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3469,Z7388,(R u65 Z28 65)⟩,⟨Z917,Z4686,Z7843,Z917⟩,⟨Z1611,(R (R Z5732 u48 48) u112 112),Z1611,Z1611⟩,⟨Z2348,Z6972,Z2348,Z2348⟩⟩,⟨⟨Z225,Z3637,Z7477,Z225⟩,⟨Z1104,(R Z5208 u87 87),Z1104,Z1104⟩,⟨Z1797,Z5862,Z1797,Z1797⟩,⟨Z2668,Z7056,Z2668,Z2668⟩⟩,⟨⟨(R Z490 u106 106),Z3795,Z7621,(R Z490 u106 106)⟩,⟨Z1328,Z5346,Z1328,Z1328⟩,⟨Z1954,Z6761,Z1954,Z1954⟩,⟨(R u53 Z2818 53),Z7158,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z695 78),Z4296,Z7730,(R u78 Z695 78)⟩,⟨Z1473,Z5557,Z1473,Z1473⟩,⟨(R (R Z2082 u112 112) u120 120),Z6891,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R Z3183 u58 58),Z7253,(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3506,Z7417,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z968 u87 87),(R Z5071 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1633,(R (R (R Z5769 u48 48) u106 106) u112 112),Z1633,Z1633⟩,⟨Z2415,Z6992,Z2415,Z2415⟩⟩,⟨⟨(R u15 Z301 15),Z3683,Z7510,(R u15 Z301 15)⟩,⟨Z1126,(R Z5259 u87 87),Z1126,Z1126⟩,⟨(R u4 Z1833 4),Z6305,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2707,Z7080,Z2707,Z2707⟩⟩,⟨⟨Z546,Z3833,Z7647,Z546⟩,⟨Z1362,(R Z5393 u120 120),Z1362,Z1362⟩,⟨Z1974,Z6796,Z1974,Z1974⟩,⟨(R u64 Z2879 64),Z7183,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4442 u48 48) u112 112),Z7754,(R u15 Z712 15)⟩,⟨Z1511,(R Z5588 u106 106),Z1511,Z1511⟩,⟨Z2195,Z6910,Z2195,Z2195⟩,⟨(R u64 Z3271 64),Z7281,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3550,Z7437,(R u4 Z157 4)⟩,⟨(R u68 Z1006 68),(R (R Z5120 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1659,(R Z5807 u120 120),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7011,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z3721,Z7561,(R u4 Z353 4)⟩,⟨Z1186,(R Z5290 u87 87),Z1186,Z1186⟩,⟨Z1871,Z6577,Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z7112,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3876,Z7670,(R u68 Z586 68)⟩,⟨Z1397,Z5429,Z1397,Z1397⟩,⟨Z2010,Z6831,Z2010,Z2010⟩,⟨(R u57 Z3000 57),Z7204,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4538 u120 120),Z7783,(R u15 Z729 15)⟩,⟨Z1541,(R (R Z5636 u48 48) u112 112),Z1541,Z1541⟩,⟨Z2242,Z6929,Z2242,Z2242⟩,⟨Z3341,Z7310,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,Z7359,(R u1 Z15 1)⟩,⟨Z885,(R (R Z4662 u48 48) u112 112),Z7815,Z885⟩,⟨(R u15 Z1570 15),(R (R Z5692 u48 48) u112 112),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2319,Z6953,Z2319,Z2319⟩⟩,⟨⟨(R u1 Z181 1),Z3595,Z7461,(R u1 Z181 1)⟩,⟨Z1076,(R Z5179 u120 120),Z1076,Z1076⟩,⟨Z1761,(R (R Z5844 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2634,Z7041,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z424 65),Z3776,Z7594,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z5327,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1936,Z6742,Z1936,Z1936⟩,⟨(R u117 Z2785 117),Z7137,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4216 u87 87) u106 106),Z7707,(R u78 Z683 78)⟩,⟨Z1441,(R (R Z5514 u48 48) u112 112),Z1441,Z1441⟩,⟨Z2046,Z6869,Z2046,Z2046⟩,⟨(R u122 Z3093 122),Z7238,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3473,Z7398,(R u65 Z32 65)⟩,⟨Z930,(R Z4709 u120 120),Z930,Z930⟩,⟨(R u64 Z1616 64),(R (R Z5736 u48 48) u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2365,Z6976,Z2365,Z2365⟩⟩,⟨⟨Z251,Z3644,Z7483,Z251⟩,⟨Z1110,(R Z5220 u87 87),Z1110,Z1110⟩,⟨Z1808,Z5989,Z1808,Z1808⟩,⟨Z2677,Z7064,Z2677,Z2677⟩⟩,⟨⟨(R u15 Z506 15),Z3801,Z7628,(R u15 Z506 15)⟩,⟨(R Z1335 u89 89),(R Z5359 u120 120),(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z1961,Z6780,Z1961,Z1961⟩,⟨(R u53 Z2822 53),Z7163,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4344 u48 48) u112 112),Z7737,(R u78 Z699 78)⟩,⟨(R (R Z1495 u89 89) u125 125),Z5564,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u57 Z2102 57),Z6897,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u64 Z3221 64),Z7260,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3528,Z7424,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R (R Z5081 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1638,(R (R (R Z5773 u48 48) u106 106) u112 112),Z1638,Z1638⟩,⟨(R u15 Z2419 15),Z6997,(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3689,Z7518,(R (R Z332 u79 79) u87 87)⟩,⟨Z1134,(R Z5266 u87 87),Z1134,Z1134⟩,⟨(R u4 Z1838 4),Z6453,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2716,Z7086,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z555 4),Z3840,Z7654,(R u4 Z555 4)⟩,⟨Z1372,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1372,Z1372⟩,⟨Z1982,Z6804,Z1982,Z1982⟩,⟨(R u57 Z2922 57),Z7188,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4454 u120 120),Z7760,(R u15 Z716 15)⟩,⟨(R Z1521 u14 14),Z5605,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2207,Z6914,Z2207,Z2207⟩,⟨(R u64 Z3279 64),Z7290,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3570,Z7442,(R u68 Z162 68)⟩,⟨(R u68 Z1013 68),Z5137,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1689 65),(R (R Z5817 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z7016,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z367 68),Z3727,Z7569,(R u68 Z367 68)⟩,⟨Z1195,(R (R (R Z5295 u48 48) u87 87) u112 112),Z1195,Z1195⟩,⟨(R u53 Z1885 53),Z6716,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),Z7116,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3880,Z7676,(R u68 Z592 68)⟩,⟨Z1407,Z5462,Z1407,Z1407⟩,⟨Z2014,Z6837,Z2014,Z2014⟩,⟨(R u57 Z3010 57),Z7212,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4564 u48 48) u106 106) u112 112),Z7788,(R u15 Z764 15)⟩,⟨(R u78 Z1546 78),(R Z5648 u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2266,Z6934,Z2266,Z2266⟩,⟨Z3355,Z7333,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,Z7364,(R u65 Z20 65)⟩,⟨Z897,(R (R Z4666 u48 48) u112 112),Z7827,Z897⟩,⟨Z1580,Z5706,Z1580,Z1580⟩,⟨Z2325,Z6959,Z2325,Z2325⟩⟩,⟨⟨(R u65 Z206 65),Z3603,Z7465,(R u65 Z206 65)⟩,⟨Z1088,Z5192,Z1088,Z1088⟩,⟨Z1765,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1765,Z1765⟩,⟨Z2645,Z7045,Z2645,Z2645⟩⟩,⟨⟨Z456,Z3783,Z7601,Z456⟩,⟨Z1294,(R Z5336 u120 120),Z1294,Z1294⟩,⟨Z1943,Z6749,Z1943,Z1943⟩,⟨(R u117 Z2789 117),Z7141,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4244 u87 87),Z7716,(R u78 Z687 78)⟩,⟨Z1445,(R (R Z5535 u48 48) u112 112),Z1445,Z1445⟩,⟨(R Z2056 u48 48),Z6878,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7244,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3489,Z7402,(R u4 (R u1 Z37 1) 4)⟩,⟨Z941,(R Z4715 u120 120),Z941,Z941⟩,⟨Z1620,(R Z5747 u120 120),Z1620,Z1620⟩,⟨(R u78 Z2383 78),Z6980,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u78 Z269 78),Z3651,Z7492,(R u78 Z269 78)⟩,⟨Z1116,(R Z5233 u87 87),Z1116,Z1116⟩,⟨Z1816,Z6081,Z1816,Z1816⟩,⟨Z2689,Z7071,Z2689,Z2689⟩⟩,⟨⟨Z523,Z3808,Z7638,Z523⟩,⟨Z1346,Z5371,Z1346,Z1346⟩,⟨Z1965,Z6785,Z1965,Z1965⟩,⟨(R (R Z2857 u87 87) u120 120),Z7173,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4394 u48 48) u112 112),Z7743,(R u78 Z703 78)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5569 u48 48) u112 112),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2149,Z6902,Z2149,Z2149⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7266,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3536,Z7428,(R u4 Z149 4)⟩,⟨(R u4 Z984 4),Z5087,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1646,(R Z5788 u106 106),Z1646,Z1646⟩,⟨Z2439,Z7002,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z339 4),Z3696,Z7526,(R u4 Z339 4)⟩,⟨Z1150,(R Z5277 u87 87),Z1150,Z1150⟩,⟨(R u68 Z1854 68),Z6535,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z7093,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3859,Z7658,(R u4 Z563 4)⟩,⟨(R (R Z1389 u89 89) u123 123),Z5403,(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z1995,Z6820,Z1995,Z1995⟩,⟨(R (R u57 Z2929 57) u58 58),Z7192,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u15 Z720 15),(R (R Z4487 u48 48) u112 112),Z7766,(R u15 Z720 15)⟩,⟨Z1530,(R (R Z5618 u48 48) u112 112),Z1530,Z1530⟩,⟨Z2220,Z6921,Z2220,Z2220⟩,⟨Z3317,Z7298,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3577,Z7447,(R u68 Z166 68)⟩,⟨Z1023,Z5157,Z1023,Z1023⟩,⟨Z1712,(R (R Z5821 u48 48) u112 112),Z1712,Z1712⟩,⟨(R Z2582 u58 58),Z7023,(R Z2582 u58 58),(R Z2582 u58 58)⟩⟩,⟨⟨(R u68 Z377 68),Z3733,Z7576,(R u68 Z377 68)⟩,⟨Z1208,(R (R Z5299 u87 87) u120 120),Z1208,Z1208⟩,⟨(R u117 Z1900 117),Z6721,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7122,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨Z618,Z3884,Z7685,Z618⟩,⟨Z1417,(R (R Z5481 u48 48) u112 112),Z1417,Z1417⟩,⟨Z2021,Z6842,Z2021,Z2021⟩,⟨(R u57 Z3014 57),Z7218,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z798 78),(R (R Z4596 u48 48) u112 112),Z7797,(R u78 Z798 78)⟩,⟨(R u15 Z1556 15),(R (R (R Z5665 u48 48) u106 106) u112 112),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2278,Z6938,Z2278,Z2278⟩,⟨Z3373,Z7338,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3382,Z7349,(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z4653 u48 48) u112 112),Z7804,(R u65 Z840 65)⟩,⟨(R u15 Z1563 15),(R (R Z5680 u48 48) u112 112),(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R Z2293 u112 112),Z6943,(R Z2293 u112 112),(R Z2293 u112 112)⟩⟩,⟨⟨(R u68 Z171 68),Z3585,Z7453,(R u68 Z171 68)⟩,⟨Z1044,Z5171,Z1044,Z1044⟩,⟨Z1734,Z5837,Z1734,Z1734⟩,⟨Z2602,Z7031,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z389 1),Z3741,Z7584,(R u1 Z389 1)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z5308 u87 87) u120 120),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨(R u117 Z1911 117),Z6731,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2757 53),Z7128,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4161 u48 48) u112 112),Z7693,(R u78 Z634 78)⟩,⟨Z1425,(R (R Z5491 u48 48) u112 112),Z1425,Z1425⟩,⟨Z2026,Z6849,Z2026,Z2026⟩,⟨Z3061,Z7228,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3464,Z7384,(R u65 Z25 65)⟩,⟨Z914,(R (R Z4672 u48 48) u112 112),Z7837,Z914⟩,⟨(R Z1601 u87 87),(R (R Z5718 u48 48) u112 112),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R Z2345 u125 125),Z6965,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u65 Z214 65),Z3632,Z7474,(R u65 Z214 65)⟩,⟨Z1100,(R (R (R Z5201 u48 48) u87 87) u112 112),Z1100,Z1100⟩,⟨Z1790,Z5855,Z1790,Z1790⟩,⟨(R (R Z2665 u113 113) u123 123),Z7051,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u78 Z467 78),Z3792,Z7614,(R u78 Z467 78)⟩,⟨(R Z1310 u58 58),(R Z5342 u106 106),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z1950,Z6756,Z1950,Z1950⟩,⟨(R u53 Z2809 53),Z7150,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4285 u48 48) u112 112),Z7725,(R u78 Z692 78)⟩,⟨Z1470,(R (R Z5547 u106 106) u120 120),Z1470,Z1470⟩,⟨(R Z2079 u120 120),Z6887,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 Z3172 64),Z7250,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3500,Z7412,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z964 u87 87),(R Z5059 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u64 Z1625 64),(R (R (R Z5761 u48 48) u106 106) u112 112),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2412,Z6988,Z2412,Z2412⟩⟩,⟨⟨(R u15 Z290 15),Z3677,Z7506,(R u15 Z290 15)⟩,⟨Z1123,(R Z5245 u87 87),Z1123,Z1123⟩,⟨(R u4 Z1827 4),Z6209,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2700,Z7077,Z2700,Z2700⟩⟩,⟨⟨Z543,Z3829,Z7644,Z543⟩,⟨Z1351,(R Z5386 u120 120),Z1351,Z1351⟩,⟨Z1971,Z6790,Z1971,Z1971⟩,⟨(R u64 Z2876 64),Z7179,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u15 Z709 15),Z4414,Z7749,(R u15 Z709 15)⟩,⟨Z1505,(R Z5582 u120 120),Z1505,Z1505⟩,⟨Z2189,Z6907,Z2189,Z2189⟩,⟨(R u64 Z3266 64),Z7278,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3545,Z7434,(R u4 Z154 4)⟩,⟨(R u68 Z999 68),(R (R Z5108 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1656 u128 128),(R (R Z5799 u48 48) u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2450 u79 79) u112 112),Z7007,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3716,Z7537,(R u4 Z347 4)⟩,⟨Z1182,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1182,Z1182⟩,⟨(R u68 Z1863 68),Z6553,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),Z7107,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3873,Z7664,(R u68 Z580 68)⟩,⟨Z1394,(R Z5414 u120 120),Z1394,Z1394⟩,⟨Z2007,Z6827,Z2007,Z2007⟩,⟨(R u122 (R u121 Z2979 121) 122),Z7198,(R u122 (R u121 Z2979 121) 122),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4526 u48 48) u112 112),Z7777,(R u15 Z725 15)⟩,⟨(R u78 Z1536 78),(R (R Z5633 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2238 u105 105) u123 123),Z6926,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨Z3331,Z7304,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,Z7356,(R u1 Z12 1)⟩,⟨Z864,(R (R (R Z4659 u48 48) u112 112) u120 120),Z7810,Z864⟩,⟨(R u15 Z1567 15),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2299,Z6949,Z2299,Z2299⟩⟩,⟨⟨Z175,Z3591,Z7457,Z175⟩,⟨(R u117 Z1067 117),(R (R Z5175 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1738,(R (R Z5841 u48 48) u112 112),Z1738,Z1738⟩,⟨Z2613,Z7038,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z398 1),Z3756,Z7591,(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),Z5319,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1919,Z6736,Z1919,Z1919⟩,⟨(R u53 Z2761 53),Z7133,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z680 78),Z4182,Z7702,(R u78 Z680 78)⟩,⟨Z1433,(R Z5504 u120 120),Z1433,Z1433⟩,⟨Z2030,Z6863,Z2030,Z2030⟩,⟨Z3072,Z7234,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3470,Z7392,(R u65 Z29 65)⟩,⟨Z919,(R Z4694 u120 120),Z7844,Z919⟩,⟨Z1612,(R (R Z5733 u48 48) u112 112),Z1612,Z1612⟩,⟨Z2353,Z6973,Z2353,Z2353⟩⟩,⟨⟨Z228,Z3639,Z7479,Z228⟩,⟨Z1105,(R Z5211 u87 87),Z1105,Z1105⟩,⟨Z1802,(R Z5864 u120 120),Z1802,Z1802⟩,⟨Z2669,Z7057,Z2669,Z2669⟩⟩,⟨⟨Z493,Z3797,Z7623,Z493⟩,⟨(R u122 Z1329 122),Z5347,(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z1955,Z6768,Z1955,Z1955⟩,⟨(R u53 Z2819 53),Z7159,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4300 u120 120),Z7734,(R u78 Z696 78)⟩,⟨Z1475,(R (R Z5559 u48 48) u112 112),Z1475,Z1475⟩,⟨(R u57 Z2086 57),Z6892,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u122 Z3203 122),Z7254,(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3522,Z7420,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z969 u87 87),Z5074,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1634,(R (R (R (R Z5770 u48 48) u106 106) u112 112) u120 120),Z1634,Z1634⟩,⟨(R u15 Z2416 15),Z6993,(R u15 Z2416 15),(R u15 Z2416 15)⟩⟩,⟨⟨Z304,Z3684,Z7512,Z304⟩,⟨Z1127,(R Z5260 u87 87),Z1127,Z1127⟩,⟨(R u4 Z1834 4),Z6309,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2713 u120 120),Z7083,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u4 Z548 4),Z3835,Z7648,(R u4 Z548 4)⟩,⟨Z1363,Z5395,Z1363,Z1363⟩,⟨Z1975,Z6797,Z1975,Z1975⟩,⟨Z2882,Z7184,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4444 u48 48) u112 112),Z7756,(R u15 Z713 15)⟩,⟨Z1513,Z5590,Z1513,Z1513⟩,⟨Z2196,Z6911,Z2196,Z2196⟩,⟨(R u64 Z3273 64),Z7283,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3563,Z7438,(R u4 Z158 4)⟩,⟨(R u68 Z1008 68),Z5125,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u1 Z1663 1),Z5809,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7012,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z3722,Z7562,(R u68 Z361 68)⟩,⟨Z1187,(R (R (R Z5292 u48 48) u87 87) u112 112),Z1187,Z1187⟩,⟨(R u53 Z1874 53),Z6581,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z7113,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3877,Z7671,(R u68 Z587 68)⟩,⟨Z1398,(R (R Z5436 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2011,Z6833,Z2011,Z2011⟩,⟨(R u57 Z3001 57),Z7205,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4540 u120 120),Z7784,(R u15 Z730 15)⟩,⟨(R u78 Z1542 78),(R (R Z5637 u48 48) u112 112),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2245,Z6930,Z2245,Z2245⟩,⟨Z3351,Z7316,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3422,Z7360,(R u1 Z16 1)⟩,⟨Z887,(R (R Z4663 u48 48) u112 112),Z7819,Z887⟩,⟨Z1571,Z5696,Z1571,Z1571⟩,⟨Z2320,Z6955,Z2320,Z2320⟩⟩,⟨⟨(R u1 Z182 1),Z3596,Z7462,(R u1 Z182 1)⟩,⟨Z1079,Z5185,Z1079,Z1079⟩,⟨(R Z1762 u106 106),(R (R Z5845 u48 48) u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2635,Z7042,Z2635,Z2635⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3778,Z7595,(R (R Z436 u89 89) u105 105)⟩,⟨Z1288,Z5328,Z1288,Z1288⟩,⟨Z1937,Z6744,Z1937,Z1937⟩,⟨(R u117 Z2786 117),Z7138,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4226 u48 48) u87 87) u112 112),Z7708,(R u78 Z684 78)⟩,⟨Z1442,(R (R Z5525 u48 48) u112 112),Z1442,Z1442⟩,⟨(R Z2052 u48 48),Z6870,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u122 Z3094 122),Z7239,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3477,Z7399,(R u65 Z33 65)⟩,⟨Z935,(R Z4711 u120 120),Z935,Z935⟩,⟨Z1617,(R (R Z5737 u48 48) u112 112),Z1617,Z1617⟩,⟨(R (R Z2370 u14 14) u48 48),Z6977,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩⟩,⟨⟨(R Z254 u14 14),Z3645,Z7484,(R Z254 u14 14)⟩,⟨Z1113,(R Z5221 u87 87),Z1113,Z1113⟩,⟨Z1813,Z6061,Z1813,Z1813⟩,⟨Z2678,Z7068,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z512 15),Z3803,Z7633,(R u15 Z512 15)⟩,⟨Z1341,Z5364,Z1341,Z1341⟩,⟨Z1962,Z6781,Z1962,Z1962⟩,⟨(R u117 Z2843 117),Z7165,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z700 78),Z4370,Z7738,(R u78 Z700 78)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5566 u48 48) u112 112),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨Z2140,Z6898,Z2140,Z2140⟩,⟨Z3237,Z7261,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3530,Z7425,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),Z5083,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1640,(R (R Z5775 u106 106) u120 120),Z1640,Z1640⟩,⟨(R u15 Z2420 15),Z6998,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z3690,Z7520,(R (R Z333 u79 79) u87 87)⟩,⟨Z1135,(R Z5267 u87 87),Z1135,Z1135⟩,⟨(R u68 Z1848 68),Z6455,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2717 u120 120),Z7087,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u4 Z557 4),Z3841,Z7655,(R u4 Z557 4)⟩,⟨Z1373,(R (R Z5400 u48 48) u112 112),Z1373,Z1373⟩,⟨Z1984,Z6808,Z1984,Z1984⟩,⟨(R u57 Z2926 57),Z7189,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z717 15),Z4458,Z7761,(R u15 Z717 15)⟩,⟨Z1527,(R Z5609 u106 106),Z1527,Z1527⟩,⟨Z2210,Z6915,Z2210,Z2210⟩,⟨(R u64 Z3282 64),Z7295,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3572,Z7444,(R u68 Z163 68)⟩,⟨(R u68 Z1015 68),(R (R Z5141 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1692 65),(R (R Z5818 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2573,Z7018,Z2573,Z2573⟩⟩,⟨⟨(R u68 Z371 68),Z3729,Z7571,(R u68 Z371 68)⟩,⟨Z1197,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1197,Z1197⟩,⟨(R u53 Z1887 53),Z6717,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2744 117),Z7118,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z595,Z3881,Z7678,Z595⟩,⟨Z1409,(R (R (R Z5466 u48 48) u106 106) u112 112),Z1409,Z1409⟩,⟨Z2016,Z6839,Z2016,Z2016⟩,⟨(R u57 Z3011 57),Z7213,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4572 u106 106),Z7789,(R u15 Z766 15)⟩,⟨Z1548,(R (R Z5656 u48 48) u112 112),Z1548,Z1548⟩,⟨(R Z2267 u48 48),Z6935,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3357,Z7334,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3428,Z7365,(R u65 Z21 65)⟩,⟨Z901,(R (R Z4667 u48 48) u112 112),Z7828,Z901⟩,⟨Z1583,Z5707,Z1583,Z1583⟩,⟨Z2330,Z6960,Z2330,Z2330⟩⟩,⟨⟨(R u65 Z207 65),Z3613,Z7466,(R u65 Z207 65)⟩,⟨Z1090,(R Z5193 u87 87),Z1090,Z1090⟩,⟨Z1782,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1782,Z1782⟩,⟨Z2649,Z7047,Z2649,Z2649⟩⟩,⟨⟨(R Z461 u14 14),Z3784,Z7602,(R Z461 u14 14)⟩,⟨Z1299,Z5338,Z1299,Z1299⟩,⟨Z1945,Z6752,Z1945,Z1945⟩,⟨(R Z2805 u120 120),Z7142,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4246 u87 87),Z7719,(R u78 Z688 78)⟩,⟨Z1446,(R Z5538 u120 120),Z1446,Z1446⟩,⟨Z2057,Z6881,Z2057,Z2057⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7245,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3491,Z7403,(R u4 (R u1 Z38 1) 4)⟩,⟨Z942,(R Z4716 u120 120),Z942,Z942⟩,⟨(R u64 Z1621 64),(R Z5748 u120 120),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u78 Z2384 78),Z6982,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u78 Z274 78),Z3661,Z7497,(R u78 Z274 78)⟩,⟨Z1117,(R Z5234 u87 87),Z1117,Z1117⟩,⟨Z1817,Z6129,Z1817,Z1817⟩,⟨Z2690,Z7072,Z2690,Z2690⟩⟩,⟨⟨Z529,Z3809,Z7639,Z529⟩,⟨Z1347,(R (R (R Z5375 u48 48) u106 106) u112 112),Z1347,Z1347⟩,⟨Z1966,Z6786,Z1966,Z1966⟩,⟨(R u64 Z2867 64),Z7174,(R u64 Z2867 64),(R u64 Z2867 64)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4396 u48 48) u112 112),Z7744,(R u78 Z704 78)⟩,⟨Z1500,(R (R Z5570 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2151,Z6903,Z2151,Z2151⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7267,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3538,Z7429,(R u4 Z150 4)⟩,⟨(R u4 Z986 4),(R (R Z5095 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1649,(R (R Z5789 u48 48) u112 112),Z1649,Z1649⟩,⟨Z2441,Z7003,Z2441,Z2441⟩⟩,⟨⟨(R u4 Z340 4),Z3707,Z7527,(R u4 Z340 4)⟩,⟨Z1151,(R (R (R Z5278 u48 48) u87 87) u112 112),Z1151,Z1151⟩,⟨(R u68 Z1857 68),Z6537,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),Z7096,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3861,Z7660,(R u4 Z564 4)⟩,⟨(R (R Z1390 u89 89) u123 123),Z5407,(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z1998,Z6821,Z1998,Z1998⟩,⟨(R u122 (R u121 Z2973 121) 122),Z7193,(R u122 (R u121 Z2973 121) 122),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4498 u120 120),Z7769,(R u15 Z721 15)⟩,⟨Z1531,(R (R Z5625 u48 48) u112 112),Z1531,Z1531⟩,⟨Z2222,Z6922,Z2222,Z2222⟩,⟨Z3319,Z7299,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3579,Z7448,(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),(R (R Z5158 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1720,(R (R Z5822 u48 48) u112 112),Z1720,Z1720⟩,⟨(R Z2585 u58 58),Z7024,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u68 Z378 68),Z3735,Z7578,(R u68 Z378 68)⟩,⟨Z1219,(R (R Z5303 u87 87) u120 120),Z1219,Z1219⟩,⟨(R u117 Z1903 117),Z6722,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,Z7123,Z2753,Z2753⟩⟩,⟨⟨Z619,Z3885,Z7688,Z619⟩,⟨Z1418,Z5486,Z1418,Z1418⟩,⟨Z2022,Z6843,Z2022,Z2022⟩,⟨(R u57 Z3015 57),Z7220,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u112 112),(R (R Z4622 u48 48) u112 112),Z7799,(R (R Z809 u79 79) u112 112)⟩,⟨Z1557,(R (R Z5668 u106 106) u120 120),Z1557,Z1557⟩,⟨(R (R Z2289 u106 106) u112 112),Z6939,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3375,Z7339,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,Z7351,(R u1 Z8 1)⟩,⟨(R u65 Z843 65),(R (R Z4656 u48 48) u112 112),Z7805,(R u65 Z843 65)⟩,⟨Z1564,Z5686,Z1564,Z1564⟩,⟨(R (R Z2294 u106 106) u112 112),Z6944,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩⟩,⟨⟨(R u68 Z172 68),Z3586,Z7454,(R u68 Z172 68)⟩,⟨(R u117 Z1056 117),(R (R Z5172 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1735,(R (R Z5838 u48 48) u112 112),Z1735,Z1735⟩,⟨(R u122 Z2604 122),Z7032,(R u122 Z2604 122),(R u122 Z2604 122)⟩⟩,⟨⟨(R u1 Z392 1),Z3743,Z7586,(R u1 Z392 1)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5309 u87 87) u120 120),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u117 Z1913 117),Z6733,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),Z7129,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4162 u48 48) u112 112),Z7694,(R u78 Z635 78)⟩,⟨Z1427,(R (R Z5492 u48 48) u112 112),Z1427,Z1427⟩,⟨Z2027,Z6852,Z2027,Z2027⟩,⟨(R u64 Z3069 64),Z7229,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3465,Z7385,(R u65 Z26 65)⟩,⟨Z915,(R Z4678 u120 120),Z7838,Z915⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5725 u48 48) u112 112),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R (R Z2346 u105 105) u125 125),Z6967,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩⟩,⟨⟨(R u65 Z218 65),Z3633,Z7475,(R u65 Z218 65)⟩,⟨Z1101,(R (R Z5204 u87 87) u120 120),Z1101,Z1101⟩,⟨Z1791,Z5856,Z1791,Z1791⟩,⟨Z2666,Z7053,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z472 78),Z3793,Z7619,(R u78 Z472 78)⟩,⟨(R Z1311 u58 58),Z5344,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z1951,Z6758,Z1951,Z1951⟩,⟨(R u53 Z2810 53),Z7154,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4286 u48 48) u112 112),Z7727,(R u78 Z693 78)⟩,⟨Z1471,(R (R Z5552 u48 48) u112 112),Z1471,Z1471⟩,⟨(R (R Z2080 u112 112) u120 120),Z6889,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u64 Z3173 64),Z7251,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3501,Z7413,(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z966 u87 87),(R Z5065 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u64 Z1626 64),(R Z5766 u106 106),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2413,Z6989,Z2413,Z2413⟩⟩,⟨⟨(R u15 Z295 15),Z3680,Z7508,(R u15 Z295 15)⟩,⟨Z1124,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1124,Z1124⟩,⟨(R u4 Z1828 4),Z6213,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2701,Z7078,Z2701,Z2701⟩⟩,⟨⟨(R Z544 u79 79),Z3830,Z7645,(R Z544 u79 79)⟩,⟨Z1358,Z5388,Z1358,Z1358⟩,⟨Z1972,Z6791,Z1972,Z1972⟩,⟨(R u64 Z2877 64),Z7180,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4422,Z7751,(R u15 Z710 15)⟩,⟨Z1507,(R Z5583 u120 120),Z1507,Z1507⟩,⟨Z2191,Z6908,Z2191,Z2191⟩,⟨(R u64 Z3268 64),Z7279,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3546,Z7435,(R u4 Z155 4)⟩,⟨(R u68 Z1002 68),(R Z5111 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1657 u128 128),(R (R Z5800 u48 48) u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2451 u79 79) u112 112),Z7009,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨(R u4 Z351 4),Z3718,Z7553,(R u4 Z351 4)⟩,⟨Z1184,(R Z5286 u87 87),Z1184,Z1184⟩,⟨(R u68 Z1864 68),Z6557,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),Z7108,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3874,Z7665,(R u68 Z581 68)⟩,⟨Z1395,Z5417,Z1395,Z1395⟩,⟨Z2008,Z6829,Z2008,Z2008⟩,⟨(R u122 (R u121 Z2981 121) 122),Z7199,(R u122 (R u121 Z2981 121) 122),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4527 u48 48) u112 112),Z7779,(R u15 Z726 15)⟩,⟨(R u78 Z1538 78),(R (R (R Z5634 u48 48) u112 112) u120 120),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R (R Z2239 u105 105) u123 123),Z6927,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3337,Z7305,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3417,Z7357,(R u1 Z13 1)⟩,⟨Z879,(R (R (R Z4660 u48 48) u112 112) u120 120),Z7812,Z879⟩,⟨Z1568,(R (R Z5690 u48 48) u112 112),Z1568,Z1568⟩,⟨Z2316,Z6950,Z2316,Z2316⟩⟩,⟨⟨(R u1 Z176 1),Z3593,Z7458,(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),(R (R Z5176 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1744,(R (R Z5842 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2622,Z7039,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z415 65),Z3763,Z7592,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R Z5320 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1924,Z6738,Z1924,Z1924⟩,⟨(R u53 Z2762 53),Z7134,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4192 u87 87),Z7703,(R u78 Z681 78)⟩,⟨Z1438,(R Z5505 u120 120),Z1438,Z1438⟩,⟨Z2033,Z6864,Z2033,Z2033⟩,⟨(R Z3076 u58 58),Z7235,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3471,Z7393,(R u65 Z30 65)⟩,⟨Z922,Z4700,Z7849,Z922⟩,⟨(R u64 Z1613 64),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2354,Z6974,Z2354,Z2354⟩⟩,⟨⟨(R Z249 u14 14),Z3641,Z7480,(R Z249 u14 14)⟩,⟨Z1107,(R Z5214 u87 87),Z1107,Z1107⟩,⟨Z1803,(R Z5865 u120 120),Z1803,Z1803⟩,⟨Z2671,Z7058,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z499 15),Z3799,Z7625,(R u15 Z499 15)⟩,⟨(R u122 Z1330 122),Z5350,(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z1957,Z6775,Z1957,Z1957⟩,⟨(R u53 Z2820 53),Z7160,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4342 u48 48) u112 112),Z7735,(R u78 Z697 78)⟩,⟨Z1476,Z5560,Z1476,Z1476⟩,⟨(R u57 Z2089 57),Z6893,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7255,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3524,Z7421,(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,Z5075,Z970,Z970⟩,⟨Z1635,(R (R (R Z5771 u48 48) u106 106) u112 112),Z1635,Z1635⟩,⟨(R u15 Z2417 15),Z6995,(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z3686,Z7513,(R (R Z328 u79 79) u87 87)⟩,⟨Z1128,(R (R (R Z5261 u48 48) u87 87) u112 112),Z1128,Z1128⟩,⟨(R u4 Z1836 4),Z6361,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2714 u120 120),Z7084,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u4 Z551 4),Z3837,Z7649,(R u4 Z551 4)⟩,⟨Z1364,(R (R Z5397 u48 48) u112 112),Z1364,Z1364⟩,⟨Z1976,Z6800,Z1976,Z1976⟩,⟨(R u57 Z2920 57),Z7185,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4446,Z7757,(R u15 Z714 15)⟩,⟨Z1515,(R (R Z5591 u48 48) u112 112),Z1515,Z1515⟩,⟨Z2197,Z6912,Z2197,Z2197⟩,⟨(R u64 Z3275 64),Z7287,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3566,Z7439,(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R (R Z5131 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u1 Z1674 1),(R Z5812 u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7013,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z3725,Z7567,(R u68 Z365 68)⟩,⟨Z1190,(R (R (R Z5293 u48 48) u87 87) u112 112),Z1190,Z1190⟩,⟨(R u53 Z1879 53),Z6713,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),Z7114,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3878,Z7674,(R u68 Z589 68)⟩,⟨Z1401,(R (R Z5447 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2012,Z6835,Z2012,Z2012⟩,⟨(R u57 Z3002 57),Z7206,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z731 15),Z4546,Z7785,(R u15 Z731 15)⟩,⟨(R u78 Z1543 78),Z5641,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2264 u48 48),Z6932,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3352,Z7330,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3424,Z7362,(R u1 Z17 1)⟩,⟨Z888,(R (R Z4664 u48 48) u112 112),Z7823,Z888⟩,⟨(R u15 Z1572 15),(R Z5702 u120 120),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2321,Z6956,Z2321,Z2321⟩⟩,⟨⟨(R u1 Z186 1),Z3599,Z7463,(R u1 Z186 1)⟩,⟨Z1084,(R Z5188 u120 120),Z1084,Z1084⟩,⟨(R Z1763 u106 106),(R (R Z5846 u48 48) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2636,Z7043,Z2636,Z2636⟩⟩,⟨⟨Z440,Z3780,Z7599,Z440⟩,⟨Z1289,Z5329,Z1289,Z1289⟩,⟨Z1939,Z6745,Z1939,Z1939⟩,⟨(R u117 Z2787 117),Z7139,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z685 78),(R (R (R Z4228 u48 48) u87 87) u112 112),Z7713,(R u78 Z685 78)⟩,⟨Z1443,(R Z5528 u120 120),Z1443,Z1443⟩,⟨Z2053,Z6871,Z2053,Z2053⟩,⟨Z3098,Z7242,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3481,Z7400,(R u65 Z34 65)⟩,⟨Z938,(R Z4713 u120 120),Z938,Z938⟩,⟨Z1618,Z5745,Z1618,Z1618⟩,⟨(R (R Z2372 u14 14) u48 48),Z6978,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩⟩,⟨⟨(R u78 Z263 78),Z3647,Z7486,(R u78 Z263 78)⟩,⟨Z1114,(R (R (R Z5228 u48 48) u87 87) u112 112),Z1114,Z1114⟩,⟨Z1814,Z6077,Z1814,Z1814⟩,⟨Z2680,Z7069,Z2680,Z2680⟩⟩,⟨⟨Z517,Z3805,Z7635,Z517⟩,⟨Z1343,(R (R Z5366 u48 48) u112 112),Z1343,Z1343⟩,⟨Z1963,Z6782,Z1963,Z1963⟩,⟨(R u117 Z2844 117),Z7167,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4381 u106 106),Z7739,(R u78 Z701 78)⟩,⟨(R Z1497 u125 125),(R (R Z5567 u48 48) u112 112),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2143,Z6899,Z2143,Z2143⟩,⟨Z3257,Z7262,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3531,Z7426,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),(R Z5084 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1643,(R (R Z5784 u106 106) u120 120),Z1643,Z1643⟩,⟨(R u15 Z2421 15),Z6999,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨Z334,Z3691,Z7522,Z334⟩,⟨Z1137,(R (R (R (R Z5270 u48 48) u87 87) u106 106) u112 112),Z1137,Z1137⟩,⟨(R u68 Z1851 68),Z6493,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2718 u120 120),Z7089,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u4 Z560 4),Z3854,Z7656,(R u4 Z560 4)⟩,⟨Z1375,(R (R Z5401 u48 48) u112 112),Z1375,Z1375⟩,⟨Z1985,Z6809,Z1985,Z1985⟩,⟨(R u57 Z2927 57),Z7190,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4462,Z7763,(R u15 Z718 15)⟩,⟨Z1528,(R (R (R Z5610 u48 48) u106 106) u112 112),Z1528,Z1528⟩,⟨Z2212,Z6917,Z2212,Z2212⟩,⟨(R u64 (R Z3287 u48 48) 64),Z7296,(R u64 (R Z3287 u48 48) 64),(R u64 (R Z3287 u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3574,Z7445,(R u68 Z164 68)⟩,⟨(R u68 Z1016 68),(R Z5148 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1698 65),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7020,Z2576,Z2576⟩⟩,⟨⟨(R u68 Z372 68),Z3730,Z7574,(R u68 Z372 68)⟩,⟨Z1203,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1203,Z1203⟩,⟨(R u53 Z1891 53),Z6718,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2745 117),Z7119,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z599,Z3882,Z7682,Z599⟩,⟨Z1410,(R (R Z5474 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2018,Z6840,Z2018,Z2018⟩,⟨(R u57 Z3012 57),Z7216,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z4576 u106 106) u120 120),Z7791,(R (R Z784 u14 14) u48 48)⟩,⟨Z1553,(R Z5659 u120 120),Z1553,Z1553⟩,⟨(R Z2268 u48 48),Z6936,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3359,Z7335,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3430,Z7367,(R u65 Z22 65)⟩,⟨Z903,(R (R Z4668 u48 48) u112 112),Z7830,Z903⟩,⟨Z1586,(R (R (R Z5710 u48 48) u106 106) u112 112),Z1586,Z1586⟩,⟨Z2336,Z6961,Z2336,Z2336⟩⟩,⟨⟨(R u65 Z208 65),Z3619,Z7468,(R u65 Z208 65)⟩,⟨Z1091,(R Z5194 u87 87),Z1091,Z1091⟩,⟨Z1787,(R (R Z5850 u48 48) u112 112),Z1787,Z1787⟩,⟨(R (R Z2660 u113 113) u123 123),Z7048,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨(R Z462 u14 14),Z3786,Z7603,(R Z462 u14 14)⟩,⟨Z1300,Z5339,Z1300,Z1300⟩,⟨Z1946,Z6753,Z1946,Z1946⟩,⟨Z2806,Z7143,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z689 78),(R Z4248 u87 87),Z7720,(R u78 Z689 78)⟩,⟨Z1447,Z5539,Z1447,Z1447⟩,⟨Z2060,Z6884,Z2060,Z2060⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7246,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3493,Z7405,(R u4 (R u1 Z39 1) 4)⟩,⟨Z943,Z4722,Z943,Z943⟩,⟨(R u64 Z1622 64),(R Z5749 u120 120),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u78 Z2394 78),Z6983,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨Z277,Z3671,Z7501,Z277⟩,⟨Z1118,(R Z5235 u87 87),Z1118,Z1118⟩,⟨Z1818,Z6193,Z1818,Z1818⟩,⟨Z2691,Z7073,Z2691,Z2691⟩⟩,⟨⟨Z535,Z3823,Z7640,Z535⟩,⟨Z1348,(R (R Z5378 u106 106) u120 120),Z1348,Z1348⟩,⟨Z1968,Z6787,Z1968,Z1968⟩,⟨(R u64 Z2868 64),Z7176,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4404,Z7745,(R u15 Z706 15)⟩,⟨Z1501,(R (R Z5571 u48 48) u112 112),Z1501,Z1501⟩,⟨Z2154,Z6904,Z2154,Z2154⟩,⟨(R (R Z3261 u125 125) u128 128),Z7268,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3539,Z7430,(R u4 Z151 4)⟩,⟨(R u4 Z987 4),Z5102,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1653,(R (R Z5796 u48 48) u112 112),Z1653,Z1653⟩,⟨Z2444,Z7004,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z341 4),Z3710,Z7528,(R u4 Z341 4)⟩,⟨Z1153,(R (R Z5281 u87 87) u120 120),Z1153,Z1153⟩,⟨(R u68 Z1859 68),Z6541,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),Z7097,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3862,Z7661,(R u4 Z566 4)⟩,⟨(R (R Z1391 u89 89) u123 123),(R Z5408 u120 120),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2001,Z6823,Z2001,Z2001⟩,⟨(R u122 (R u121 Z2974 121) 122),Z7194,(R u122 (R u121 Z2974 121) 122),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨(R u15 Z722 15),Z4506,Z7771,(R u15 Z722 15)⟩,⟨(R u78 Z1532 78),(R Z5628 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2224,Z6923,Z2224,Z2224⟩,⟨Z3321,Z7301,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3581,Z7449,(R u68 Z168 68)⟩,⟨(R u53 Z1030 53),Z5163,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1724,Z5826,Z1724,Z1724⟩,⟨Z2598,Z7025,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z379 68),Z3737,Z7579,(R u68 Z379 68)⟩,⟨Z1222,(R Z5305 u87 87),Z1222,Z1222⟩,⟨(R u117 Z1905 117),Z6725,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),Z7124,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3886,Z7689,(R u78 Z631 78)⟩,⟨Z1419,(R (R Z5488 u48 48) u112 112),Z1419,Z1419⟩,⟨Z2023,Z6844,Z2023,Z2023⟩,⟨Z3024,Z7221,Z3024,Z3024⟩⟩,⟨⟨Z811,(R (R Z4623 u48 48) u112 112),Z7800,Z811⟩,⟨Z1558,(R Z5670 u106 106),Z1558,Z1558⟩,⟨(R (R Z2290 u106 106) u112 112),Z6940,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3376,Z7340,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,Z7353,(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4657 u48 48) u112 112) u120 120),Z7806,(R u65 Z849 65)⟩,⟨(R u15 Z1565 15),(R (R Z5687 u48 48) u112 112),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2295,Z6947,Z2295,Z2295⟩⟩,⟨⟨(R u68 Z173 68),Z3587,Z7455,(R u68 Z173 68)⟩,⟨(R u117 Z1058 117),(R (R Z5173 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1736,(R (R (R Z5839 u48 48) u112 112) u120 120),Z1736,Z1736⟩,⟨(R u122 Z2606 122),Z7034,(R u122 Z2606 122),(R u122 Z2606 122)⟩⟩,⟨⟨(R u1 Z395 1),Z3746,Z7588,(R u1 Z395 1)⟩,⟨(R (R Z1233 u87 87) u120 120),(R Z5312 u87 87),(R (R Z1233 u87 87) u120 120),(R (R Z1233 u87 87) u120 120)⟩,⟨(R u117 Z1914 117),Z6734,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),Z7131,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4164 u48 48) u112 112),Z7699,(R Z651 u79 79)⟩,⟨Z1429,(R (R Z5493 u48 48) u112 112),Z1429,Z1429⟩,⟨Z2028,Z6860,Z2028,Z2028⟩,⟨(R u64 Z3070 64),Z7231,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3467,Z7386,(R u65 Z27 65)⟩,⟨Z916,(R Z4680 u120 120),Z7840,Z916⟩,⟨Z1606,Z5730,Z1606,Z1606⟩,⟨(R (R Z2347 u105 105) u125 125),Z6971,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩⟩,⟨⟨(R u65 Z219 65),Z3635,Z7476,(R u65 Z219 65)⟩,⟨Z1103,(R Z5206 u87 87),Z1103,Z1103⟩,⟨Z1796,(R Z5859 u120 120),Z1796,Z1796⟩,⟨Z2667,Z7055,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z478 78),Z3794,Z7620,(R u78 Z478 78)⟩,⟨(R Z1313 u58 58),(R (R Z5345 u48 48) u112 112),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z1952,Z6760,Z1952,Z1952⟩,⟨(R u53 Z2817 53),Z7155,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4288 u48 48) u112 112),Z7728,(R u78 Z694 78)⟩,⟨Z1472,(R Z5555 u120 120),Z1472,Z1472⟩,⟨(R (R Z2081 u112 112) u120 120),Z6890,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u64 Z3174 64),Z7252,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3505,Z7414,(R u4 (R u1 Z89 1) 4)⟩,⟨Z967,(R (R (R Z5066 u48 48) u87 87) u112 112),Z967,Z967⟩,⟨Z1627,(R (R (R Z5768 u48 48) u106 106) u112 112),Z1627,Z1627⟩,⟨(R u15 Z2414 15),Z6990,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R u15 Z296 15),Z3682,Z7509,(R u15 Z296 15)⟩,⟨Z1125,(R (R Z5254 u87 87) u120 120),Z1125,Z1125⟩,⟨(R u4 Z1831 4),Z6253,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2706,Z7079,Z2706,Z2706⟩⟩,⟨⟨(R Z545 u79 79),Z3832,Z7646,(R Z545 u79 79)⟩,⟨Z1359,(R (R Z5390 u48 48) u112 112),Z1359,Z1359⟩,⟨Z1973,Z6795,Z1973,Z1973⟩,⟨Z2878,Z7182,Z2878,Z2878⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4441 u48 48) u112 112),Z7752,(R u15 Z711 15)⟩,⟨Z1509,Z5586,Z1509,Z1509⟩,⟨Z2194,Z6909,Z2194,Z2194⟩,⟨(R u64 Z3269 64),Z7280,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3548,Z7436,(R u4 Z156 4)⟩,⟨(R u68 Z1004 68),Z5114,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1658 u128 128),(R (R Z5801 u48 48) u112 112),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2452 u79 79) u112 112),Z7010,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩⟩,⟨⟨(R u4 Z352 4),Z3719,Z7557,(R u4 Z352 4)⟩,⟨Z1185,(R (R Z5288 u87 87) u120 120),Z1185,Z1185⟩,⟨Z1865,Z6561,Z1865,Z1865⟩,⟨(R u53 Z2732 53),Z7109,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3875,Z7668,(R u68 Z583 68)⟩,⟨Z1396,(R (R Z5424 u48 48) u112 112),Z1396,Z1396⟩,⟨Z2009,Z6830,Z2009,Z2009⟩,⟨(R u122 (R Z2998 u106 106) 122),Z7200,(R u122 (R Z2998 u106 106) 122),(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4528 u48 48) u112 112),Z7780,(R u15 Z728 15)⟩,⟨(R u78 Z1540 78),(R (R Z5635 u48 48) u112 112),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R (R Z2241 u105 105) u123 123),Z6928,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3339,Z7308,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3418,Z7358,(R u1 Z14 1)⟩,⟨Z882,(R (R Z4661 u48 48) u112 112),Z7813,Z882⟩,⟨(R u15 Z1569 15),(R (R Z5691 u48 48) u112 112),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2318,Z6951,Z2318,Z2318⟩⟩,⟨⟨(R u1 Z180 1),Z3594,Z7459,(R u1 Z180 1)⟩,⟨(R Z1070 u87 87),(R (R Z5177 u48 48) u112 112),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1760 u106 106),(R (R (R Z5843 u48 48) u112 112) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2623,Z7040,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z418 65),Z3775,Z7593,(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5325,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1935,Z6740,Z1935,Z1935⟩,⟨(R u53 Z2763 53),Z7135,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4202 u87 87),Z7706,(R u78 Z682 78)⟩,⟨Z1439,Z5509,Z1439,Z1439⟩,⟨Z2040,Z6867,Z2040,Z2040⟩,⟨(R u122 Z3092 122),Z7236,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,Z7395,(R u65 Z31 65)⟩,⟨Z928,Z4704,Z928,Z928⟩,⟨Z1614,(R (R Z5735 u48 48) u112 112),Z1614,Z1614⟩,⟨Z2356,Z6975,Z2356,Z2356⟩⟩,⟨⟨(R Z250 u14 14),Z3642,Z7481,(R Z250 u14 14)⟩,⟨Z1108,(R (R (R Z5215 u48 48) u87 87) u112 112),Z1108,Z1108⟩,⟨Z1805,(R Z5871 u120 120),Z1805,Z1805⟩,⟨Z2672,Z7062,Z2672,Z2672⟩⟩,⟨⟨(R u15 Z500 15),Z3800,Z7627,(R u15 Z500 15)⟩,⟨(R u122 Z1334 122),(R (R Z5356 u48 48) u112 112),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z1959,Z6779,Z1959,Z1959⟩,⟨(R u53 Z2821 53),Z7161,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4343 u48 48) u112 112),Z7736,(R u78 Z698 78)⟩,⟨Z1487,(R Z5562 u120 120),Z1487,Z1487⟩,⟨(R u57 Z2095 57),Z6895,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3211,Z7259,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3527,Z7423,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),Z5080,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1637,(R (R (R Z5772 u48 48) u106 106) u112 112),Z1637,Z1637⟩,⟨Z2418,Z6996,Z2418,Z2418⟩⟩,⟨⟨(R Z329 u79 79),Z3688,Z7516,(R Z329 u79 79)⟩,⟨Z1130,(R (R Z5264 u87 87) u120 120),Z1130,Z1130⟩,⟨(R u4 Z1837 4),Z6409,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2715 u120 120),Z7085,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u4 Z554 4),Z3839,Z7650,(R u4 Z554 4)⟩,⟨Z1367,(R (R Z5398 u48 48) u112 112),Z1367,Z1367⟩,⟨Z1977,Z6803,Z1977,Z1977⟩,⟨(R u57 Z2921 57),Z7186,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z715 15),Z4450,Z7759,(R u15 Z715 15)⟩,⟨Z1518,(R (R Z5601 u48 48) u112 112),Z1518,Z1518⟩,⟨Z2198,Z6913,Z2198,Z2198⟩,⟨(R u64 Z3277 64),Z7288,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3568,Z7441,(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R Z5134 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1680,(R Z5813 u120 120),Z1680,Z1680⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7014,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z3726,Z7568,(R u68 Z366 68)⟩,⟨Z1191,(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),Z1191,Z1191⟩,⟨(R u53 Z1883 53),Z6714,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2740 117),Z7115,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3879,Z7675,(R u68 Z590 68)⟩,⟨Z1405,(R (R Z5457 u48 48) u112 112),Z1405,Z1405⟩,⟨Z2013,Z6836,Z2013,Z2013⟩,⟨(R u57 Z3003 57),Z7211,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z758,(R (R (R Z4562 u48 48) u106 106) u112 112),Z7787,Z758⟩,⟨(R u78 Z1545 78),Z5645,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2265 u48 48),Z6933,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3353,Z7332,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3425,Z7363,(R u1 Z18 1)⟩,⟨Z895,(R (R Z4665 u48 48) u112 112),Z7824,Z895⟩,⟨(R u15 Z1573 15),(R Z5704 u120 120),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2323,Z6957,Z2323,Z2323⟩⟩,⟨⟨(R u65 Z202 65),Z3602,Z7464,(R u65 Z202 65)⟩,⟨Z1087,(R Z5189 u120 120),Z1087,Z1087⟩,⟨(R Z1764 u106 106),(R (R (R Z5847 u48 48) u112 112) u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2639,Z7044,Z2639,Z2639⟩⟩,⟨⟨Z450,Z3782,Z7600,Z450⟩,⟨Z1291,(R (R Z5333 u48 48) u112 112),Z1291,Z1291⟩,⟨Z1942,Z6746,Z1942,Z1942⟩,⟨(R u117 Z2788 117),Z7140,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4238 u87 87) u120 120),Z7715,(R u78 Z686 78)⟩,⟨Z1444,Z5531,Z1444,Z1444⟩,⟨(R Z2055 u48 48),Z6872,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3103 u123 123) u128 128),Z7243,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3488,Z7401,(R u4 (R u1 Z36 1) 4)⟩,⟨Z940,(R Z4714 u120 120),Z940,Z940⟩,⟨(R u64 Z1619 64),Z5746,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2382,Z6979,Z2382,Z2382⟩⟩,⟨⟨(R u78 Z268 78),Z3649,Z7491,(R u78 Z268 78)⟩,⟨Z1115,(R (R Z5231 u87 87) u120 120),Z1115,Z1115⟩,⟨Z1815,Z6079,Z1815,Z1815⟩,⟨Z2681,Z7070,Z2681,Z2681⟩⟩,⟨⟨Z522,Z3806,Z7637,Z522⟩,⟨Z1344,(R Z5369 u120 120),Z1344,Z1344⟩,⟨Z1964,Z6783,Z1964,Z1964⟩,⟨(R u117 Z2846 117),Z7168,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4393 u48 48) u112 112),Z7742,(R u78 Z702 78)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R (R Z5568 u48 48) u112 112) u120 120),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2147,Z6901,Z2147,Z2147⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7263,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3534,Z7427,(R u4 Z145 4)⟩,⟨(R u4 Z982 4),Z5086,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1644,(R (R Z5785 u106 106) u120 120),Z1644,Z1644⟩,⟨Z2438,Z7001,Z2438,Z2438⟩⟩,⟨⟨(R u4 Z335 4),Z3692,Z7525,(R u4 Z335 4)⟩,⟨Z1146,(R (R (R Z5273 u87 87) u106 106) u120 120),Z1146,Z1146⟩,⟨(R u68 Z1853 68),Z6533,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z7091,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3856,Z7657,(R u4 Z561 4)⟩,⟨Z1384,(R (R Z5402 u48 48) u112 112),Z1384,Z1384⟩,⟨Z1986,Z6819,Z1986,Z1986⟩,⟨(R u57 Z2928 57),Z7191,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z719 15),(R (R Z4486 u48 48) u112 112),Z7764,(R u15 Z719 15)⟩,⟨(R u78 Z1529 78),(R Z5615 u106 106),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2215,Z6920,Z2215,Z2215⟩,⟨(R u64 (R Z3289 u48 48) 64),Z7297,(R u64 (R Z3289 u48 48) 64),(R u64 (R Z3289 u48 48) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3575,Z7446,(R u68 Z165 68)⟩,⟨Z1018,(R (R (R Z5150 u48 48) u106 106) u112 112),Z1018,Z1018⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5820 u48 48) u112 112),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R Z2581 u58 58),Z7022,(R Z2581 u58 58),(R Z2581 u58 58)⟩⟩,⟨⟨(R u68 Z373 68),Z3732,Z7575,(R u68 Z373 68)⟩,⟨Z1207,(R Z5298 u87 87),Z1207,Z1207⟩,⟨Z1893,Z6719,Z1893,Z1893⟩,⟨(R u117 Z2751 117),Z7120,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u15 Z615 15),Z3883,Z7683,(R u15 Z615 15)⟩,⟨Z1415,Z5479,Z1415,Z1415⟩,⟨Z2020,Z6841,Z2020,Z2020⟩,⟨(R u57 Z3013 57),Z7217,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z796 78),(R (R Z4594 u48 48) u112 112),Z7792,(R u78 Z796 78)⟩,⟨Z1555,Z5661,Z1555,Z1555⟩,⟨Z2276,Z6937,Z2276,Z2276⟩,⟨Z3372,Z7337,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,Z7368,(R u65 Z23 65)⟩,⟨Z911,(R (R Z4670 u48 48) u112 112),Z7833,Z911⟩,⟨Z1592,(R (R Z5713 u106 106) u120 120),Z1592,Z1592⟩,⟨(R (R Z2342 u105 105) u125 125),Z6962,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩⟩,⟨⟨(R u65 Z212 65),Z3620,Z7471,(R u65 Z212 65)⟩,⟨Z1093,(R Z5197 u87 87),Z1093,Z1093⟩,⟨Z1788,(R (R Z5851 u48 48) u112 112),Z1788,Z1788⟩,⟨(R (R Z2661 u113 113) u123 123),Z7049,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨Z464,Z3787,Z7607,Z464⟩,⟨Z1302,Z5340,Z1302,Z1302⟩,⟨Z1947,Z6754,Z1947,Z1947⟩,⟨(R u53 Z2807 53),Z7145,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4251 u87 87),Z7721,(R u78 Z690 78)⟩,⟨Z1450,Z5540,Z1450,Z1450⟩,⟨(R (R Z2077 u112 112) u120 120),Z6885,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7248,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3495,Z7408,(R u68 (R u65 Z62 65) 68)⟩,⟨Z952,Z4731,Z952,Z952⟩,⟨Z1623,(R (R (R Z5754 u48 48) u106 106) u112 112),Z1623,Z1623⟩,⟨(R (R Z2395 u106 106) u112 112),Z6984,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩⟩,⟨⟨Z281,Z3674,Z7502,Z281⟩,⟨Z1120,(R (R (R Z5240 u48 48) u87 87) u112 112),Z1120,Z1120⟩,⟨(R u4 Z1822 4),Z6195,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2692,Z7074,Z2692,Z2692⟩⟩,⟨⟨(R Z540 u79 79),Z3826,Z7641,(R Z540 u79 79)⟩,⟨Z1349,(R (R Z5383 u48 48) u112 112),Z1349,Z1349⟩,⟨Z1969,Z6788,Z1969,Z1969⟩,⟨(R u64 Z2873 64),Z7177,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4406 u120 120),Z7746,(R u15 Z707 15)⟩,⟨Z1502,Z5576,Z1502,Z1502⟩,⟨(R Z2157 u58 58),Z6905,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7272,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3540,Z7431,(R u4 Z152 4)⟩,⟨(R u4 Z989 4),(R Z5105 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1654 u128 128),(R (R Z5797 u48 48) u112 112),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2448 u112 112),Z7005,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3712,Z7535,(R u4 Z345 4)⟩,⟨Z1154,(R Z5283 u87 87),Z1154,Z1154⟩,⟨(R u68 Z1860 68),Z6545,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2727 53),Z7098,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3866,Z7662,(R u68 Z574 68)⟩,⟨(R Z1392 u123 123),Z5410,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2002,Z6825,Z2002,Z2002⟩,⟨(R u122 (R u121 Z2976 121) 122),Z7196,(R u122 (R u121 Z2976 121) 122),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨(R u15 Z723 15),Z4509,Z7772,(R u15 Z723 15)⟩,⟨(R u78 Z1534 78),Z5630,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2233,Z6924,Z2233,Z2233⟩,⟨Z3323,Z7302,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3582,Z7450,(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),(R (R Z5165 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1726,Z5830,Z1726,Z1726⟩,⟨(R u122 Z2600 122),Z7027,(R u122 Z2600 122),(R u122 Z2600 122)⟩⟩,⟨⟨Z384,Z3738,Z7582,Z384⟩,⟨(R Z1229 u87 87),(R Z5306 u87 87),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u117 Z1907 117),Z6728,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),Z7125,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3891,Z7691,(R u78 Z632 78)⟩,⟨Z1420,(R (R Z5489 u48 48) u112 112),Z1420,Z1420⟩,⟨Z2024,Z6845,Z2024,Z2024⟩,⟨Z3052,Z7223,Z3052,Z3052⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4624 u48 48) u112 112),Z7801,(R u1 Z814 1)⟩,⟨(R u15 Z1559 15),(R Z5671 u106 106),(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6941,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3378,Z7341,Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40373 ok40373)
