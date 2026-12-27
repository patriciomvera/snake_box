import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s22686 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15436144742) (lf 155653) (lf 155653)) (node (lf 10920940896786378440740) (lf 1022401787874983958) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8781650092566125297862) (lf 7674701301061115166742) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2056403)) (node (node (lf 10403045515) (lf 1035926877858742324) (lf 10403045515) (lf 10403045515)) (node (lf 101717107859607) (lf 1022408385884373028) (lf 101717107859607) (lf 101717107859607)) (lf 135804250415255) (lf 3514795)) (node (node (lf 118209782161559) (lf 8486529212276024311894) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325151) (lf 972885278296047684) (lf 17114325151) (lf 17114325151)) (lf 140202699579599) (lf 3391803)) (node (node (lf 52231030448159) (lf 1022425976460066828) (lf 52231030448159) (lf 52231030448159)) (node (lf 5973352521) (lf 7305604285601620901902) (lf 5973352521) (lf 5973352521)) (lf 15638249700) (lf 3342697))) (node (node (node (lf 1597579) (lf 927828389891768350) (lf 1597579) (lf 1597579)) (node (lf 1564815) (lf 1022435872735952918) (lf 1564815) (lf 1564815)) (node (lf 1728595) (lf 8560181047596826542106) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 9961593097067841052678) (lf 12214730806) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 66524279136309) (lf 1022420480646676518) (lf 66524279136309) (lf 66524279136309)) (lf 12691900403601361141784) (lf 3260687)) (node (node (lf 3825410069) (lf 1144039658134306916) (lf 3825410069) (lf 3825410069)) (node (lf 13624729795) (lf 114355853819984) (lf 13624729795) (lf 13624729795)) (lf 811043) (lf 3227975)) (node (node (lf 105014031999119) (lf 124804099473422) (lf 105014031999119) (lf 105014031999119)) (node (lf 6107553867) (lf 7674701296663068655630) (lf 6107553867) (lf 6107553867)) (lf 1941675) (lf 3252619))) (node (node (node (lf 319495) (lf 927828392710619166) (lf 319495) (lf 319495)) (node (lf 31339638579221) (lf 1022424877887946778) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076869) (lf 114355383959584) (lf 51133264076869) (lf 51133264076869)) (lf 8121131097)) (node (node (lf 10134659219) (lf 119860458373196) (lf 10134659219) (lf 10134659219)) (node (lf 94905178115550791936065562) (lf 1022424879901212728) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 9224371956382669815962) (lf 3408159)) (node (node (lf 50031738707979) (lf 137999044861978) (lf 50031738707979) (lf 50031738707979)) (node (lf 125907840344261) (lf 7231790286609372577804) (lf 125907840344261) (lf 125907840344261)) (lf 9003074085041039229124) (lf 3424599)) (node (node (lf 11208532131) (lf 1022435872199081998) (lf 11208532131) (lf 11208532131)) (node (lf 51132458639373) (lf 8560145015501272629268) (lf 51132458639373) (lf 51132458639373)) (lf 15906668748) (lf 954849991347306526))) (node (node (node (lf 598057) (lf 139648580960286) (lf 598057) (lf 598057)) (node (lf 9002857885867424759972) (lf 104460248924192) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098997070630109332) (lf 8560181064089500958776) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 140204310388959)) (node (node (lf 14295408787) (lf 8412679184486756958292) (lf 14295408787) (lf 14295408787)) (node (lf 1548469) (lf 103360737542204) (lf 1548469) (lf 1548469)) (lf 12913288357382309134366) (lf 3457321)) (node (node (lf 103364428988556) (lf 1022401787203895308) (lf 103364428988556) (lf 103364428988556)) (node (lf 127007083520195) (lf 5534689832924518449166) (lf 127007083520195) (lf 127007083520195)) (lf 9076870067985174806694) (lf 3244381)) (node (node (lf 1368103) (lf 1022418280415428628) (lf 1368103) (lf 1368103)) (node (lf 44535523139599) (lf 1044917583901622294) (lf 44535523139599) (lf 44535523139599)) (lf 974947) (lf 12483354682)))) (node (node (node (node (lf 155659) (lf 1106032) (lf 155659) (lf 155659)) (node (lf 1532075) (lf 1022407285433204758) (lf 1532075) (lf 1532075)) (node (lf 8781650092566125265038) (lf 8191237156723686408214) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1728691)) (node (node (lf 1155085) (lf 1144013269855240244) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 1022420480512458788) (lf 105015642742935) (lf 105015642742935)) (lf 9076798002144061571270) (lf 3227913)) (node (node (lf 118209782210711) (lf 1144031961552912470) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325179) (lf 999906876060319812) (lf 17114325179) (lf 17114325179)) (lf 9371950412022486253726) (lf 3522875)) (node (node (lf 34636696870927) (lf 76972458475532) (lf 34636696870927) (lf 34636696870927)) (node (lf 14027399367) (lf 855761998686978062) (lf 14027399367) (lf 14027399367)) (lf 15638233288) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 7896017198347805163550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959857203) (lf 1044917583902171158) (lf 3959857203) (lf 3959857203)) (node (lf 6107586627) (lf 972878680487821344) (lf 6107586627) (lf 6107586627)) (lf 8121147447)) (node (node (lf 1140973581) (lf 113262180548666) (lf 1140973581) (lf 1140973581)) (node (lf 94300641405253634983526424) (lf 1022425978204897318) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 14564368585) (lf 3195157)) (node (node (lf 5973155865) (lf 126451891175526) (lf 5973155865) (lf 5973155865)) (node (lf 1613893) (lf 118753900331096) (lf 1613893) (lf 1613893)) (lf 1859747) (lf 3375437)) (node (node (lf 855771350710796430) (lf 1022408384407977998) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14698520779) (lf 6789077440436839301140) (lf 14698520779) (lf 14698520779)) (lf 1859787) (lf 3187075))) (node (node (node (lf 1368199) (lf 963857189729648670) (lf 1368199) (lf 1368199)) (node (lf 33538661720085) (lf 84669039869978) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400632900) (lf 8560118002699601379364) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66527500640313)) (node (node (lf 14161207443) (lf 13691125836) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 972878681226281016) (lf 105015911276699) (lf 105015911276699)) (lf 191321265045580) (lf 3277089)) (node (node (lf 12550660251) (lf 138001326563388) (lf 12550660251) (lf 12550660251)) (node (lf 8412634141899923931268) (lf 6051207673089068548108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9003074083391570215076) (lf 3178841)) (node (node (lf 8338730055520019054755) (lf 1044913185855660046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 112713566560397) (lf 7010456384819777716246) (lf 112713566560397) (lf 112713566560397)) (lf 8523735143) (lf 86870479208478))) (node (node (node (lf 1253509) (lf 139646433361964) (lf 1253509) (lf 1253509)) (node (lf 9002857885867424645268) (lf 108858295500832) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1044939574134669374) (lf 1761367) (lf 1761367)) (lf 1148555360443678910)) (node (node (lf 7822230218758660702340) (lf 8412697198885266473044) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 69823216705567) (lf 882809987213590590) (lf 69823216705567) (lf 69823216705567)) (lf 14967070879) (lf 3424565)) (node (node (lf 103364428988556) (lf 1022407284762116108) (lf 103364428988556) (lf 103364428988556)) (node (lf 8486430125394151096454) (lf 8559955861018387841038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 57731273498697) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 882786897469407252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 52232104501263) (lf 8560027923010472411158) (lf 52232104501263) (lf 52232104501263)) (lf 811059) (lf 963886877416013908)))) (node (node (node (node (lf 1138821) (lf 1089656) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 846759199962005526) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434569) (lf 855768595756744730) (lf 62127843434569) (lf 62127843434569)) (lf 8121131093)) (node (node (lf 13758472331) (lf 116560447045686) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925158) (lf 1022424878559035428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076798002144061472918) (lf 3178765)) (node (node (lf 7896026205551489900678) (lf 126458467762266) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564861) (lf 1022431477910601798) (lf 1564861) (lf 1564861)) (lf 1818840) (lf 3547567)) (node (node (lf 52228882882575) (lf 1044959917515800588) (lf 52228882882575) (lf 52228882882575)) (node (lf 14564270277) (lf 999877188910317582) (lf 14564270277) (lf 14564270277)) (lf 909355) (lf 3457393))) (node (node (node (lf 565253) (lf 8486322015906839314462) (lf 565253) (lf 565253)) (node (lf 12148170915) (lf 738675007928172570) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 972881979022753824) (lf 14295916691) (lf 14295916691)) (lf 7986798679)) (node (node (lf 5435957261) (lf 8486529196882861523002) (lf 5435957261) (lf 5435957261)) (node (lf 12416639129) (lf 1022439172344627238) (lf 12416639129) (lf 12416639129)) (lf 52233044189211) (lf 3326229)) (node (node (lf 12416393365) (lf 1144040757646000230) (lf 12416393365) (lf 12416393365)) (node (lf 55531042086981) (lf 127558583386204) (lf 55531042086981) (lf 55531042086981)) (lf 107598678076773038304280612) (lf 3457359)) (node (node (lf 999903581552427150) (lf 1022420479036063758) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13893197963) (lf 828743699054985236) (lf 13893197963) (lf 13893197963)) (lf 1941613) (lf 3383707))) (node (node (node (lf 139269) (lf 8486529181489698734110) (lf 139269) (lf 139269)) (node (lf 101716973740197) (lf 90166597550112) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530389) (lf 6936804525309719674918) (lf 119311307530389) (lf 119311307530389)) (lf 1007675)) (node (node (lf 1220629) (lf 8412679181188222074958) (lf 1220629) (lf 1220629)) (node (lf 9224218816401005428890) (lf 1044959920468590648) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 52232909938719) (lf 3195173)) (node (node (lf 12550627467) (lf 138003205611608) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 828739301008474124) (lf 1630279) (lf 1630279)) (lf 108203214782563847118798886) (lf 3293529)) (node (node (lf 88253503491431971867082756) (lf 693635713119502356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886822541) (lf 8559982887014198624278) (lf 130305886822541) (lf 130305886822541)) (lf 16040911055) (lf 10604306462))) (node (node (node (lf 1138699) (lf 8043744285419708792884) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 118753900298272) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232641372183) (lf 8560226107782356140102) (lf 52232641372183) (lf 52232641372183)) (lf 8523817073)) (node (node (lf 47832447049751) (lf 1035944470044786772) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564859) (lf 1022431477373730878) (lf 1564859) (lf 1564859)) (lf 17114587343) (lf 3522871)) (node (node (lf 18144022454287) (lf 1022418279878557708) (lf 18144022454287) (lf 18144022454287)) (node (lf 1646665) (lf 6789077437138304417806) (lf 1646665) (lf 1646665)) (lf 66528037642341) (lf 3408231)) (node (node (lf 15503646887) (lf 1022431474555158548) (lf 15503646887) (lf 15503646887)) (node (lf 114912858300615) (lf 7010591492808599076886) (lf 114912858300615) (lf 114912858300615)) (lf 2056437) (lf 1026938371845161046)))) (node (node (node (node (lf 1335431) (lf 17046741118) (lf 1335431) (lf 1335431)) (node (lf 1400975) (lf 891795196235792406) (lf 1400975) (lf 1400975)) (node (lf 14027448525) (lf 7969822186842263846938) (lf 14027448525) (lf 14027448525)) (lf 7852433461)) (node (node (lf 43432789794827) (lf 1026920778652483638) (lf 43432789794827) (lf 43432789794827)) (node (lf 9076653868811560468630) (lf 1044925280483565604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66526426882121) (lf 3326221)) (node (node (lf 2214797335) (lf 1035953266674679908) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 1022439174492110918) (lf 4765294659) (lf 4765294659)) (lf 1859683) (lf 3293509)) (node (node (lf 105014032031895) (lf 1022399588314824718) (lf 105014032031895) (lf 105014032031895)) (node (lf 15638143177) (lf 7010591488410552565774) (lf 15638143177) (lf 15638143177)) (lf 109412288176133264657432618) (lf 3424627))) (node (node (node (lf 1613957) (lf 102265185058846) (lf 1613957) (lf 1613957)) (node (lf 12282388627) (lf 828747000475746330) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 107758314094624) (lf 14698569923) (lf 14698569923)) (lf 17114783927)) (node (node (lf 1812111379) (lf 12483231802) (lf 1812111379) (lf 1812111379)) (node (lf 34638710399003) (lf 1022420481854636088) (lf 34638710399003) (lf 34638710399003)) (lf 1126021967331868874) (lf 3277079)) (node (node (lf 1269787) (lf 17046683768) (lf 1269787) (lf 1269787)) (node (lf 97926681115943860034904068) (lf 639588115048153100) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 134705812644037) (lf 3244369)) (node (node (lf 158331889238032) (lf 891790798189281294) (lf 158331889238032) (lf 158331889238032)) (node (lf 1679437) (lf 1044916484389994516) (lf 1679437) (lf 1679437)) (lf 7315693645) (lf 3506559))) (node (node (node (lf 335889) (lf 126454441230366) (lf 335889) (lf 335889)) (node (lf 101716973625493) (lf 101161713991712) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 7674701309857208188966) (lf 134704738771093) (lf 134704738771093)) (lf 2089087)) (node (node (lf 10182981044251920580612) (lf 13825343566) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 173726931304500) (lf 1022424880169648188) (lf 173726931304500) (lf 173726931304500)) (lf 69825364418639) (lf 3227943)) (node (node (lf 10403094669) (lf 1022398488668962828) (lf 10403094669) (lf 10403094669)) (node (lf 98531217785703672605851654) (lf 8560027917512914272268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407143297191) (lf 3473755)) (node (node (lf 125355399856260) (lf 738671709393289236) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062963875027697804) (lf 936831191234117654) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1958095) (lf 954863185486839862))) (node (node (node (lf 9597722763) (lf 8486529193584326639668) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730988573316399126) (lf 122052435230752) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 119311441748119) (lf 3260675)) (node (node (lf 84023517546408279848181766) (lf 14227996756) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819292319) (lf 1044959920871243838) (lf 12819292319) (lf 12819292319)) (lf 140202699612375) (lf 3277113)) (node (node (lf 34636831121431) (lf 1022421578413490188) (lf 34636831121431) (lf 34636831121431)) (node (lf 7047028807) (lf 8191029986742780477454) (lf 7047028807) (lf 7047028807)) (lf 66528037642313) (lf 3178857)) (node (node (lf 7046766631) (lf 1022439171136667668) (lf 7046766631) (lf 7046766631)) (node (lf 131406606508239) (lf 8560117995003019984918) (lf 131406606508239) (lf 131406606508239)) (lf 2023651) (lf 1035953267547095140))))) (node (node (node (node (node (lf 286725) (lf 917509) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 82470016122902) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 855766398747000854) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2056371)) (node (node (lf 11476885643) (lf 1035926878395613236) (lf 11476885643) (lf 11476885643)) (node (lf 135802102669463) (lf 828752498033885220) (lf 135802102669463) (lf 135802102669463)) (lf 118211661586583) (lf 3383707)) (node (node (lf 100615985488019) (lf 1026938370838528086) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325111) (lf 1022435875822960708) (lf 12819325111) (lf 12819325111)) (lf 122609976598687) (lf 3440955)) (node (node (lf 17044242358287) (lf 1022431474018287628) (lf 17044242358287) (lf 17044242358287)) (node (lf 7047094345) (lf 8191048001141289992206) (lf 7047094345) (lf 7047094345)) (lf 128108541542600) (lf 3359083))) (node (node (node (lf 1335443) (lf 10603560990) (lf 1335443) (lf 1335443)) (node (lf 1958031) (lf 82470016614422) (lf 1958031) (lf 1958031)) (node (lf 5839167571) (lf 8560226083593100328986) (lf 5839167571) (lf 5839167571)) (lf 8523817079)) (node (node (lf 10671480971) (lf 12214796342) (lf 10671480971) (lf 10671480971)) (node (lf 66524279136297) (lf 882796793074057254) (lf 66524279136297) (lf 66524279136297)) (lf 14564384981) (lf 3293455)) (node (node (lf 5972893717) (lf 15301804132) (lf 5972893717) (lf 5972893717)) (node (lf 14161600707) (lf 124808529150032) (lf 14161600707) (lf 14161600707)) (lf 1876195) (lf 3260743)) (node (node (lf 122606218043535) (lf 738668410858405902) (lf 122606218043535) (lf 122606218043535)) (node (lf 6107521091) (lf 8560145012202737745934) (lf 6107521091) (lf 6107521091)) (lf 1958115) (lf 3424633))) (node (node (node (lf 581639) (lf 113260301500446) (lf 581639) (lf 581639)) (node (lf 33538930286629) (lf 1022425977399590938) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133264076821) (lf 1044949469739221024) (lf 51133264076821) (lf 51133264076821)) (lf 8121032793)) (node (node (lf 10403094675) (lf 1035940071998275660) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124557991190806554) (lf 891813887933464632) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 51133398294605) (lf 3178785)) (node (node (lf 10404368998033136959498) (lf 16845135904) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377215173) (lf 7674512144379207122956) (lf 125908377215173) (lf 125908377215173)) (lf 9003074085041039229092) (lf 3473751)) (node (node (lf 11476967587) (lf 78071970103310) (lf 11476967587) (lf 11476967587)) (node (lf 100344827939109294114947084) (lf 7674737328758622568468) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584211047) (lf 963857190736281630))) (node (node (node (lf 79791760605869320014184452) (lf 1144031961552699436) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9002857885867424759956) (lf 124807320944672) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9002984002601856041108) (lf 8560226100085774745656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 140204310257855)) (node (node (lf 12147957909) (lf 8486466160781729382484) (lf 12147957909) (lf 12147957909)) (node (lf 1564735) (lf 999902478013808700) (lf 1564735) (lf 1564735)) (lf 14967070935) (lf 3375405)) (node (node (lf 10335977612) (lf 76972457984012) (lf 10335977612) (lf 10335977612)) (node (lf 127008023060679) (lf 666610812324053006) (lf 127008023060679) (lf 127008023060679)) (lf 1908841) (lf 3342685)) (node (node (lf 56628540153895) (lf 846758100450377748) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232238784583) (lf 6789140491931134230550) (lf 52232238784583) (lf 52232238784583)) (lf 974931) (lf 113258624057422)))) (node (node (node (node (lf 286739) (lf 139646903238768) (lf 286739) (lf 286739)) (node (lf 1400971) (lf 747680008159674390) (lf 1400971) (lf 1400971)) (node (lf 8781650092016033906830) (lf 8560226081394077073430) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9224480056518695862450)) (node (node (lf 42334217674763) (lf 12080578612) (lf 42334217674763) (lf 42334217674763)) (node (lf 135802505322647) (lf 855774095798157348) (lf 135802505322647) (lf 135802505322647)) (lf 8191327264458147414166) (lf 3260681)) (node (node (lf 6715326495144419672198) (lf 14362280022) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 1022439174357893188) (lf 12819292319) (lf 12819292319)) (lf 14967054545) (lf 3195197)) (node (node (lf 52228882915343) (lf 124803965747212) (lf 52228882915343) (lf 52228882915343)) (node (lf 14564270279) (lf 891790796242812942) (lf 14564270279) (lf 14564270279)) (lf 893027) (lf 3539307))) (node (node (node (lf 106501) (lf 98966650126366) (lf 106501) (lf 106501)) (node (lf 3959873587) (lf 1044959918186889238) (lf 3959873587) (lf 3959873587)) (node (lf 14430150867) (lf 101161244229664) (lf 14430150867) (lf 14430150867)) (lf 8523800679)) (node (node (lf 2214731791) (lf 116560715481146) (lf 2214731791) (lf 2214731791)) (node (lf 11511308765289750265880) (lf 1022431475763118118) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 14564368537) (lf 3227925)) (node (node (lf 10268893333) (lf 15435956326) (lf 10268893333) (lf 10268893333)) (node (lf 46734412128323) (lf 1044953867785887832) (lf 46734412128323) (lf 46734412128323)) (lf 1876069) (lf 3457357)) (node (node (lf 999886538786652302) (lf 828740403405979662) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13758980235) (lf 7010438369321756573716) (lf 13758980235) (lf 13758980235)) (lf 1859755) (lf 3219847))) (node (node (node (lf 1630343) (lf 117658348077086) (lf 1630343) (lf 1630343)) (node (lf 93091568025198314593337380) (lf 1022439171539320858) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632852) (lf 8560145024297365651492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 113643491687329514818043960)) (node (node (lf 12013756563) (lf 13691191372) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150620029098) (lf 1022435875017654328) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1826911) (lf 3293473)) (node (node (lf 14698143899) (lf 138001460781118) (lf 14698143899) (lf 14698143899)) (node (lf 8412670170696942895236) (lf 6789077436038792790028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1892455) (lf 3211609)) (node (node (lf 1351717) (lf 1044959917650018318) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 7305604289999667413014) (lf 130306155323589) (lf 130306155323589)) (lf 7449927759) (lf 86870479274014))) (node (node (node (lf 1646725) (lf 983084) (lf 1646725) (lf 1646725)) (node (lf 1499191) (lf 124807857881120) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 7674737355146901635140) (lf 52232775721031) (lf 52232775721031)) (lf 1148555360443547838)) (node (node (lf 1237015) (lf 119860995244116) (lf 1237015) (lf 1237015)) (node (lf 69823216672799) (lf 1022424880303865918) (lf 69823216672799) (lf 69823216672799)) (lf 14967038159) (lf 3408183)) (node (node (lf 12617678988) (lf 747674510601535500) (lf 12617678988) (lf 12617678988)) (node (lf 8486466154191170060422) (lf 5682272792713718054926) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 66528037642343) (lf 3375461)) (node (node (lf 10847144912192706764806) (lf 1022424877485293588) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 100949364644900102929465414) (lf 6936723451720333836310) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 679987) (lf 981901275925528660)))) (node (node (node (node (lf 1204357) (lf 983047) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856059428) (lf 1022420479572934678) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 62127843434513) (lf 891797393312579610) (lf 62127843434513) (lf 62127843434513)) (lf 8121131061)) (node (node (lf 112159649513604) (lf 117659958689846) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076653869361651925142) (lf 891802892817186852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076798001593970114710) (lf 3195149)) (node (node (lf 7896026205551422750854) (lf 14630649946) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564857) (lf 972886377807675462) (lf 1564857) (lf 1564857)) (lf 1818832) (lf 3178821)) (node (node (lf 86441664369572614550798358) (lf 666610816820346894) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 15638012101) (lf 1044913185855111182) (lf 15638012101) (lf 15638012101)) (lf 811083) (lf 3482023))) (node (node (node (lf 1155205) (lf 819742001653530654) (lf 1155205) (lf 1155205)) (node (lf 12148170899) (lf 1022407285701640218) (lf 12148170899) (lf 12148170899)) (node (lf 14698602707) (lf 1044939574134423584) (lf 14698602707) (lf 14698602707)) (lf 7986667575)) (node (node (lf 5436088337) (lf 125356808634426) (lf 5436088337) (lf 5436088337)) (node (lf 12416622745) (lf 1044926379995193382) (lf 12416622745) (lf 12416622745)) (lf 104576584825608357357961290) (lf 3162391)) (node (node (lf 14563877013) (lf 139653412798566) (lf 14563877013) (lf 14563877013)) (node (lf 97926090784102505085681668) (lf 1044957166320771166) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 107598678076771388835266596) (lf 3490127)) (node (node (lf 1297054836638023696) (lf 1022421578547707918) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14698504387) (lf 936830091722489876) (lf 14698504387) (lf 14698504387)) (lf 7584194661) (lf 3408255))) (node (node (node (lf 335877) (lf 1026907584512950302) (lf 335877) (lf 335877)) (node (lf 101716973740181) (lf 124805575901216) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 7674674288259443916838) (lf 117112149942421) (lf 117112149942421)) (lf 2089211)) (node (node (lf 46732801122323) (lf 117661569302606) (lf 46732801122323) (lf 46732801122323)) (node (lf 9224227823600260169882) (lf 855787289937690684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 69825364451407) (lf 3309861)) (node (node (lf 14698111115) (lf 639588119544446988) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 936825693675978764) (lf 47834058006599) (lf 47834058006599)) (lf 131407277777095) (lf 3359067)) (node (node (lf 88255274414891845003001860) (lf 1022401787740766228) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1062963875027697860) (lf 828744798566613014) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1958119) (lf 1105964))) (node (node (node (lf 1006739467) (lf 117659824472116) (lf 1006739467) (lf 1006739467)) (node (lf 34638307581975) (lf 124809065988128) (lf 34638307581975) (lf 34638307581975)) (lf 103367511432038939215151174) (lf 3162371)) (node (node (lf 84022336846697872777953286) (lf 1035944470581657684) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819325087) (lf 972881979761164350) (lf 12819325087) (lf 12819325087)) (lf 14966972575) (lf 3178809)) (node (node (lf 34636831121435) (lf 846753702403866636) (lf 34636831121435) (lf 34636831121435)) (node (lf 4899528773) (lf 7010438366023221690382) (lf 4899528773) (lf 4899528773)) (lf 62129454227529) (lf 3424615)) (node (node (lf 1035927981061849222) (lf 972858890016981012) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 122609573945543) (lf 7231952421693516349462) (lf 122609573945543) (lf 122609573945543)) (lf 2007267) (lf 117656804786262)))) (node (node (node (node (lf 1597575) (lf 17046683655) (lf 1597575) (lf 1597575)) (node (lf 1564839) (lf 1022425977131155478) (lf 1564839) (lf 1564839)) (node (lf 14027448521) (lf 8560117997202043240474) (lf 14027448521) (lf 14027448521)) (lf 16443547861)) (node (node (lf 9961376916589078724614) (lf 125356540198966) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1515577) (lf 1044959919126413348) (lf 1515577) (lf 1515577)) (lf 66526426882073) (lf 3162383)) (node (node (lf 3825410071) (lf 126459138850916) (lf 3825410071) (lf 3825410071)) (node (lf 13356277955) (lf 1044943972181237830) (lf 13356277955) (lf 13356277955)) (lf 827491) (lf 3342661)) (node (node (lf 122606218076311) (lf 693632414584619022) (lf 122606218076311) (lf 122606218076311)) (node (lf 1663051) (lf 7674674275065304383502) (lf 1663051) (lf 1663051)) (lf 1958125) (lf 3473779))) (node (node (node (lf 1105927) (lf 7896125284738862252062) (lf 1105927) (lf 1105927)) (node (lf 12550824099) (lf 846761398985261082) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 936857579513495584) (lf 14698569875) (lf 14698569875)) (lf 16577781975)) (node (node (lf 3422724115) (lf 139650460008506) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550665770) (lf 855785090914435128) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1126021967331868826) (lf 3326231)) (node (node (lf 32437673615379) (lf 137998105337868) (lf 32437673615379) (lf 32437673615379)) (node (lf 117111747289283) (lf 7674485122781442850828) (lf 117111747289283) (lf 117111747289283)) (lf 134705812644005) (lf 3342673)) (node (node (lf 1297054836638023696) (lf 1022425976594284558) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 51132727140421) (lf 6789140490831622602772) (lf 51132727140421) (lf 51132727140421)) (lf 7315693613) (lf 3539327))) (node (node (node (lf 598033) (lf 10604118046) (lf 598033) (lf 598033)) (node (lf 134702591025301) (lf 124806918242336) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 7010609525898806263864) (lf 134704470204565) (lf 134704470204565)) (lf 8523800639)) (node (node (lf 83418980840614172431630340) (lf 1144027563506401358) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12685107381) (lf 891816086956720188) (lf 12685107381) (lf 12685107381)) (lf 52232641437727) (lf 3260711)) (node (node (lf 12684845205) (lf 675616916563476492) (lf 12684845205) (lf 12684845205)) (node (lf 98531217821732469624815622) (lf 8560117989505461846028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9076870068535266394310) (lf 3490139)) (node (node (lf 1026919682161262724) (lf 1022407285298987028) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062962225558880396) (lf 972859988789952534) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7584161873) (lf 12214902838))) (node (node (node (lf 10403029131) (lf 1026919678603984948) (lf 10403029131) (lf 10403029131)) (node (lf 101717107957911) (lf 124809468690464) (lf 101717107957911) (lf 101717107957911)) (lf 122610110881991) (lf 3293443)) (node (node (lf 118207768879251) (lf 14228062292) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114325175) (lf 891820485003231300) (lf 17114325175) (lf 17114325175)) (lf 122610245099679) (lf 3309881)) (node (node (lf 52229017165847) (lf 882782499422896140) (lf 52229017165847) (lf 52229017165847)) (node (lf 5436416069) (lf 8559964868217642598414) (lf 5436416069) (lf 5436416069)) (lf 66528037642281) (lf 3211625)) (node (node (lf 3825541157) (lf 1044916484390543380) (lf 3825541157) (lf 3825541157)) (node (lf 122609573945487) (lf 7010609507207108591638) (lf 122609573945487) (lf 122609573945487)) (lf 2023635) (lf 1035953267681312868))))) (node (node (node (node (node (lf 90119) (lf 1089648) (lf 90119) (lf 90119)) (node (lf 3959791659) (lf 124804636344342) (lf 3959791659) (lf 3959791659)) (node (lf 8781587041621250719886) (lf 8560145016600784257046) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1859795)) (node (node (lf 13624369291) (lf 98964100481076) (lf 13624369291) (lf 13624369291)) (node (lf 105015642841239) (lf 1022418281489170468) (lf 105015642841239) (lf 105015642841239)) (lf 122609976533143) (lf 3178761)) (node (node (lf 118208171532435) (lf 126458199326806) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911309471) (lf 107758784053316) (lf 105015911309471) (lf 105015911309471)) (lf 140202699579551) (lf 3473723)) (node (node (lf 34636696870935) (lf 972854491970469900) (lf 34636696870935) (lf 34636696870935)) (node (lf 7047159881) (lf 8559982882616152113166) (lf 7047159881) (lf 7047159881)) (lf 128108541542600) (lf 3391851))) (node (node (node (lf 1597587) (lf 6715425577628246376478) (lf 1597587) (lf 1597587)) (node (lf 1071961176328683662) (lf 124804636835862) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 6107603027) (lf 1044925280483049504) (lf 6107603027) (lf 6107603027)) (lf 8121147495)) (node (node (lf 13892837519) (lf 139650191573046) (lf 13892837519) (lf 13892837519)) (node (lf 66524279136281) (lf 1022424878693253158) (lf 66524279136281) (lf 66524279136281)) (lf 14564384969) (lf 3326223)) (node (node (lf 3825475609) (lf 1144039658134372452) (lf 3825475609) (lf 3825475609)) (node (lf 14161633475) (lf 1022439175163199568) (lf 14161633475) (lf 14161633475)) (lf 1892579) (lf 3293511)) (node (node (lf 122608365592727) (lf 1022407284896333838) (lf 122608365592727) (lf 122608365592727)) (node (lf 13893214411) (lf 8560181040999756775438) (lf 13893214411) (lf 13893214411)) (lf 1958091) (lf 3449251))) (node (node (node (lf 1171591) (lf 116558836432926) (lf 1171591) (lf 1171591)) (node (lf 33538930286613) (lf 1022431474957811738) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972254741) (lf 127550328897568) (lf 48933972254741) (lf 48933972254741)) (lf 8121032761)) (node (node (lf 10403111059) (lf 1035940072535146572) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 936849884207251512) (lf 105016045559963) (lf 105016045559963)) (lf 1567303803656110156) (lf 3211553)) (node (node (lf 10671579283) (lf 137999715950628) (lf 10671579283) (lf 10671579283)) (node (lf 125908377247941) (lf 8559955859918876213260) (lf 125908377247941) (lf 125908377247941)) (lf 8707908163813707907236) (lf 3490135)) (node (node (lf 12013838499) (lf 124804099964942) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082885) (lf 8560226080294565445652) (lf 114912724082885) (lf 114912724082885)) (lf 8523751535) (lf 981871589245796382))) (node (node (node (lf 1253511) (lf 15301640236) (lf 1253511) (lf 1253511)) (node (lf 9002839869819446395028) (lf 107758783856672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098995421161226388) (lf 1044936275599786040) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140203773386943)) (node (node (lf 14295441557) (lf 963886876543598676) (lf 14295441557) (lf 14295441557)) (node (lf 34638576148511) (lf 1044938474623098940) (lf 34638576148511) (lf 34638576148511)) (lf 14967070927) (lf 3440941)) (node (node (lf 12617728148) (lf 124803965255692) (lf 12617728148) (lf 12617728148)) (node (lf 127008023109831) (lf 7010429358823966933006) (lf 127008023109831) (lf 127008023109831)) (lf 62129454243941) (lf 3244383)) (node (node (lf 10846928731713944436742) (lf 1022420479438716948) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535523106831) (lf 7674584207470803320854) (lf 44535523106831) (lf 44535523106831)) (lf 974899) (lf 113258758275150)))) (node (node (node (node (lf 548899) (lf 139647037456496) (lf 548899) (lf 548899)) (node (lf 12550758563) (lf 1022408384944848918) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 972859989058846742) (lf 1712209) (lf 1712209)) (lf 2007157)) (node (node (lf 9887652990688889487364) (lf 139650057355316) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135801968320663) (lf 1022421580024102948) (lf 135801968320663) (lf 135801968320663)) (lf 9076798002144061571222) (lf 3293449)) (node (node (lf 7895918115861830975622) (lf 139652339056726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325175) (lf 1044942872669610052) (lf 17114325175) (lf 17114325175)) (lf 14899937488) (lf 3162431)) (node (node (lf 52231030431771) (lf 1022439170599796748) (lf 52231030431771) (lf 52231030431771)) (node (lf 15638012103) (lf 936826793187606542) (lf 15638012103) (lf 15638012103)) (lf 909411) (lf 3285391))) (node (node (node (lf 172037) (lf 6863008537417445982238) (lf 172037) (lf 172037)) (node (lf 12282405043) (lf 84669039378458) (lf 12282405043) (lf 12282405043)) (node (lf 14698586323) (lf 1044936275599491104) (lf 14698586323) (lf 14698586323)) (lf 8523800663)) (node (node (lf 5435957263) (lf 117660227125306) (lf 5435957263) (lf 5435957263)) (node (lf 11511308765289616048152) (lf 1022435873809694758) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 977398781112287384) (lf 3277077)) (node (node (lf 12416393367) (lf 1144040757645934694) (lf 12416393367) (lf 12416393367)) (node (lf 46734412161093) (lf 1044959922616074328) (lf 46734412161093) (lf 46734412161093)) (lf 57731139018789) (lf 3408207)) (node (node (lf 999903581552459926) (lf 1022418280012775438) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13893198019) (lf 7969669061156398088212) (lf 13893198019) (lf 13893198019)) (lf 1663147) (lf 3416479))) (node (node (node (lf 139271) (lf 8412697169198452523038) (lf 139271) (lf 139271)) (node (lf 93091568025198314593337364) (lf 1044919782925426714) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974708232082422267924) (lf 8560226089090658467876) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1040507)) (node (node (lf 14161240211) (lf 139651667968076) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029082) (lf 999900278990553144) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 52232909938767) (lf 3326241)) (node (node (lf 12550627475) (lf 138001863434308) (lf 12550627475) (lf 12550627475)) (node (lf 8412670172895966150788) (lf 7010438364923710062604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 57731273252903) (lf 3227993)) (node (node (lf 29140078370853) (lf 675621314609987604) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724033677) (lf 7969687076654419230742) (lf 114912724033677) (lf 114912724033677)) (lf 8523735119) (lf 10603446277))) (node (node (node (lf 1646745) (lf 17046683692) (lf 1646745) (lf 1646745)) (node (lf 34638441930791) (lf 114355853721632) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 8560181070686570725444) (lf 52232775720983) (lf 52232775720983)) (lf 1148555359906676926)) (node (node (lf 47832447000599) (lf 1026937271326900308) (lf 47832447000599) (lf 47832447000599)) (node (lf 1432213954964701214) (lf 891817186468347966) (lf 1432213954964701214) (lf 1432213954964701214)) (lf 17114587351) (lf 3424567)) (node (node (lf 1302559) (lf 1022408384273760268) (lf 1302559) (lf 1302559)) (node (lf 8486466157489772093574) (lf 675618011578810382) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 62129454243913) (lf 3424613)) (node (node (lf 10847144912192639614982) (lf 891794096724164628) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 100949364644900102929465358) (lf 7674593214670058078230) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 111830139851395718072385586) (lf 1026937272333533268)))) (node (node (node (node (lf 1138823) (lf 1106040) (lf 1138823) (lf 1138823)) (node (lf 1400999) (lf 882787996981035030) (lf 1400999) (lf 1400999)) (node (lf 12396576851988690042896) (lf 999883785980084250) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7852564565)) (node (node (lf 1171471) (lf 119858981978166) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 1022425978070679588) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1777753) (lf 3244301)) (node (node (lf 1253401) (lf 14630715482) (lf 1253401) (lf 1253401)) (node (lf 1548473) (lf 1022435875957178438) (lf 1548473) (lf 1548473)) (lf 14899937488) (lf 3195205)) (node (node (lf 86441664369572064459407374) (lf 1022398488803180558) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14564335817) (lf 6789140487533087719438) (lf 14564335817) (lf 14564335817)) (lf 811051) (lf 3359091))) (node (node (node (lf 1220741) (lf 100066161770526) (lf 1220741) (lf 1220741)) (node (lf 12550856883) (lf 747682207182929946) (lf 12550856883) (lf 12550856883)) (node (lf 14430134467) (lf 891820483057057824) (lf 14430134467) (lf 14430134467)) (lf 17114783975)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (node (lf 101717040857240) (lf 1044959919260631078) (lf 101717040857240) (lf 101717040857240)) (lf 104576584816600607743361050) (lf 3211543)) (node (node (lf 14564139161) (lf 983152) (lf 14564139161) (lf 14564139161)) (node (lf 97926681079912863791333380) (lf 1044959923018727518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130307766132933) (lf 3178833)) (node (node (lf 1297054836638023696) (lf 882783598934523918) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14698504331) (lf 972858889278324756) (lf 14698504331) (lf 14698504331)) (lf 7584194637) (lf 3441023))) (node (node (node (lf 598021) (lf 125354929586206) (lf 598021) (lf 598021)) (node (lf 99517816152213) (lf 91266109194272) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771141) (lf 828753597075750950) (lf 134704738771141) (lf 134704738771141)) (lf 2056411)) (node (node (lf 46732801155093) (lf 119860592590926) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 1022421581634715708) (lf 1548349) (lf 1548349)) (lf 52232909873183) (lf 3162407)) (node (node (lf 14698373275) (lf 1022395190134030348) (lf 14698373275) (lf 14698373275)) (node (lf 56630687948871) (lf 76971988221964) (lf 56630687948871) (lf 56630687948871)) (lf 135805324288167) (lf 3391835)) (node (node (lf 125906229436579) (lf 81370504495124) (lf 125906229436579) (lf 125906229436579)) (node (lf 936861435992506508) (lf 855766396733489174) (lf 936861435992506508) (lf 936861435992506508)) (lf 17114718415) (lf 927840488345157684))) (node (node (node (lf 1812045835) (lf 9371909858729212428340) (lf 1812045835) (lf 1812045835)) (node (lf 93696104730989123407855654) (lf 6644531232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 103367511432038939215151126) (lf 3195139)) (node (node (lf 84023517438318590189256710) (lf 126458065109076) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 17114325179) (lf 1022435875420307518) (lf 17114325179) (lf 17114325179)) (lf 17114587295) (lf 3211577)) (node (node (lf 52229017165851) (lf 1022420478901846028) (lf 52229017165851) (lf 52229017165851)) (node (lf 5436416071) (lf 7305586271203111387150) (lf 5436416071) (lf 5436416071)) (lf 62129454227497) (lf 3457383)) (node (node (lf 2751782949) (lf 124804502618132) (lf 2751782949) (lf 2751782949)) (node (lf 131405666967751) (lf 7674674279463350894614) (lf 131405666967751) (lf 131405666967751)) (lf 2007251) (lf 117655797940229)))) (node (node (node (node (lf 1204363) (lf 17046757502) (lf 1204363) (lf 1204363)) (node (lf 1368207) (lf 1022431474689376278) (lf 1368207) (lf 1368207)) (node (lf 14027432137) (lf 7969849208440028119066) (lf 14027432137) (lf 14027432137)) (lf 16443547829)) (node (node (lf 81605370651179753903570950) (lf 1035927977907241014) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31339772813353) (lf 828753597545512998) (lf 31339772813353) (lf 31339772813353)) (lf 12691760790363645214744) (lf 3211535)) (node (node (lf 5972893719) (lf 9371981942711529554020) (lf 5972893719) (lf 5972893719)) (node (lf 13624713411) (lf 1044959921408114758) (lf 13624713411) (lf 13624713411)) (lf 843875) (lf 3162439)) (node (node (lf 122606218076303) (lf 1022401787338113038) (lf 122606218076303) (lf 122606218076303)) (node (lf 5302231115) (lf 8560117990604973473806) (lf 5302231115) (lf 5302231115)) (lf 1941731) (lf 3506547))) (node (node (node (lf 122887) (lf 112160789856286) (lf 122887) (lf 122887)) (node (lf 6863008549520194945170) (lf 1022420479841370138) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8043744303020015894674) (lf 108857825738784) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577781943)) (node (node (lf 5570207763) (lf 7896161338824648720460) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665754) (lf 1022421581366280248) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1126021967331803290) (lf 3244315)) (node (node (lf 50031738740763) (lf 137998239555598) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311491) (lf 666609712812425228) (lf 125907840311491) (lf 125907840311491)) (lf 128108474179749) (lf 3424597)) (node (node (lf 158331889188880) (lf 1022431474152505358) (lf 158331889188880) (lf 158331889188880)) (node (lf 44535388872717) (lf 8560027921910960783380) (lf 44535388872717) (lf 44535388872717)) (lf 7315497005) (lf 837756401035460638))) (node (node (node (lf 335897) (lf 1144001175227334686) (lf 335897) (lf 335897)) (node (lf 103915996881045) (lf 103360737280032) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098997070630109380) (lf 7674701319752812838968) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 8523604031)) (node (node (lf 10182981059645284720644) (lf 13825409102) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1548475) (lf 936852083230507068) (lf 1548475) (lf 1548475)) (lf 69825364418591) (lf 3309863)) (node (node (lf 12684845197) (lf 1022399588180606988) (lf 12684845197) (lf 12684845197)) (node (lf 98531217821735768226848774) (lf 8560172032700990390284) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9076870068535266394278) (lf 3539291)) (node (node (lf 1026919682161262724) (lf 1022408384810631188) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1062963875027648652) (lf 82469546360854) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 13577312605488510992464) (lf 954865384510095418))) (node (node (node (lf 11476770955) (lf 1026919679140855860) (lf 11476770955) (lf 11476770955)) (node (lf 105015777091751) (lf 127550328954912) (lf 105015777091751) (lf 105015777091751)) (lf 122610110881943) (lf 3326211)) (node (node (lf 100615985504407) (lf 139652204838996) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564831) (lf 1022425980218163268) (lf 1564831) (lf 1564831)) (lf 140202699612367) (lf 3326265)) (node (node (lf 34636831121423) (lf 1022424876948422668) (lf 34636831121423) (lf 34636831121423)) (node (lf 5973286981) (lf 693632410088325134) (lf 5973286981) (lf 5973286981)) (lf 108807751456828358694338600) (lf 3260777)) (node (node (lf 7046766629) (lf 1044959918052671508) (lf 7046766629) (lf 7046766629)) (node (lf 122609439695047) (lf 7231979443291280621590) (lf 122609439695047) (lf 122609439695047)) (lf 2023603) (lf 126452897808486))))) (node (node (node (node (node (lf 155655) (lf 917511) (lf 155655) (lf 155655)) (node (lf 1400995) (lf 738672808904917014) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297806) (lf 7969876227838769135638) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1859763)) (node (node (lf 7453250302387237781643) (lf 12080513076) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617327796375) (lf 846766896543399972) (lf 100617327796375) (lf 100617327796375)) (lf 135804116066455) (lf 3211529)) (node (node (lf 118209782145171) (lf 14362214486) (lf 118209782145171) (lf 118209782145171)) (node (lf 140200551866551) (lf 124807723843652) (lf 140200551866551) (lf 140200551866551)) (lf 140202699514015) (lf 3506491)) (node (node (lf 52228882915351) (lf 1022435872064864268) (lf 52228882915351) (lf 52228882915351)) (node (lf 13490512069) (lf 828740400520101902) (lf 13490512069) (lf 13490512069)) (lf 15638249672) (lf 3441003))) (node (node (node (lf 1597603) (lf 7600869293167915466782) (lf 1597603) (lf 1597603)) (node (lf 3691421747) (lf 1022439171270885398) (lf 3691421747) (lf 3691421747)) (node (lf 6107619411) (lf 936849882931986464) (lf 6107619411) (lf 6107619411)) (lf 8121147479)) (node (node (lf 927828394254614662) (lf 112162668904506) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11511025036863824265240) (lf 891803992328814630) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 14564384921) (lf 3178773)) (node (node (lf 5972959257) (lf 139653278580836) (lf 5972959257) (lf 5972959257)) (node (lf 8338874188302428700867) (lf 1044959922079203408) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859779) (lf 3342663)) (node (node (lf 122608365592719) (lf 747675610113163278) (lf 122608365592719) (lf 122608365592719)) (node (lf 13758980291) (lf 675621310113693716) (lf 13758980291) (lf 13758980291)) (lf 1958059) (lf 3473785))) (node (node (node (lf 1237127) (lf 8412679154799943008286) (lf 1237127) (lf 1237127)) (node (lf 31339638464533) (lf 972862188551864346) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 828752497564123172) (lf 51132995510293) (lf 51132995510293)) (lf 8120901689)) (node (node (lf 12013723795) (lf 112158240014412) (lf 12013723795) (lf 12013723795)) (node (lf 103916399583387) (lf 1022431476971077688) (lf 103916399583387) (lf 103916399583387)) (lf 191321265094732) (lf 3244321)) (node (node (lf 10671579275) (lf 138001058127928) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 675616912067182604) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9003056068993060733092) (lf 3539287)) (node (node (lf 11476983971) (lf 1022439170734014478) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 693636808134836246) (lf 114912724082829) (lf 114912724082829)) (lf 7584211023) (lf 1035914784774340638))) (node (node (node (lf 1646727) (lf 917548) (lf 1646727) (lf 1646727)) (node (lf 9002857884217955877012) (lf 124807723647008) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098997070629994644) (lf 8560226103384309628990) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1148555360443678942)) (node (node (lf 14295670933) (lf 117661971955796) (lf 14295670933) (lf 14295670933)) (node (lf 69823216705591) (lf 1044959920737026108) (lf 69823216705591) (lf 69823216705591)) (lf 17114587355) (lf 3457325)) (node (node (lf 12617728140) (lf 738667311346778124) (lf 12617728140) (lf 12617728140)) (node (lf 7896134315035445444742) (lf 7674512145478718750734) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66527500755045) (lf 3318163)) (node (node (lf 10847144904496058220550) (lf 855765299705135124) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 52232238784527) (lf 738672808435154966) (lf 52232238784527) (lf 52232238784527)) (lf 811091) (lf 13825531982)))) (node (node (node (node (lf 77978150488493595035746308) (lf 983045) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 828744801452490774) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434573) (lf 1044917583902113814) (lf 62127843434573) (lf 62127843434573)) (lf 8121131109)) (node (node (lf 9887797105876965343236) (lf 113261912113206) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7010591510958326464662) (lf 882795693562429476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076770979996205891734) (lf 3326217)) (node (node (lf 7896026202252887867526) (lf 8486529214475047567450) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 17114325151) (lf 1044959921273897028) (lf 17114325151) (lf 17114325151)) (lf 14899937488) (lf 3350935)) (node (node (lf 34636696838159) (lf 1044912086344032268) (lf 34636696838159) (lf 34636696838159)) (node (lf 14027399365) (lf 78071499849742) (lf 14027399365) (lf 14027399365)) (lf 909387) (lf 3441009))) (node (node (node (lf 303109) (lf 8412535039611866890270) (lf 303109) (lf 303109)) (node (lf 12550840499) (lf 124804904779802) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 936853181466918944) (lf 14295916739) (lf 14295916739)) (lf 8523800631)) (node (node (lf 2214731789) (lf 119859250413626) (lf 2214731789) (lf 2214731789)) (node (lf 12416639157) (lf 124805710577702) (lf 12416639157) (lf 12416639157)) (lf 1794139) (lf 3293461)) (node (node (lf 14563877015) (lf 15436021862) (lf 14563877015) (lf 14563877015)) (node (lf 55531042054213) (lf 124809468690524) (lf 55531042054213) (lf 55531042054213)) (lf 107598678076773038304280644) (lf 3440975)) (node (node (lf 999903581552459918) (lf 846754801915494414) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 14698537163) (lf 8559982885914686996500) (lf 14698537163) (lf 14698537163)) (lf 9224444023323630321834) (lf 3359103))) (node (node (node (lf 335879) (lf 119857371365406) (lf 335879) (lf 335879)) (node (lf 93091568007182266614972436) (lf 1044959918455324698) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311307530437) (lf 1044925280483508260) (lf 119311307530437) (lf 119311307530437)) (lf 1007707)) (node (node (lf 7748434236364146507923) (lf 116562057658446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150619963546) (lf 1044936275599843384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 69825364451415) (lf 3178789)) (node (node (lf 14698111123) (lf 124807724097604) (lf 14698111123) (lf 14698111123)) (node (lf 8412670172896167501956) (lf 8559964867118130970636) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 108203214782563847118798918) (lf 3277145)) (node (node (lf 55528894341157) (lf 1022399588717477908) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 8191048005539336503318) (lf 130306155323533) (lf 130306155323533)) (lf 17114718439) (lf 10603446279))) (node (node (node (lf 109961364422788) (lf 8412670159695316156468) (lf 109961364422788) (lf 109961364422788)) (node (lf 34638441930775) (lf 124808529051680) (lf 34638441930775) (lf 34638441930775)) (node (lf 48934106488855) (lf 8560226106682844512324) (lf 48934106488855) (lf 48934106488855)) (lf 9408965512754617893054)) (node (node (lf 47832446984211) (lf 125358553464916) (lf 47832446984211) (lf 47832446984211)) (node (lf 12819325111) (lf 1022425979815510078) (lf 12819325111) (lf 12819325111)) (lf 14967038111) (lf 3506487)) (node (node (lf 18144022454295) (lf 828739303894351884) (lf 18144022454295) (lf 18144022454295)) (node (lf 8486466157489704943750) (lf 6051207674188580175886) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129454243881) (lf 3457381)) (node (node (lf 12282290339) (lf 1022425976996937748) (lf 12282290339) (lf 12282290339)) (node (lf 100949364644899552838074382) (lf 6936804516513626652694) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023669) (lf 116557159006292)))) (node (node (node (node (lf 1204359) (lf 17046683653) (lf 1204359) (lf 1204359)) (node (lf 1564843) (lf 1022424877619511318) (lf 1564843) (lf 1564843)) (node (lf 12396716465226540187664) (lf 7010591495007622332442) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 7852564533)) (node (node (lf 43432789811215) (lf 8486529194683838267446) (lf 43432789811215) (lf 43432789811215)) (node (lf 9076653869361651826838) (lf 1022439172210409508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 66526426882133) (lf 3260685)) (node (node (lf 1677910037) (lf 139652607492186) (lf 1677910037) (lf 1677910037)) (node (lf 12752224440) (lf 124807858061382) (lf 12752224440) (lf 12752224440)) (lf 1769680) (lf 3260741)) (node (node (lf 87421577519247) (lf 675618016075104270) (lf 87421577519247) (lf 87421577519247)) (node (lf 15638077641) (lf 8560027918612425900046) (lf 15638077641) (lf 15638077641)) (lf 614443) (lf 3391859))) (node (node (node (lf 1351813) (lf 7600896314765679738910) (lf 1351813) (lf 1351813)) (node (lf 12282388643) (lf 1022408385213284378) (lf 12282388643) (lf 12282388643)) (node (lf 14430134419) (lf 936856480001851424) (lf 14430134419) (lf 14430134419)) (lf 17114783959)) (node (node (lf 1543675923) (lf 12483166266) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 846777891659677752) (lf 1531963) (lf 1531963)) (lf 104576584825607806998102042) (lf 3227927)) (node (node (lf 972878684850667668) (lf 17046683760) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97926681115941660810297348) (lf 5682236762817187397644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 130307766132901) (lf 3211601)) (node (node (lf 158331889238040) (lf 1022424877082640398) (lf 158331889238040) (lf 158331889238040)) (node (lf 8043708269824413548682) (lf 81370034733076) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7584194605) (lf 3473791))) (node (node (node (lf 204817) (lf 1035914783767707678) (lf 204817) (lf 204817)) (node (lf 103916265447589) (lf 124805710135328) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 7010609516003201613862) (lf 119311307415701) (lf 119311307415701)) (lf 2056379)) (node (node (lf 10182836929063844724740) (lf 1026933972792016974) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064504365) (lf 882808887701962812) (lf 33539064504365) (lf 33539064504365)) (lf 69825364451359) (lf 3211559)) (node (node (lf 8043618172539877081226) (lf 666609717308719116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 98530627489893313900199942) (lf 1044912086343483404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 128108608413863) (lf 3440987)) (node (node (lf 98967120789636) (lf 124804502126612) (lf 98967120789636) (lf 98967120789636)) (node (lf 8707800064226900869260) (lf 891795194289324054) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2089199) (lf 837769595174993974))) (node (node (node (lf 1812062219) (lf 119858847760436) (lf 1812062219) (lf 1812062219)) (node (lf 93696104730989123407855638) (lf 15234465824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 103367511432038389123694614) (lf 3227907)) (node (node (lf 84023517546404981246148614) (lf 116556286525524) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564855) (lf 1022439173955239998) (lf 1564855) (lf 1564855)) (lf 122610245099727) (lf 3227961)) (node (node (lf 18144022421519) (lf 855760901658624012) (lf 18144022421519) (lf 18144022421519)) (node (lf 5973286983) (lf 7674521152677973508110) (lf 5973286983) (lf 5973286983)) (lf 66527500738633) (lf 3506535)) (node (node (lf 3825541159) (lf 999880487781253140) (lf 3825541159) (lf 3825541159)) (node (lf 114912858267791) (lf 828744800982728726) (lf 114912858267791) (lf 114912858267791)) (lf 2007219) (lf 14362402902)))) (node (node (node (node (lf 1335435) (lf 819741997224263710) (lf 1335435) (lf 1335435)) (node (lf 1958055) (lf 972859989528608790) (lf 1958055) (lf 1958055)) (node (lf 114912791199944) (lf 8560145018799807512602) (lf 114912791199944) (lf 114912791199944)) (lf 16443416757)) (node (node (lf 9961593089371192508422) (lf 126456051843126) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339772813337) (lf 846767996055027750) (lf 31339772813337) (lf 31339772813337)) (lf 12691900403601495359512) (lf 3244303)) (node (node (lf 2214797333) (lf 15301738596) (lf 2214797333) (lf 2214797333)) (node (lf 14161584323) (lf 1022435876628267088) (lf 14161584323) (lf 14161584323)) (lf 811075) (lf 3211591)) (node (node (lf 122608365592731) (lf 78071969611790) (lf 122608365592731) (lf 122608365592731)) (node (lf 6107537483) (lf 8560136005003482988558) (lf 6107537483) (lf 6107537483)) (lf 1941707) (lf 3539315))) (node (node (node (lf 188423) (lf 8412643126002923978782) (lf 188423) (lf 188423)) (node (lf 1482805) (lf 882790196004290586) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1044943972181000224) (lf 1744981) (lf 1744981)) (lf 16577650871)) (node (node (lf 1812127763) (lf 8486466156383682871372) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124558541550600218) (lf 882806688678707256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1126020317460381850) (lf 3277083)) (node (node (lf 50031738707987) (lf 137998642208788) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377182403) (lf 6051198665889813790732) (lf 125908377182403) (lf 125908377182403)) (lf 130307497435301) (lf 3408215)) (node (node (lf 2617548835) (lf 972855591482097678) (lf 2617548835) (lf 2617548835)) (node (lf 51132727140365) (lf 8560117993903508357140) (lf 51132727140365) (lf 51132727140365)) (lf 15906676941) (lf 927828393717252126))) (node (node (node (lf 598041) (lf 10604183582) (lf 598041) (lf 598041)) (node (lf 6936804533563976614036) (lf 124807186710560) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 972894631594852500) (lf 8560145035292481929272) (lf 972894631594852500) (lf 972894631594852500)) (lf 115457101795695841518534718)) (node (node (lf 12147925139) (lf 139651802185806) (lf 12147925139) (lf 12147925139)) (node (lf 12685107381) (lf 972880880249536572) (lf 12685107381) (lf 12685107381)) (lf 69825364353055) (lf 3326247)) (node (node (lf 12684796045) (lf 693631315072991244) (lf 12684796045) (lf 12684796045)) (node (lf 98531217821735768159698950) (lf 8560226075896518934540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8781695141208057757862) (lf 3178845)) (node (node (lf 125356406513796) (lf 828743701940862996) (lf 125356406513796) (lf 125356406513796)) (node (lf 1695823) (lf 999881586956828694) (lf 1695823) (lf 1695823)) (lf 1007735) (lf 963872583764852794))) (node (node (node (lf 13624254603) (lf 9371972909123995729972) (lf 13624254603) (lf 13624254603)) (node (lf 105015777091735) (lf 127558583386144) (lf 105015777091735) (lf 105015777091735)) (lf 119311441649815) (lf 3416479)) (node (node (lf 118208171548823) (lf 119861129461846) (lf 118208171548823) (lf 118208171548823)) (node (lf 2089151) (lf 1022431477776384068) (lf 2089151) (lf 2089151)) (lf 122610245034143) (lf 3359035)) (node (node (lf 52229017165839) (lf 891789698677653516) (lf 52229017165839) (lf 52229017165839)) (node (lf 7047028805) (lf 7010456380421731205134) (lf 7047028805) (lf 7047028805)) (lf 128108608659657) (lf 3309929)) (node (node (lf 7046897705) (lf 693636812631130134) (lf 7046897705) (lf 7046897705)) (node (lf 122609439662223) (lf 7305766419586253045782) (lf 122609439662223) (lf 122609439662223)) (lf 2056419) (lf 15435874309))))))
set_option maxRecDepth 524288 in
private def p22686 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c36e46d38ece1b4a33ac7ab0ce91c563d587148e171eac38546738f5219ca386c7a90e191b563d486d48bdb1e7c2f647878f3a17b2370c79b0bd91a3e3ca85ec8b331e2c2cc468d8f0e1662100c6e10401018e34780628d0f1a3403146858d0e018a33ec68500c5003e33e800e8cf319e4007467b8cf6003a33bc677001d19d633a800e8e131c2438887558f76197a2a8c5c30a3a154215fc4d705d204f415e85eb0c9a0afc2cb85e50b22197c3d987ad0eaa12da15dc65105750b0e32882c2857b194415e42c18ca20b0232fc64d0cbd12de32784b68967193c25944b58c9e12d2298c51b0a610fc602583f09977011c65d4d118096344266cc65319b132ce0238cb2999300d46644cc38096330a66ec04719b932e632a8cb8996b195c65a43fd80960ff264dc653193507ce02481f286d7012c1b5436f80960dba1b4c04b06d10d9e025836686db012c1b6466b8ca619aa334c6530cd119b6329866c8ccf194c333466f8ca619ba639c65318e5076601b81d8897b195425e44bb8caa12ea169c65705a5130632a84c08973195425c44bf8caa12fa684c6551a11072629481c8864f149c19345618a4a1582086c0470219043e023810e8227011c0894111808e0442053c045014d024e019809281d300d4074410b808e042a2a1c5230a85151e29185468abf14942af455d8a4a15722adc5250ab5075e01b81d683bf00dc0ef41dd806e07721a4c03906910d1e01c8346869b00e41a6434b80720d2a1a7c039069d0b2e32b82ca859b195c16642cf8cae0b3a168c65705a1151629185448a93148c2a441db806e076a67ec65519f935263298d488ce719cc0074d4989e2199a21ec36b0a4e0c8c30544378b56083c106860b076f10d421b8028810f16ac2d4808719a90c9619283b7003a10f263bc16b02ca01ec04947338c9a17341f6865f18ee1cca1f8c3f106420da210bc217042a0a426a3cd4709b2137c4254d47908613744694d458b76073c1094d438c9e193448b4c8b89de322a0edc01903b53506023804905311b9e3c986e68e631e4c3984d3f806a00cc0b546e58eda1e943724c93992617b269ec1f5156934ce69980629a77086411082d28ee71dcc3d2872e8edf1e4c3b7469b807a1ea434d809c813f00f404f46898f421a2403146cd8e7606d438786cc9a7304b40374d378e921ace3d486b28f2f1eb43cb85ec9a4706d469186b69a6b1d2c354c7ab0d511d363a687a11a6134ce68e86869a631b1c0de4d2f816e03d265dc12f02151a4e65d86928ddb1e943764d2d8c2e1e663d287990bd934ae3d0874c9a531b0c693c7a90d3534963a68d238f421b1a689cd231a2623fa691c4cf09b22352690c6c70369332e31884731996153a68fc4c311991cde39b8d1d8f561a4a68dc03f0d6a03d2468c4cf09a6234268cc3771a2f1284345c0630d161d3a68ac13500dd344e26988d29a2310cc191836688cf0a6414880c5025a043222fc45f0bea119a687c32306361172686c7090e221d72685c6530c6a173c33442798c6609e2675cceb0cd11d063d287409a1310b425c47858b8e103c2cc878507d5341e3b487329a0b1c4438447758f261dd2681c65104560b9415d4d0185ba33fe0aa875a99fb16a430284be84f303c413c4cfb86aa153a67cc33b005133de1d283d299eb0e4c0374cf38d9233c6345806299df1b1c37bc7a10ded338e16e8ce28f0b1e143d6872c8df71d9c37d4ced884e11d2675c5fd05951e263c485988eb7195c104875a99d308242d743a7874e16ba673c0a5080d33961a283d299c7052418243b187621d02670c5f70c12118266fc36518e933760628112860b195c11a8305059910c621784310051124631f81090531122e24885fb0915336e05281ae87631e943da43ad87620eb40144cd98c6e199a3c1c2b1062d1a0e34187830b311d6e17882ce8d031a043ad4cd7895601ba1d5c7ad0ea90e9e1d583a7005119fe33f87548aa315942a84cd58a4e14a4014472b8f261caa669c4f3035d334621284c30965333e31f8109052533363d2877298f731ec2cc4ccb8eea1e4c3a14753884611ca394c4b307861d4c3d88728999303040744cc78556018c37c868b8f1a1a2a662c2390c1603241494cc386360da2660c03900fe0f240494269806e07040ed425f84be17dc1344cbf823e02e406b81b7197b1aa465dc7ab0d8932e621984ba996f02bc0d94cb5845e0b2a659c10b0c7e043263ac63d18e932c601a813100dd32be2ab838d194932b629285590b5d32ae0e081d903ae18741314c3b8382076261bc04b06420e941b34c35986a0dd41b98c36986b30ec1bd8c3487fb0ff4190836699530e1c1c483d2994b01246524ca7809201ba652c1f3004e0daa651c04b071a01ba368c7ab0da1328602481c103e51c763d4871c993f10740374c9d89ea144264dc5d705fe19a264cc2f7062d325e326862f05d6197a64ac39700dd324e3cc87a50e0532462168c818caa13946404c8f8bb2102a37fc7b10dfd323607e81b08cff19fc3d945338a36185c2dd8532991704242464c89845e099a2a0c5230a81321e0738164990b04f41614c83867a00a227bc655086613dc640c3af097131fe3d987018f5a1c02299c1cf0a6531f61c9858698f71eb43c24c798ca60c0433647af8f621eba63bc6810f7131d629285d303e21582639c6390cdd) (ReplayFast.packedGroup 6 0x148c29481dc9cb70fec6eb4e598ece1a1a72bc5250a4e11ec1b54e55871e0d22729c2711409393601a8e4c9ca317e4303830b0525393e52d8a53048e275a726c0c300f63352725c153029e00a2345c68b09393926390874e9c8f04bc23f810e9c8b0e2c2564e4386360d2a720c7170e9d38fe24184870c1533260958cc8847707040eb420d847608341654e218c1e388271ec3a9097938ee09c8e39884e12da3cdc51d0f3538de2ed83ea9a631a246984e3589c632e2719c4e31ae138c631d855a9c5f08d41654e2d8f121b82120c2410d1d38ae113868e9c531cc41f54e278dda03ac13b4e25845a182a711c205057533de20c8cf69c4315c42974e1f8466037c1314dfb9bf60d1a063c0c9018e182a1eec12f08fe04321eac3dd0b3e0f52366c0b30d9a105270ec23b041a0b4270dc2a70df61aba70cc54d03cd1ce605986c70e7206d420a816d07be375a70bc12d05020ad21aec54d03ce0d7439386de9c2b1b540f24e138a6a0f2c1a44de59bca1a12708c5a10b5a0f62707c25901d1383630e85488d771c9c35d440981a2091c222846304ca21ba201c403081134261d48d0898f3175c63c4e0b8b3616941ec4e098e361ac234dc0770d35381e1bc86889c0b18f42e981f10ab90a5e1e383cf0b5d0a3e14b85fd051d380e09180b708de03da700c44f08aa182a6ffc7750dc137f618d8347094635826fdc41906cd37e629e834a9bef032c3054df5816e03626f9c1c503b937c629d81dc9bdf14f42c44ded850609ec3054deb817203626f4c3f3090a0d9a6f3c6b51bcb1aa406c46b789621ada6f1c009011d378602f806103a6377c06e46cf83d21b543674ddf8da61aba6eec6d503d1376e13881bf03d11af603986bc8d3b347434e4dd981ae370c07a46bd813a376434e46b7817e050c07a86b70d79376668e808e9baf01e40534dd58c0e17e414a4dc1875a37026e9c61f01ce07641334cf5807233d26e8c53d069d373e03c80929b9b02fc0794dcb80ee02726e4c44301b11e961c387a49b8f06fc0e84dc586a211da6dbc2351b6d370e35486b49b8317442d74b8983062e226dfc1fd19e136f611a82ef05990b3e17a82dd059d36ee2118d90859f0b3416785fd0b4e19a26dcc6970d5936de181820905a50a660f882989b6b03140864db3844e09da6d8c639060e19a26d7c23505de0b2a6d6c5d10c760d942ad4dab873216226d4c1cf0c2e14c26d3c2270f3136962cb82c299330abc64c45e58bca197a6a4c23505de35226d1c6250f3136862eb86689b3f04f41604d9d8c72326a6bac2df045e35d26bcc0e71af11ee611582e50f7117b637885ec9adf10641d285d11add366e2df861d0a81366603c8028996b0bc465a4d978c7615826cac0b30379364e2e68c969b2303c423ac49708e9363e16e879585ea1e526c6c0f106aa11da6c5c12b02151ee63ae86811a0a1ee43c98591192d32d61048cb499e733cc0d94d898d121a7a6c3c2e1062d361611582789b0703c43198cec857b08ac15e4d81825e04423cac5d704121e526bfc61f01ce11826bec46108be186c1a44d7b885611826bcc61f04c5355e2118d569aef0ea425f4d7584120b426b9c2dd1aa535c61d484b89adf0d942004cb585b632d26b6c31f068d35ae31a85cf0ccd35a617887089acf18643cc43b1876211d26b2c7110e711d6e16e875a9ac707140eb4d6186360d9a67cc0e7046233e42324d5f85fe342a6aec5cf0c6a0e2c6adc3990ab535662e786350b12156a6abc49708e535562df83410a81354e09c875a9aa3193417482290cbe1e5c3d94d0785be0b421f7c3a1084e1dc43bb83ab1a0e1d1425b83ef030611da6a7c6870dba07923d4c5ef0bf61182384c20905950afe1748709057d16e62dc87a88f63130c3d8877c9a9b10642894d4b8f660eac3be4d4984120b741654d418cea1a7269dc3450856128c30d845c99cb10641d285bf19c934be04080a699f7128c2884ceb8bae3362668c2ff1997175c3364cc78b7e186c1a285409957175466c4c8d8baa3522645c425190b0e8425947b188921cf43ab47ad818a042a3d5c4e3086612e23d4c3310a5d100e2d284028f4b0c6c1b547a3824a331a3d0c6730cf91df61cf877c8f0b0e743c247298c9e1ca23cfc51d1995119e6a084668f3b00dc655479b8c6233ea3cac65319d51e4e3288c848f2318fc645478d8cae34ea3c5c03f1a5d1df63278cd08ed30be4646452f8a3614ba06bc02d01ad153e28e854e83a700bc0e941d1805e074219ac03106690cce0188332866f00c419b408d80560232047c02b011d03de01f80f681eb00fc07a40f9807e03e2079c03f01e5036e01680da813700f404d409d807a0272050c03d0141079e02081e683d301040f441e5808207920f6c04103d9037601680dc867300c419c41eb808207aa06cc02d01b10d66021835886b7010c1ad435780860d5a1afc04306bd0d76021835c8d1f1ec434746798f1a19e238bc78d0e2d1b6e3c686da8d2f1e3434b47238f1a1df2350c78d0d411c863c687228cef1e8433b46d98f421b6235bc7a10d6d1aae3d086aa8e231e8439046f18e221bc23a2c7690e891e263c9878884031e4c10047818f261e423b6c7a50f451ba63d286e88e7b1e9439e47638f4a1db2387c70f0ec51c6e387871a8eff1c3c3c0473b8e1e1cea393c70f0e4d1d9e3b3877e8dbb)) (q (ReplayFast.packedGroup 6 0x34142ca82c29e830e441a34c7389863d0239cc6890e710fbe1aa83ef0f350c362eb830d18e538367068f530a8511d631384749e6f3bcc79b4f5387260d1a7a8c02502ad3d3e06681569b4f18a46d34f4d892e24327a5c5bd0f113d260628ee29e8f109426a83a1096d320e30e8c829e8b24d448f856712550f462b8892e87930f241e885ae9e871bac13b4f41884a0e7c25a4f3f8d1e1daa79ec3a519cd3cee2cd85a507a53ce61c8834a9e6f07541304c838b7e150464185429e6b07540144ee986063ba218ec31d068d3cce09980e89ab712b47228d5a9e6304bc08642998c7a0a6248ec56b12393cbe05382249e5b161c2a04c7d8a8631f42a44cdb89e6336a641c1d519053cae0eb854899cf17646734d1181820432675c4ed19d50ff67028c75071a34441fe84be9e5313a47254f2781d606aa725c8f71c9612ec25e843b1b630ed401448f788720ecc25c460f8c1e23ea2d3c65111ed0c1e6d885a7060d3c9663a8e051e470e341b34e33886638ca711c22905ae388a6e0c5251b813bee08f8efa8bbf05f42ef4ea582323a9273dc1f91cf53a660988e989ce3047c7384dfb871237ea1f7c4d507dd36463198d90886f195c21b443d809610f23c2c5b50f091ca61cf87289e070e147814eb3817e3aca767c1f91d9d398e1bb8e629bfb0e3c6fe4dbb8c6636ea15fc4d7057d1ec621287b0997f00b465f4e2f845638ba769c3851da53bfe0908efe9d0704847414e8f815a3a3a1f3c0ad07cd3a2e1bf8e8a9d0b047474249e583ea2792790c11f01b11af605486bc9c3307e470c47b989ae1ee278fc4e51a99120609784809def0e5c77b4e13872e384a2a9c38d0aa539061c78e409d230e4c7484e218b66388273ac19d1ce9383e0988e0e8f37172c3cd4de9871237a26c9c4df1b251e2e08b878a9c870e1c7214d61870e35821f8c38907e1330e1c38cc2987700dc61d4f1d8bb202941124e2f840a0b9c15d4307860e38ba779c2331de5343668682c09e370d2401080929e330e5c2c444818902043a76dc3471db60d2a78bc61b0a8d3c561ca84ac88b71c8c3a7445388a6116c3054f138bb23c460cb8d2e9e1f392424e4f0d807e04743444f0b87f63c260ce8d2e9e0f17642024dd187263742782c53d03b9372605c81231b913c0e0ff8f0182521a22769c1291da53bfe12380dc9dfb1a4c0de4efb888e39c26accd590b013be60b888f08d971b4c3654ef7879614d41a74085810a020c2d74ef5840e00a22a9c55307ea0da2779c231005139061e5853f0691027e693809e86670dec22083bb1c820cca778c5970b221cc43ba83eb0bb6153a777c5d7061e19a2776c5270a4a18142fc84891dd70e241b445df81561a7c05045998bc2177c2cc488f89e2223a774c2350e113b9e293852306953b9621984f9097121f605b887c9beb045c6fa4ee3825a09fc0854ee18e9e127a61bc4030f4a3aec61b85d1080d37de1e6809286bb029c1ef835c819b03346fb4edf877e3b7603980a9011d3b6e2df85429db3005c00981331daf0e540374e699cd2023a76ac38b00dd3a3e03b8e8e9cb7068c72d4ed38c921282768c38907ee0d9a767c54d03d53b3636181b49d9711a42564ec981ee3b1e35d835a9d8b18f42c24e63888a0c647018e63066d3906720849c9d8704d415a4cab86b632ac19b4ec18aae07ca75fc38d06d53af609a839909593aee18d8387068d3ae605883bd011d3ade03a808e9d6b047c0bd8ea49d6704640b78d2301e921f608b8de710f93ac60398eaf81520272756c0c702193aae36281b4851704d46534285850a0a2c3054ea987160d9a753c6c503793a9605b8e709d47065c6da4ea1885a12ea74fc013002e01ba74ec011002a01ba74dc37507c61052749c19b1d2511ee1ca83f308f60d9a74cc0e904a6096c3054e9782f639926f5c11f1bd53a5603e807f0b5d3a4e23e8db49d2314f41a443e787ce05fc04e4df9872637e2747c3e501393a360c18dca9bcb00b46f24e8b863215341ac4db5825e36d2744c3cf1b9d3a1e1998cab8e2a1c7a280c5011955347e68f89168447086411185ae9d0b11bc07a43c7878e01fc0494e838172091c06b4e818aae161a6f7c3931bdd34960da8d25093939fe29d82689cfb04bc23e810c9cf701041bc854d0d0e1b740f44e79823202fc0b78d2301e534d605c81230886036469a849c9977031465d4e7783ea06fc0e94e7587fe34ba738c1b5197a03626e3c38707fe3582542c03106fa33c2478c077013523b60408cd4918f090c5428ab904922782462c0ab1379230e08b887d816e03ca43dc52510f623b419888c70aca231243dc5710ace230c19888f090f3148c292887910fa15ac43d4d3d9ce22c3c1bd8b26951339d469e8a9a93cb09246e348858d5a0362441ccf10c921be41564245910a220a121c24513ca090c4ed4245848a091c5444e7583fa07e45404e73806200bc5484e7187060dfc57f4983815e02cc4c14e6f805a00c44f54e6d84b2397272bc38b1cad23de3c48705058123ce2588a2491db148c29288f711da15944794d3781ea34dc24e48858aca2212735c0a919e139a634981b49ccf14b45334e65823203d2731c7170d71238e021803f14352386291852511c6159c4704e618bf218142928527091e12341f983689597398432186451595398656886471659397e2cb84b49cbb) (q (ReplayFast.packedGroup 6 0x3c9e7d58c829a6f047469b43438c361194230834319ad3c16230846509520d226d2cda5096d321e0e08f048f731254288444d8ca208142db878886cb13cc28943538ce20d94173822b0f720d4c42d8fa311f21134489813d1fae321a226c67106a6216c7d188f90f720d94173862904563c7c7198f2686a71ee4338836505ce18a4115835311f2113427984ef1e4f3efc7e7444d9a1a244c67d85110a26241c24a840d0832109c26788d91f9e0e8439987b50f6602543a083ab19da3c9c25b43538ce21ee46868913100e200c1dc836505ce18a430884251e96132c27984ef11b2241c7e783a1092e1ed43d9873d0e823f4c1d5847508e6146c28f8521096e03bc1a981390282003c0b2871b01a211327a5c6710f723434489842502da201c40182e70c52144c20c88d91f96134c1d087b50f663f4c1d5851f0a4229e47d484b6990b04d40998317033e05923dcc67106ca2324642885b1f4623e47ec8913073e135c3dc813d096e179c213890719f613ac46c8f4b10cd3f6642d82e70456324446c8d931f7f1ecc3808c87990e219a7d1c3650c5218443c98fbe990b19c41b282e70c5208ac6424d4b9a96197a642cea112262324402865110ce321447c8c871a0a1eec7e588d909e633ec4838fa318ee184c0738886990f081471182c3110e04e46434c858c22109479a84c30272321466d88d8990b3f2c2698c849f8b213c07888fe9d43052c27484fb1d423f127ebc6710c5234142c787bb120e3f2c46c8d6f1256172432f84d71e7a216a7eac32908c93f4e1b28629045619443088fbf084a1e627e8c4dd11fd3eee1a987a09f4f10ac2518d7e86cb0b841b2458f9a0a1eec3838681084e133c32f858f096d0d96338836505aa0b9c314822b0ca2221c3098fa71922244c4338e2f1f46241c25184eb0a213e8e68287bb0e06109c2678fa30f313e9e33882d505ce18a446c85cd10ce38bc68287bb1f96197c7d389129f073e0c6fa4fa78996144475084a30296351a1b2c3651b2f19c447c4abb8ad61e6a2c6c31115750d961708fa705aa18441738629045619447dd842519fa19c437587b3110e219c1508e2304ea1c0c7e581e10f32368c46c858d1256197c2e884cf120e0d946cb4fcb8b9a134c32f4fa79f7a3f2c7d34fcf8ce2241c46c8fcd8b9a136432f4fcb9f7a10fc7e4c4e9029612f428885131f820f1c09981629f8f13942894f379f823cdc03480e318ed3efe7dd8fbf087e3e9c7e2c4e902963f04288813302c93f0e7e081350a213ec631d85d30ab93cde6b88fc10a2217d43048f369f4f19c4173822b0c9a18a4308885b120e13742118fa70e7e1d047d84fc18a223c542894fbf9f763ef671984e309ee144428984a5083d3eee3388912826f129c07f80e3056604da6b7c4eb1add3ee60a380a3035d3ede048814702cd336e17e8cda9f6b18ec2464f37856604cc1314e1f8256043a19ec61d1c3e16fc1ec83d301220cf479b80289b670a846d94e218c22146c71045498c3a1522718c5d31c613d7611582c29cbf08ac327813d1ea63d7472f41b98a3e14840dc8a749f671b0c0db4fb18f6a3e8c3cb4f4b8b9a364c7a587b69f5f3d4c7b54fad89a219b27c5c11319ba3e2a225c6110895388679f8e209f5715fc0374fa9827e05040dc4fa789ba36ea0dcc6790d9206de0db8057037113fe0a584fe9f4b04b40874abb862a2aea7d1c58d0cbd397e72f82c29e971944102839d1e951e4e26b866d85ca08ac3288425027a3d4c25b85978b2e164c64987928a0f1754283866c9ea70b94115813d1ea51b963728d449eff18f47bf4fa185d2388a667c2f9199d3e7e326851d0b9238b27cec22d055e0a42183c2dd060d3e6e05281b09f3307bc1484db191ee36c425c4f8f85ba3e3a7cbc2e11f2b0abc18b415582aa36da7c9c5b30f113e460b2816b00f6055a65cc5f30a4630ec13041c5838a182a11cc237047113ee0a584fa89ff0ebc27f84bc89f713ec65c4e0d84ee1bc43a345498a923832772c7010bd231ea0e4c1c90051336677285a519b134460958d109eb30d4463a4cfd8ca21c0467e4c858cfe3212674c6530bae33a26bbc76d0c95336627c8cd8858f0b1c2d74cfd8bd21e5a105c3a91aee33f421c843b041616ba226c33508990b7e11782df0e130c243844e2b8c5238aa68dc5cf0ab5141633a81171a350c3e31b85d70a0a0c3a79ac4251eb1152601c80370a91383679a8e0c9f1f05241664f8d8bae0c3e187866e9f1710ec6bb444b8846112a7c4c42308e93e1e1d483d89aeb05546ba4da38a3a368a7c2c0d71f0719e435644378c7e10da7c0c5a90c153cf62798f3c9eff17442ad43fd9e4a0ff447b45e98b2a17a415d4d07845e341a7bec3830d113cf620c8f3c9ef7133464546db83ce1b6c3644f798ac638127bbc04900961582365c6cb03a51cde39b84149eeb05dc0da4f73813a3dc669481b49cd301d40578e689edf16fc2a04f6d997a06d27b5c13d1e8d3d5e28e8f569deb237c1d784e50979082e1058ef49ed3052c27484ba9ecf14742e587889ecb10cc3054f6389de04240d64f61804e0cf47954239847200a2710c3311c413d7e0f882909c7b01b42c44d0d89d2052c71e4c739a1a31ca7aec703096a3d6e2c987989eb33d4c6394f578c621e62793c1391e4d3d562e786350ab9112e24b844a9ea719443ab875d0f32) (ReplayFast.packedGroup 6 0x18a4045866d099633441a9819f011618a430882e5045604f479a88cc8117022c212819f0c2218a4115865118f220f442d87cd0f9e130c1cf85b519d6212c24b8cd1099613c425988430eb21d5c20785c70e621d043cc872907da33b403980ef0371022e212819f0c220d4c314822b0ca2206c40b893710c22334261839f0b6a022c15080ed099613bc279877d121a237c3ac8757092e103c2e387310e7a1db43cc87b10e520fb4225864b0a3e1484196807301520354069857b0f4103b60458353126e067c4668861045603b4486886d040a0b5c6398139073e130c17e84b519b606bc3ac88df012a1cc420785c7099a0fb2076c08b054208fc1a98937033e23342da839f10c2205c40d84250c2218a4115865105fa21b410282d718e604e40a0813f19b606b446f840f0b8e38b428e851f0a4224cc33986c3036e29645368e17083e0e5c7d8408b86a624dc328822b084a18a40cf88cd0b6a0e7c2618861102e206c308888d026e243424b886d0402132c279877d0f62237c3ac87570656103c395873d0e821e641e1844b19da148404580ed01de3e12100c26b033e0d4c40c881d126e194411584250c5223347108927026e243424b861d05c20e7c26188610c220804171831705360acc25a8fb900de1d5c049873d0eda368c22584490c9624cc06883290ac6174c0b08547028a0754087802903620d8410e855e8403067c1a98937026e08ac31488cd121a0b841cf84c310c2184479a813905fa12d418b81ad0eae0a6c713413786a6194411584250c52067c4668e21124e1874430881d103209ac2778137098e0b8c03784a50a2a080464a841b07120e3c2a3848b1c6215046508f110b36168411244c790c204dc2778651084a23347108927103a20643088f350272131c252806e898f218440e88190a2a080630e82e105fa3ee418b806f192a024c1c7854704b205820e6c4ef0a21067e2a28201039a067c1508629045633ac26382e519a2132c27388ff1f8a108c7068d90898f151410081cd109e139c2634545884a12bc10081cd0c2218a41158ceb11a63eb443884c709e2210c1d085c70ca2326c4118635040a16dc42c851d1c59131e66881cc88eb18d468d420198f207360cf82a106a608ac0e68201122e218417286291c66243478f842301e2237c13b84db0dde1d1423a4201839a0d4c5118860839b07341a98d0d122d0736328819f0c5210940b682a1047e184421f83530456206c40b84c709de13cc48688df092e0e843ae85c70ec221b410285b71c5a146c28e858d124e24cc2df85d31052142c0e684ad1c8a0e441cc855f047615120e6c2a10c52045409a812f141e296456282730bb6104c208864b19e61e9c0e6820090530c5456447618ec20d4c27988df0b8e13bc4868497033e0a8411f861104d63ea456f8ab7190a0ad23b0c3531fae067a3aec353126d131e212819f0542184421f83530a22144c49b8419083a237c1d085c7098e3f0c48684cd159a3ea2263c353103a2064253806e867b1d5c3ae87991a0a16541604279872212b20cfc279033e20ac1a9888d0c2218a467588731f5a3f6c43b427998f23f8c0cfc829033e0b841dc86110c5208ac328833d19d63f646688423092e132c27884e71a7e21d4263884f1f8a1d841728dbb0db21cfc3a387970de21474290827904ee0a8c0f3487588460b841158651056e19b442188750f0e1d142398355197f357c42c48758fa2194c28d851d0a32215442c85bf0b9e18d443a8091010a059a43ac61d1e9e21d219ec2e10c2210fc1a98629045619441358819103a21841728a23122e0ea47198f8b1e6e3f642658423092e03c46dd873f0e8e1e5c378851b143e09dc493850b05360cf2511c61106a618a43368fa30996353446f4871895e3f84268885a833f31e41a98d0d122e109440e881905c23edc3088629126e21c426584ef09e63f6446f84970742171c7d4851b0a3a249c49988750272067c0a284b7062e320c3ab829b0ac635da43ac16501c6037c793487186a6207440c843f0a2621c409b8c9e905320a47f18875105320a424b842308d21844314822b0ca209ac63c8cd1099613c42738cbf1f8a11d439f8797165236045114cbf88461844314822b0ca2397c4218f7b0eae1d7439e8f570f32341422588590b2a29d46858cbf05c60b0a2f6c5ed04ed21d6414842308d2184421f83530c5208ac328826b10ea245c6868f8b10c203c451187870e8a3cdc7d5c4cb1b2121d624b84230c220d4c314822b1cbe2184170842308d210fc49b887109e6237c7bd8fab0eae146c594873d124e3214224861d0b7e12b419483990a8121c61708fc31fb920a67ef83531fca21d4308862918f221c441484251cbd3f966758fe386a622327f0c85b0cda244a7efcfdf1fb318441a98629121a31e47ec8cd09fbf33ac719861106a618a440c881d122e109472f886109de04dc64f85129fbb0bf418b4c7989ea31e2438c8711fb7139c6684fd989ce234a7ebc2d710d93f4e17085111f8201a40998c7691a723fc4258fa30cda234c2658d4c9e6f0b8479b4fcf80da107a25ac4251ef612d409c8cdb11bd323e0528c8e9cbf0b9472f4fbf881e29b27d7c6731f6629e27d4c3530c5208ac7d44fab8742171c2128fa98ca21b84226886c9bb302dc6ec4fa3884a3eba7a5c3850d15369638083ab1b49)))) (q (q (ReplayFast.packedGroup 6 0x159c54d81cf10d11f3e41187cf05ee0e2c1ca8391105221742918921101a202c292892d0bf2181c14989350ace29fc3f28af89053148c490880d1016149449685f90b4616a430382f9199e3944148890902063354051840511b630ec1aa8a95163a14b457e4823959624d23f2c17d02e6272c52787e3818a23b23e7c80d101617e430382f705261f36097806e8f630bdc14847af8a4614942c047a7872e15823d0c0af0f33047c0d947619b2e23ea2c8c63708661d821d7c3af0b210196032806709591e4e2e786351eed1e46673859f191d1e262788cca8edb0e2c723847f004a0d9a06dc0db0016074a3b0c0470096124a3aec7e50fc600a204ecd4101390e8e1d184b68e8f01cc7b9474384e207a239ec0c11b150b360258ed4845f08bc16642958522066414a472989da19aa2eac2e51b0912462488f2e8b231754205458f9e4a186c10042c3899e109c2c78da505861ecc2c8865e8b3f0e241b5443b8c5a137432f44398caa3e04260442d8c56197a1dac439087610b42cf83b48de3388c63f81b88d1b10946b3466d8a363e4a30fc09107b516662cc8fca8a0f0c0428345618a4a148c2c2455d8ac215741908f228c3b05243ad460d80f600a22f6c6551ec9179617b806f02020ac414745b98b960d5428e868d18f633343968e370f3515260a78037006a09921dac3b5075215222bbc22d0b7114be450808b116d0cbe19785770a5d0e96213813d096d053e2f78c9b0c3e0e940a788fc8b1b0e341b4414f874a053c65a88bb011617b445245518b5a0f4a2a2c6271aad14c645d808b1149145617d8d0a897722841a988b688130be47ca43a5829e0e943388cb5116d0e960a783530ce20d3e2f688a084b704940de8cef054d072e48a84f71215072632685cd073a1e2438287b70bca0aea0a7c14f0ec61e3c3b587af08121bc449a81c9122a072c0aa88b90b1a183c42f82e90b8a16cc2ee83a511ba103c0dc825a829f1024378861f039224540e58155117217d42c688fb0c1e217c174814f119635c471984e5121623740dc87b70eea1e6c1a74409926a072c2c68565069f19b449741cb839224542fa8f690c3e1bc447d858d126a072448a834f121638cc46588a310be072c27b88dc83971714207839d09be364c3db876f0e62053c1f585630aca0d440e5434f8de2228c31781c9122a187c47d864d0b1a146c3068423074a23741a784e910be364c3da8799045615121a7c61f0de223ec2c681c9122a18742fa8d7111960cc4204834f097510260e4872912290e960e489150bea32021a7c4691146217c66e84dd01e230241a7838f07221452193c56510ad096e4658e331215072e718892e8393183430f858d0de2096c0e485450c9a146c0e588fb126a228c21285c50c5e0b9c11587990d1e1ed43b5865f099e242c6b78dad0812232a0e5c64d0a3623ec49a88a3125e1094317822b0aca1e4c347885f0ed6053c3a141c984b61bc42c6861f0c1a17dc2fa873d102a204447d89350b660abc65a88b90cda24bc2b2862b0e8e217c26b82e9057e352c32f82d511961edc1d284190ede1dd4298852f0aa2153c0e5832903c20d4412f8cf707aa0c9c06f85a1012207223a3c62b0b1a187c47d85f70bde0be42dc8f9d1216078426785510ee20eac3be87439e7a232a39ec6f10b921714336892884b7187c47d86f1126a237412d8545996a22e212dc3a10b8e163428d825b10be15147b5425b8b1a146c2d983a10b8e096c2a2c759089a21aa12dc3a109a61094326858d0a3612dc09c82e10a8a05943c4825b0f6e0c5c17182f91f9618bc451472b85f63e5a1f7c63107dd1bc637889388e5317d47b446f18bde326a336c2af05ee192e2fb85ef1ebd183e17c8f96859b0b6c16645ed85ee3e5a2dcc2af199d1656338891e8b1b165430e89230c3e23bc2fb82e105ee16322cac61d1246187c47785f705c23e5c2c6c89b011635a4459455f9ec6228a2a2c20510d515062b585651245140e1c5836a898f02147a744b5818a12ce0408156889710b47b444498c36150a185c1090a0602940d8c30b036110262b1814e8787128c2158790876701cc04d4361872200e40228d1486bb0ca422f432d9a6e0004345432b997a0372152c0b71bc90a8e3038cb8840316fc7b041b98c5a3f320cfc2f31f1d053e30a85b88277185430741378b7636a2076c29b081103562fb8cf881a707e41ae408b81a63f6c04580d319d623fc63c884f1f8a035414d82a105fe361c43b40d585ca108c30886290456035413b851d0dde24443a28fab1ad5034e1a980ed111a0a8404589170c2210fc09b82d51f7a24347e4842310c2034c172858c826f0d4c076888d0542022c48b86110c5208ac750886105ca3ef4486842301e2035413b85950dd61bbc38087450586364409c84db1de903b61a980ed124e022c48b819f119a207440b881b0c2210fc314822b0ca20b84750886d10c208141728137121a3f4c21180f1099613946c888df0e861cfc3a387310e021e5c37882c30a3e148413b813b054a0a8c49b839d081e171c1f683eb012e02647dd41378f5638d42cf83b50766053c2a440ed86a6022c48b819f119a18a411580ec81df138c28940ed8ca224dc71084231f7a243206ac22b0ca2108c07885ec81a70b941a986290456194467e87990dd61c0c13b8d0301e20814431408b8c22) (q (ReplayFast.packedGroup 6 0x1bec05d8ad0817b003456082470141002e533800d15820484068800b015e02ac4be89b7101a00cc0ae80451e161f8c4638b0b142e2ad40bd8dd88177148c29281ff0b062c3a005c00d158204840de800d1582253c28c800b01432034548400b8d8e1bdc36286d10d52048401681fb048e3bfc06b82ad054e001c00580bd017618a4308868903a2074c34785bb0ed60cba006c899001a1aa42918529014225f4019807b03b205745488ad90492299c08f80d7016a02dc66a8047142d02865338c09001a31fc4db80a1101a2a443d38b0f03fa0b2c44e86a9005a168c2d5811f01ae02dc50b891d0d1233c434f86b9076623c4540822498ff302416580a10f4e2c3c44c800d0d5201144068081152207f4533811f01ae02d405b8cd5142e01a40cb891d021608741358569154930260578a66913b010444e8acd92122a9244cca41017200343548a67023e035c165c23f1cba2a441248acc8143299c44c89b701422a943508041059600b408f880d152207d434486c7036a05f45758a8182da2a040b88a171e92290244ccaa111312b5612480d6954316a42ce8aa091330284552800d0da22034548897d11322b3618a8ad893cb22cc583489984222792350cad515fd02861658aff014202b42c2c21d136d0b2e1b88584814302844848281142e045c44e802d19e21ae447840a1921209f45758281142e148c29488f10d721a8410e89b7031e02841ef83e503b22bf4548858d03fa2c3a006c6b511e22a941658a17022e226401680410d6a2b343428ad5001a2bfa56ac0b314cd003635a82cb159a285c55286d70e3e2b541ca8389072e2c0c57e8b0f08de38642a6800d06b52b5655282cb142e1ad405b85f90c0e17fc29285f318122c0c730843d15fa380c56a8e8498132a941658a170d6a302455a850b1615302605b81170f1603dc56ac27315022baa566ca170a4a149c1b885850f4e2c3c1bc8afd06d20dac1f983f708d22c2c4db81910f15161629185250b090b2e165831315d516162c28d3c85970b8c2fc85a3059619a412142cb85c62a9436b86c50b56181c29285270cba2c2c18a8a670596047c44c8ad50f4e37a45668b0e95ab365457f4acd95fa15340f582e711692ae605981b49133016444c4ab588d21494293846d08e22c0c2818afc95032ad40bb8a6691e3149429481f304360a0410e826b15d6285c4db818f11852276020803f154a0a0450b48998d8a06f453341e183c2226454081f70a4614a415586f30daa07940df81d9152122660928a668ad301045488e73037e353a0f0c1e1157207dc02085230a5209ac138826d142e2bac39e816d0342066453389b7148207640928acd11e239cc6c441e18536078429185251502302450b8dd504e22b5458788990ad2227256ac3710ac12ae64068ab904e2285c56a8c0986e224742b08b0e95ab203455c826d15d6299c56689eb1522091c0908e6f03ee010467886f915a32a041564acd81562ad248ec371123a0de4565c88915f92ae64f5812103ee2a440df824703ca1b5437982a695032a042b083990c8e2c0a55ac221136d2a861e98dce9503191458743e780e6149429383e71d5e2bfc1ef83e91dd62bf2511c047010d24c6484822490e3197412145958b2a248a2b3c5670aca24d2414c17713390a8e498829f82de05c44cc4243853e090c43882a303c21ebc4148a2285470a8c48487af10522ad251ec04500920892511cad104da2ad214fc2a31149090e15188a50a461494121831110520a7a4d8ca2314b524c650281831341152601a85290a4e02040618028853f160457c424395022b544388ab912620a8c30385f3053e284c121854904c61cf4060816d0342335452f89b100e204940558f710135090e121888c853f21c455c82a30a4a14a4138829e84870a8c292852904860a7e0f98aa0848721c455c829f047e0a8c291852904e2284c5658a3d0256090a565c23f10e22ae429185290182090e0ee8242947b042c0b68199034228f452f89b101562b167b888f09263011c024893095032a043038d69152b22ec7eb888c950314a429185f310e2181c0ec826094db2834515854d1435288e7298a569263284c1388aa090e31ebc2918829126239744388a9a92630c543d7882906262be430385ab059617cc406826715362b9c43682111322056452782b9117514c629888fc925b0e3c28b492989de1cf2490c92114d5234e1ef8cc2905320a4469492586f20ddc596492194ae153453f491d86fe0e1458149098a4a14a40f948ed86d22bf246dcafd0a5a2a52469c52312421494496856712691f3e3e78a7e8b070e5c2c148b392fa0efc57f487190e2223244dc3cd06912226292852708fe0daa43bca810a5a2a9243ac45710b921ce2fc86070526086c6ea47cf9cce294a151c7cf105221d43d782a3047e17e4303852305ee0a44134887285470a8c170888c85470a8c44647b1818201e466a42a390ea181c2fc82a30f6121d6157888d0a4a148c2c087cf10520abc72e8873953621c649381cf10d921a601781fb1a61187e2d4859d0c3d218e0d18e7c8b1b1494293858c90531494414485d87223b9a414c8290ae2159449848298a46149448e8924904717e43038221043a0a42406c5230a520762405c0091e411f96285840a8f9f149429185810a462484292892d0f9e0abc49a8e5d1112) (ReplayFast.packedGroup 6 0x21e0058517071e3b9c30285f308c200e404380e5008e01ba043c00b0a2e0e3c77386050be611840728d7f0a4614a404381dd001a02ac292800b071e39843d287350d56238c773843f01761a740ed8991130e25744c0896908de07f434541db801602ec34e800d0156148c293838f06920ee401c8edd0d2a1a246538a88810f14940058517071e39843d28ee70c0a17cc23080e101ca35fc21f80bb001a148c294808701ae07743514087801a002c05d838f1dce10fc2928e610f4a00e429187b10d46076c04347b180160e3c01c804500dd101e0b784068e6b249458a838516391aae093811914411a8e34e88e3139627044d28955133226ec1c2812703fa02bc350c46f0d151a76017802b12d11a6e0b88ac48d3302cc462460d932a27bc4f8859f87ca1b322c2c02d005e276a2b3ca2b06f2286a04fc52510f2027c2b385711101101e05f8d36812b298c529821d14ae06fc05a89d70c0a181c50280cf04e6057470a8a5f0d4e2b52006c09500162684406800d080e29fc30385f30b0a21d41b08a5b1c9e0994322809e8b0b00341c78ee7008a00e430285f308c203940374407871e15821a6c6990e1e1322006c7af14de29fc00685db06c2296c3228934848b0fdc661409f8a4a091443c40958016025404f414785ce090a04ac52507be330c53583e507d229bc53d85230a4e0e3c1a483b90176259476e86950d563b9c21f86050be602544eb846102c637d47498a04812b02ec4b280a900560e3c77380390a4614a443a80e714e60ddc04a8a051e1a0774529856103fa29fa04ac0e112ca02a40158095008e33540438147069a158453f409f8016148c2928527013e29ac6618387069210642918527070e0d241dc8e430a4a330c02580950b4616a430285f314de101c72b8a73070216142308e4d034a28ba2c2c5a90b3a0f622c1c52503a31064661409f8016074404f42a5822e0a922b4c6dd0d4515261bb8f00813f148c2938a6f071e02ec1a48965077201cc054808f013e1a421f3c28112110d361bc86d9007a18142f984951e06118452d8e6d14a607f47868a050e7a09ac1408ecf14ad07461a881d100150b6630285230a4e17cc1a68349072211820e8c5a90b460254206840500721f9c28b839119ae21720d2c0ad012a168c2d4852519861e941ef8407082a121439a82a30d3502ee2918527071e226a048cb2f162e11c4512408d808e031428c400d94fe29cc2c28a6e8017299c0488b0b03a2290405d89b7001627ac055817f02b6056456c897d001a01cc1f3869d0119024600589eb03a2290405d89b701223a4c5338a1702ee05640d241d1817626dc04882d90a16395c5338aff15fa05c40e88e8e85b302ec4db80910a4a149c5858a670a260e5416c83df07d223b216cc0ab03160b2e6e581d19a4e3eca0d2c97d017626dc0488b070a16395c57f88b315fa0f9435e40bb960e002c4f580450a92290405d81a5142e299c08c82cb03a225f44598e6883a302ec55041a581762bfc022800b13d6024458380350182074466a8b0b00e201e44be88b30162023c34c873b1d362bf41c58888817718142d48045001627ac2a484bf1482024458385f90b46142c53386671616090c25881750cba2bac05d8a170342213a05dc09114ce011400589eb0a9229042858b0b02ea02fc55a80bd1d2d02465818a67024e145c3508a410176160c0488a17017e167c07a80bd8d663eca048c6070d4216ac00589eb0176057c1688ad914ce29042c186050b5212fc58181270be611745838035008e03046648cd5047e024403c860d136e02ac0da86c50e1602f40d28aeb02170ae416c40bd94ce02ac3508a410176160c5818127036a1b0c6938dcb07be145c5858eed07d202f205dc6a114ce002c4f5803512fa02bc2b48a170182288c00589eb0d4217cc302845d14ce25f40578569142e16a42ce83db148212fc05d8b070b56042c28845698d42290428b8a671606167c759410b9992068c683860c8177299c4be80af0d42059c52085171606049c2f9860508ba002c4f5852702da05d416581731616285c5758de902560304664810b1dc60a2457e825d04d62b045528377017615a2350cb0314ce049c00589eb01ae056c0ac89b715b225f4055800d00e63bf4046460d8c1a2114261c4c3109d160e00589eb006a160a306c8c1114e04f441e459f88d211bc05e45858c86176c49a4583859605c450b89b7008e1ec21b5c0af1d650cbe0228d988597002c4f5816f02ee290406b89b6855b215c4248355108107860608cd483a3030443140f7823206d206bc0450a9102f657e80a18a4a149c2cf400d84220282005c00b001a2b040fd80a08017002c0068ac10242074450b80b7017a035c35080b7007e2bfc0068ac1024200b429285270d4e1ab43598cf106e20dd457e836b08d203dc1358271159907460058aff001a2b04090802d008e074415686ad03c20b2c4db803d0d0a34744068a91048e3a0c06b8a41016a0cbc28cc5290a4e00cc306432f92fa279476e42cb855a1ab4023800d158204844068a91048e3a0c06b8a41016a1f8c0cb80691046042a0f0c00d158202b44db81e105950ab600586a105590b2e10e8aa4855b002c57f81d1001a2b04090802d19e2010401e8585154907461b8838106ea2b2c581400b801a002c52080b91582048405e80d70d5e))) (q (ReplayFast.packedGroup 6 0x17e430286070a4614942f981e11cb6041421c8f8d0142090c05e89f913ba27bc468854d121d02f6002852d008a00cc03c8cd5016a087402b805b01260ee405e87190e361b7435880d9088e2abc58b81bf1c3102f60028339066a111c18c8b16817701e40488221014e021c3d385f914562be472d8f8d10e22cd2048c087008a00cc03c8cd5016a1e9c294852303b217e42d183df07f60fdc04880bb044219bc4388af8817714a429181d90f4e01e4022803319aa02d404383df07f60fdc04880bd02ea02ea05ec21d000a28dc5198a431d1606fc39286dd1c3102ee294852303b21e9c03c80450066335405a808707be0fec1fb80910c0e17cc2fc86050872087402c80050652168c2d585250176088433782d3014a090c05e88770a5a236c7458a8d0a9a1c9445a86dd05ce07aa05ec3f707f60114019807919aa17e43028523109a133c423848901f63b5a05dc0050a4614945048a6d0a5a23cc487409f800a00c42918525037e14b433a8141121d024630385f30bf2181421c821d009a001401885ab0a4614945588a971496289c58c8b35037e024418c852d0a9a3a2c428890f0e3e068433a82d3028222c2048c17304422bda043c08702da05bc0bd8dd707f6292a043c079008a00cc66a86050c0e03ac0678221017a02d410e804500ae399407984690142021c139827115de2af474281311dae2bd2043c0b515523a1476c8aac807703ac02b805b000a0f7c1fd83f701222c5c07a83190d721c841ab400d949e272c7858b3480173474354880b011d0016005808710ea0e4401c8561000a27f40e889ef001a07fc0fc89e105162772006c00d000a002c04388750076278409280bb12b202bc01583910ac227f402183791a6100ee00680bb0016021c43a800512b202bc015839105b215844fe83b900720d8468a8995008e00ec0258edd139e27bc34a81191c0d00160058087072221d405d8561001a181c2f98005015e02ac4c8895506c22034132897112d2091c04f40058016021c42e843f000a076c43a82d907720d320e8c00b010e167443a82d90b5202ec2c183d8800b1674005808710ea0b642d480bb07b21494200829f000a07444c0400588020a7c12d800d023e002c04383910b3a21d416c85a901760f642b083b910ba10fc01c81a51dba023c03880050012379420a8eb50ace011c4448cd5018a290a2b3c5250ace09144cc4415810e002c2928585048a105452145859376395c4e344158a4a09147858b188803002c04383910b3a21d416c85a901760f642b083b910ba10fc00680391322069476e8a4f1396011478587e3166a3ad4515429f8086003408f802d0016021c43a82d901760ee442e843f072200e41bc825b054a1a146f286a900120374047823f12ba397402389691a2a3bfc4b8425b8016021c05d8391007207fc0fe81f904b625c4145896c84b7002c043839110ea0b642b083b91dba2034544821d1349076e0058087072221d416c80bb0ac20ee442e843f001a27d44c58b3103b6047c0578b1700860de412d8edd011e2714004821d0d46379212dc00b010e21d405d800d131602bc4fa811f1df9076e00580870176262c2ce887505b216a41ec83b90722149466182451cae22241ef89c5165e28940c886bc834b02bc6f58db91d6d02ee12d815d001602ec04388750722003401c86050c0e069434c804500f233543e680ce834b096c0ae800b0176021c43a82d90772003414f89f113a610044ca817103b61a94693873b0d8606d402f8415034a0f944f741db801a05c4005808710ea14940ed8dcb11a627ba200c5290a460764005808710ea0a7c4ed80bb13e2096c0ae858505b20ee41c8800d00721814303804500f208741b08cd513ba2784067804103ea049444489ef06ea1ce214fc25b02ba002c05d808710ba10fc1c88875001a00e42d185a90c0a181c14f804500f20d8466a80b5019e39c4097888902da029c200882308fa044214fc25b02ba14a429181d9001602ec043885d087e0e4400680390b3e345414f869d0d562804005808700720e443e646ab817205c4738469d801a047c005808710ba10fc1c889ad133a26f44d2899903f622244dd804306ea1a7214fc00b010e217421f800d01d60a7a2cfc00d023e002c043885d087e011c02587b10b3e0a7e05b8e71053e20a22cfc00b010e21d416c83b9001a286c4cc8a0106ea167a12dc5290a46076400580bb010e0e4443a800d0072168c2d486070be6099c12d86af06c2345434c8047009610143d886ab143626645048a1307ca09243ea46ab801a047c005808710ba10fc3558df48f63003434c800b010e217421f89bd143a05dc75246fb86ea33c2357c00b010e217421f825b001a047c294852303b221d446380dd0d5e1bec05d87b100b202cc34c8ac7043a0a9c555826d04422bc23d8c00b010e217421f825b001a047c294852303b221d4463873581ba1aae3548ea684b7002c04383910072096c306c0470f99096e006800b010e21d405d89f1016614a429181d913b6273c3068873118e278448481fb13ba09c412d460d801a0464005808710ea02ec4f882d907720e4401c83611a2a2654025817713de0dd430646a38a4614a40ec8a888d3b02e46f2468b870a19240ff8d168b3f05c42cf434991c223920f0c04703c1076e0b88e8e810f021c00583930ac1) (q (ReplayFast.packedGroup 6 0x360068a05006e003400283290b5216ac303859d001e05640af8a2f14ee297c168803b14de0f4c05683bb1342229c15c822114c500ee0068037001e14a429181d902b228bc53b800506521e9c3e7803b13420a8c03b8057145e0a8c291852510aa246c0d4821b1241015e0068057014204141f984690d6e29ea01dc5290a46076400283290f4e1f3c292821d0076248448d400f806e003400283290c0a17cc007815d13ae29dc2328447001a297c4eb80050652181c29185290be607640438a5304ce02344d0400f801e00dc00680050652181430385230a52033c02689a1145e02b41518a6f072a07643d387cf006e00cc04f800d13ae001419486050a4617cc53b8465088e1fb443e8d151361003e01b8087012a003402b800514e6275c4d08a2f088a02dc05682a301b229bc353800f01421acc7428a6a812b14a429181d90c0a001419485f308c60034303815d14e6275c52989a114be099c222808d849202b44378a6f0f4e1f3a043c529006e148c0ec800d00ae016402682210129013601985290a4e0cba007c5f90c0a003c2474037810e02a4058800d000a0ca42d4859d0a4a00dc026808d0142142c50289a114d629dc53d87a7043a11c41e0892107b622fa046c0b1001a29ba026ca6f0bf2181428589a10076124a01bc0870162001419485f90b521814291859d0be600dc247848d09da13ac12181050b1a0f5c593845d009900de043800d006e023405d8a730146281205dc005065216a42ce83da814702a4006805700b600142918525134229ac3d3821d063211bc490835b117e240438e83310e921272046c037010e02c400283290b5216741eb8a1d16222c7c2378b1f000a0ca430285f3164611741e08441117900de04380a90162016c00283290b5218142ce85250a4e17cc0508ebf06de0f5c50e89bd163e2c9c1ff8b2508da023401b8a4501ae118c4f88445069102362d485250a4e1e42043c00d12c9013643d8594806f11b40028523017e061c69b8847066220ea007c3891cc1003602d8005015e02ac006898312aa1e9c10e899112da00ec4c083190a9a003c4ae803712c202fc0b7804d06b61aec732404d80762604238846f131a142c4c34037800a00ec4c0831901ae3c2c4ac898d02f611c4763878a801f02bc00689830f4e26440558955043a25b401d89810a9a00dc02287e3001d00de00285230a4a00dc02687f8801f003405780ab12aa08744b689830f4e264401d89810a9a16ac303852512c2003c4ba82d1116a0ae41108978809b14b44b4400f801e00d40f0800d015e02ac4aa821d12da260c3d38991007626042a68005101a25a4296831112c2148c292897902e6028c428400f815e00344b080ab12aa08744b689830f4e264401d89810a9a011400285f90b4616ac30385230a4a20344b4852d001e1fe41108cd512f20b4c0b988b510a2068c081866f028e225a007c00d015e02ac4aa821d12da25a40df800513061e9c4c8852d12b202e401d89810a9a0c64026805b0062148c2928071044225e40b9800f0cf2214439386bf03463a2c1ad8143099a2632006c00d000a1a641948aa0801b14a429181d9015600143d3800d139626942968087137602ec05e89c1028a0124484821b04d626cc0e8808d07ce26744d680ed02e6192446b885306aa042448141d1936627044dd80050bf218142918999091e11bc7318179132a211c72681a8828b02ac00680bd1382021c4dd80050f4e272c294852303b2269429685251352153448c87a70c86272a076c9c11396148c29289ad0c92246205ec0ab001a021c4dd80050f4e272c294852303b2269429680330a4a0e5405e8999013e26a42a687fb1a2a21cc4d68271112d02f61ca80330c1902ee00680870b4616a4205850b00660034294852303b202ac4d280870176011c1ef89bb000a1e9c4e5852d00b60ca430286070be6270420d80bd13520f9c03789ad025603b44ca40bd800a0c642968e8b0e3e1b4438a8e77066e08fc21f84451992265205dc3df015626ec20d80ab1332001418c87a7139614b402d85230a4a02ec4e08e6108de0d5c48087f10e3e153438a89a9066e2424222887300de04c44ca40bb81562664002852d00b2148c292809f13523a2c2a687250ff61b7468a8ddb1359027e02489091a2a21ca043c0ab001a00143d389cb0a52148c0ec89a50a5a02841c4810507e6271c02580050652181429185f3138a13dc043808d111226744e0845d096211044744087938e00cc2fc86050a462664246817b1a2a21cc4d68909135209c441781ab028a1462006c00d00770fdc082400d810e05742f9800506520114726860508ca3c2c0468139006601e466a80b5043a1e9c294852303b202ac02b85f90a4a124c04f83df001a00ec05d89cf13f2276c4ee89ef0a5a1534238890080772894597817b007502ee02b80050a46111c06c86a70e3a23bc002832911b63a2c43b400d94562a6c00689fd15ce2c740bd84710492376204fc045006601e466a8145014d0246317822b0585021e022803300f2335410e87a70a52148c0ec804d0bf2181c0438091014e08843c680bb020a027c72d80bd1f1a2a5c4388a8c813f02d400285a90c0a14945008a09141a286c53681bf0632386445a84bf013e1b5a082c5250a4e3baa05ec005017614b403c8091014e01140198cd5043a) (ReplayFast.packedGroup 6 0xeca118cbb30bb62ee20b4c12502322ea20a1c04500dd03560b482e10462180c25484ab01aa094429a806e81ab039c17086030956053c13381d1028617f430484650b1203542898eef09ce3e4206ac0e705c205940e882670c1201ec0a381d501a908c6073825f1af208c419f81d88fd31fc43f48b608f430b840b5460385c21e8428b4589871e1fba1a4cb6f16f60d245ba453581ce00646e9833f998e051a0eac8150ce220720b4c8110732039c0a782e10b12161c0b484650c1207520b4c8110732039c17085870ba616240a785671bde14d4133833f0c062064042816883ab099c29b81d510451f4e2db87d290230b8440848238c0a17ec30085d3104610c474a808502c520a668586690b02166c796433f8bfa180c2c48587067e174c4118e950b59208e2e98f76903317f41c98f770b5a0cfc2c447fb823e1fea408c0e71afe117c3048def04cd12ce1e68e90870f012c1c3806e86572f145af8c0b18ce05e4195419d833a12ca406c03d16e90b6616c8bae9017047c7b680dc900b0c8c2324583807e160a3fdc123022e2f6a3fcc119024e2eb23f8c17702fa2eaa3f7ce9d1bed1e86073816b02ca01ec6fb845e8657047c19587a08fdb031408747eb870a220a3f4c17916c90ece0bb83b285b30b645b44735823e1cd2242c48502251f8e0908e1b01b910de21b86948fbf1e2c6e18df48fbb053c12a860a84ff09fc7d247db807a2d345fe8c05180201cc0ff8eb91a3a0a9214bc29701251f6670482d08faf0494434443783fe3df211ac235086d078631681e08fab18ec24747cf98ea3c946b080271e551f365e48c1102ee2dfa0c4c7cd031205cc0c28b6c8f9b00cc0b8816f16e501a601c806902de05d45bc40398f9a01a401c47cd96fa2f1c0c88c14812304f404847c1808a15820e1c1c303ad036e090824701b51ef60938d248f630e5c20f47a78a7a30ea3d1c8a1054224d2034c17100d11e4628d82290ca218c479f83028f1b108c3198d8c8ea70d543cb873f0ea51dce77885b88e77133c3be423d803e08f239cc53d03bd01260238049051d08f600e823c8e6f08147ae4615883601ba296c6150c3221fa108c2110a5a2192394c1f304491c860cb81608df716842cd8a3c8dcb18bc13a46bf979e05dc5c146bd9782091c62f46b9846207622aec55d0ead175611585d5027a369437546b78c16117419480048d5f38a43ac43038aca04da040c4e50c1900d62e98209060607c46db80351e5e0204112425784ae075a355c63f0c7a1e921a5c393063e0d2a352c0af1cf11a8e1e683468d4314741aa878484c308b4130469d817e11b419c43b381523dc41d9442d8b9210b22b4ce95012515562aa8ca083cb13f42b481e48d370e3c20f43b19f9e143a0f0c4dd01e20ec40f0469989ce14420f0c4dd192d004600881e0859b004416645e5802217921a1c011068508e600882388d1b00446d84437802210da105c01104151a0e0088c828cdf004464f460d8022392a2f6c0111e5116b60088ef28b3f004468a4591802237021dbc011076d035600880d4875b00441d64431802210c22c6c011194d16160088ca280530044014406f802201ba2c1c11d0d41159e3028fd5000915860088ed687af010c1eb455d8c9e1a32005c0af0015153e05780f68a93010c2a442c38c5a0b0a2a6c12503790d26021834883d7103c0f5400f8c6e003a051c205014514ee2d2855c87df172c1f7452989a2360a01ac303006913f60558ef8885318dc39443a388520e8a1d7c4fd075d0ece05483b284c3053c1304267829e099a131c14f04c513e627c85908a33053c6f844678be217cc2fa85ef08b23a62069c37901a5118e3158f9e887b184c71544398c26369a20ac31b1bf5100612e823a87cf0f641edc55708790f660a78e7e87af02cc37d43a782fa063c5ec4003824a1e8c15580031bba1bca1b0c12703690d5e0088cc5074d0d360088c9486930de40ed433982de03d2197c0ab0d550b66055869a85a7048412382a685a30c641b983368573182c29d8588854b0dec01880b3024a1a12151c17f03690a7e01580a90cf90a2e1fb80a684cb115c099827884b7189c2e383550ad6153c3b983ea849702bc75b424986f60e0c6364233805a00ac59e41eb873a171c1f541db805e36fa0e8c14f0466099a0d4c011008e34e20c5c26f1185051e0088c76828b05dc59b40bb8b7602ea0a1c14f1911041616e8dae80d7089c0354103807e0a92008c811002219c440240ed8542089c1254035841236dc11a8cdf03e218f478e84668023004401a881880d7146c6964035806a326a034c18b03062f7a01ccb91030e2db201ac035007217bc2fd8464806730445c48bd48023004440c40138a160f52008c03300d2004c0088c791fb6055a034c03301da1f746ce87d904561fbc3148069002601ac6758c79021e12b43f487c105ca03c47ed87eb084e04f42688bcd1b4a191c7a140ed90223674034806b19d612b463c80ed01161f6a076c0690026043c01a80390fae1f7c3de849701e22eb460384471819035e1128d0b03e500ce01a8033019f0b740b540bd840a351205dc51b0d061b8c6a240a3826e0b5c372409f8c7e053c11685ec812b012402285ad0b4a0892046cedd07ca1cda043c38907ee107a02bc02b007a39aa01dccc908a2116430540378c723232007c2fb0e51))))) (q (q (q (ReplayFast.packedGroup 6 0x15cc40685791db61044679843f009e08ca118c39107a9033e02b85bf09e2142c190816b1c22382c18880ce83e736740f940cf8cd236742f78c7d19420892049c3991ab1015e01180cf09ce13d42d084f10ae63aa40b5850b1d260b840ed80571e820bfc40581d70fb6131427a84e71a1608c418a81691b3a326c0f985ef0a8e15b404981890af634c4408856f0fae2e5a0edc4f11e11015e21f816b05c2008c06784e709ea13c42b98ea90a163a4c02b818b85fe08c202bc4c50b420c4418a81d702d2076c0de86c50d92347435482ad108620f4207832b03161e845b38bc304660de402b42ad8fd20cfc6fa834883b7076c0c48c2f0a9e2f6418a826f184d0a7662285db188108c668583b2831f0eec1df85db16b906260c785db074d024e3ed84c5098615941c187f101260ef20b1c0051a6206241b98b108217057418b40d78196035411e402385fe008a049c36719e6207c3f7402389ea024c099850b09e2008c06b8dd707aa115c13c40d79a160ecc1b68d11026600cc0b184ad07220f5479d86690bde18e46aa832702be0c5c15a823f1086035c0e181b70d861b14693870b09fa2e7c0858ba2838710dc61f83e51885058e09984a908ae154479d858d0449035e6118b8507ca3082049c2ff059e058c011816505c213c427a8dd70a160c540498d0b06da375c3298659108620ac1d98d9d0bae326c2d58d810bde05a40e1832703be159440686bd0822104c06b8231184a091c61640d78fb606dc16c86c3005a0f5c3868d3105da0a7404582ad18c1024e0198e7d025e360474f863907223cec33440238046035c27884f502ca059c0998dd7095a357417f80931b3a175c00f807d0e51035e0118165026613d42548d1101ae0bfc2a140d7804613d425487d105fe029e2cf83168047142c06b8133080a12b427384f109ea35741cc83911a220b3c6ce8311062a0b8464d8f330bde008c00e81d703e6029c2a380330aca130c1c58c0f0d2e31a2202c4a9080a161c1888d0a880b035c073815f095213c427a8d1108a2116422b81330a160c4418a82cf0a86342c6888567064e162441e840f1846310c5af8c0b080a1a922b3cd0b0ca63c5c0e284010c721f341c5883d1086103c6118c431816101473c438b8bb60e2a2a1c1430065035e0b180931b9e007c03e83111b3a175c06b43bd898a2d545c78c3d187230d41de808c89872114261883c8793159c41341c38b7e150c7b781c3079120be0cc8db4905b01ec049400b80163aaa35cc59d0b520f4a12fc2630d72097a2d5c5ab12610c8623a83211ac215422d6c5ad04c520960608e1e8fb700fc3ed481f86ce207c67943b38732161a190cd5d064105a60b483b287171fc4412883286db0e2c1b648279c020f52412c56b10610c863298f5508ea0c846564405904a319a1d6c3ad08092096631826f18151af635e8c4a90472fbc62d827318a1208608f8cf2903f0dfc1bc8c6a901b318c62682471789150612387e287a315041e8891a8b43007c2d0480b805a00c40158b408adb15b412487ef98e20dcc63747db808620321d9c7db174e046c5d8418b8316202c5fa824717c90cae5e2832b18c6091c62641038ade15b408187ef17ea1aa440f4211823204945a58be317e62fe41088bee83b70ecc0ed481f9bea3bfc5f248198d52002c6fa8b4e8af300b4017802b167d15ce0108f50831f2e4c0c78be0864f0c9c429856b10a1063e0c78c3284930dd4124456d8ae615e42b6891887070e0c0fd81ff189d15964128831105a207c417856501451fbe34281030fdd159e2f985668fe31fc462e8c0104e231623f8c7f117ea09b45f647f184de09cc629469784de09cc62a4589908220dc41f8827104215c405140338b1200ca193c571064d168601181568aa316842a843d78f321b143548df51bd62f420bfc17f16d50d9e05981b50d8e1b2434483d70491062601880b306cd00ce019818916fa063c5e3418b9bea1a9c35486b30d8a06cc05980ab031505a608f81688a9f2f6443e8bb28a6b05ec2a7436786f634c2190c32106cd08f611e81568707311c0fe8c64828b05bc0a242678da2074a0e2ce5d038a075a119c233177e07f45dd423383f607fc5de41db83b62edc1198b63174e2cf45d882671771076e05680b316c5013e0278383082214d41238b5b17f2076c5ce453596b22e5c5f481db82ee1d1a027c535009e1a5c0ed8bf903fa2f8a0edcdf50d5a1fc45ce81db17291fc635486c51ee91a5e0fd81ff053a2fa43f88b968a6b00b40818535048e2fdc5b88b4b1dbe00f46994535820600b45a48b6f17ce0efc01e800b0d090ece20684c5076637d43568697103214d46158b511dbe2e1a40ccc4517263b7c5ab43b3881a13141d98b6c90232e640bc8b708fe305dc43e47ef807a2dda3f5c1ff0fd51f6e090811f022e2f4a2bdc17702fa1f6c5f8457586f60cda2b7c57b0aea15bc48c47cd828613123d0cb430bb62d12301cb530bb62d5a2c4c1890f9a05f40bc8b6a8a6b0e0c0ff8102898b13142c48534874f0e9c5c64589816202b459c453596a602a45c644c5815e02cc0558b3a896312c42624437971a176c5c943b3807a00b45a38be117ba2f4c76f8121086d0e9e1d38c2e867f05f40bb8c03169a3b7c600418b97362ddc0c58ba084cf3b7c1c1803f023607fc69940d581ce03543d042518232) (q (ReplayFast.packedGroup 6 0x8d60a7823505b5031e063811285b70b6c6d744c5827a109426b8da4896b15ac1f744938be21804230411d823a02dc3c584431bcd0a7e170829e891f1bb422c44758b9638b20c1c2d7030511663148db2855b20e442f8845011620d2002c00505590a16002828488a700143ee4231800a08c2228c0051d590a5e0028296886f00142b440d7800a035a15cc0050571105e0028dec8077001401d409f800a027a042c0050109104e0028ce8882300142294223800a088a202c0051d31100e0028e3e818f001406343e7800a33121ebc0050b5d0f56002860a879317143388c9711450c6618c835a878317142e4892a84b70e8412d41f385ea342c2eb820903e50da63918ee0866304b42c6432b86562434268891686530ca443043218c620c82195c4d71fa10ca642d867110bd0a7e1578262852724e47a688fc851f04647ba425f8442097a121c045051d05fe1e282928007010400140e18c2e1e4206dc38d07cd02861bb858280cb136c3c6404d83f6036a008c17f0cf900163d7829f00ca0f2400283290b5216742928527009a33dc1b4804d000a0ca42ce8cf70a16149400884a30656168c2fc8667048616a430284b91a262cd2008c5a30bf2199c1218005065218143b08447014204cc78a84930c3e0042050c5230a4a0bb44fe404d8b4617e42858667048616a43028395000a148c29385f30662128c782832707820f5420f80a101c201321eac5230a4a0bb44c84331800a148c198429f8a261ebc03283c9000a0ca435c829f164e0eec4648327048613b400643d182ee07140da429f8a4614941764065853e0194121429f8a4a148c2c085ff053e00141e4876108820bb459643c98a4a148c2c082ed16610ef61ca859e866316543b08331064d0e9e4948824871723ac46788f511ce0fbc4224313862622aa1c1c125023604a45ed436f86ea0d646b2841680db01b415a42258c8e0aaa0f9c1f304490da6654836886db0f3475d426d84da208c5fd827118ad0d5e33881de867b0cf449a435387d2372a136c82304de09b45f5434986320dcc743835a867f0cfc6bd42c78856123a098c13105690ab632b82c68207040c156433f8bde17d424640cf807e033a0d8c10903610ab63fd82ad023a2e9a11ec12704790cf629788f886731574645432d86da0cb2195c56306550cb6687836e8657331c1764327919219c4465432186aa1dca18ec5c50c5a133c6a542ed87a23d1214ccc7505da0a62182c35506090c4e47d835311210c163cd864308e50bee46c867111b90b7e2df82de85a70b4c25b42df868a0b7a176c0eb1b890b7e30d8f2a85b315c409b42c384520b0a169c65106790a7e2fc829e85930bf47cd425f832e097a162c22f060a0ad2050c5a30142102a0e1c5030f4a2012024c04903850ab608187fb17690a8e1c68e80853f17cc30386050d6d0a761c78d6c85270e3c18e428f80f207bc014427988be0e3c6be4263845a098a12fc21d051d09266948dca847b04740948bd2847317ec22e423383e20a3a118c14f1c4908460558f72841704a43f541df8a6224e20edc2b100dd07462df8f2a839301140258402830717342de82051c46072468285e10ea905fe38e835a80d301a45c58bd70306304a034c069170205dc5e5406982e205bc5ba403980d200e435f817b02fd071636186c50d6634746f180f4831702fc0c541c384720a4a0cec0ab0545033608f80cc80d304e4034409185ce02420c7c1270d39062e08c8338831300f414f416983f60b4a0b1c1f51bb5042e0cb84b48207047c3fc40e9871e1a8a06bc04906ad033e08e832c819b02bc3a340a78caa082a049c6b30f15023611d8d630521013e2d985b710c9008e12f81de801b00346684013872a107a006c023009e0564006804f0266004c2568f150461004e22b8012801b008c0278159001a01962d185f905fe19a2006c04f0046003427a80c3026603a40a784ad07220e640ad84e70ca6326c3308663062e383c2a382df02ae1704042400d8046013c061800d09ce06740ad8794801b139c027850b00463a4c0328e57014e056c22b85230bf2168c334809304362a240028031001a238c189808d0422058a046c08d14dd029e0738e5c80cb01943318639009e029c0738ec3062d0196027845108b2115c01186530c1613d42548065019e20a2032c023009e1144329845909ea115c06685471b4217043328064819f0b2417d80d6819b013c22c84510ca6182c12a81c4811b176c12484c50c060a7421b8c3f031e0232053c02302b6013a032c60b0592131a02bc2551be5013e0c5802309ea139c0668057009e01940ae82ff0216029c6ce87951d860e447c885a11b3607640e840cd8046013c06a80cd05fe042a066cd9d1d85015e011882d009f008c0ed8057004613d402783b31a1605ac162850b076618d42e785250ca60f54066809309e23582066c3d50b7e14e47c384c6809f142c0118057019e13d4329816b07aa0ca400284e7009e198c16285731e72115406a83c9019a0bec11e404f80ae0f5470586690c72013c09a827901aa3b0a027c0231d26015c1dc84f5019e0f542788d6108ea382c33485ef09ce0e440b58169038606243f4804f1e720b742b9404f831200b423a84c5087e03540de873503be1b1402781031031070e0b487db02d61314193884303860b8416e882b03be) (ReplayFast.packedGroup 6 0xe0c06b83d706020c9201dc00915be017428f84690202019c56e833315c10026097803b00122a7c1408ab703fe2b941cc858c801300ec004894903ee07d40fc805f156e2a1c572863f08f209ec1cc82b880bf07dc0fc8ab71d7a2b9201dc0090076278c016812f04d60174290851d00be2a7c02081e90daa297404d80dd135e02ac33e83710959037604d803b1d46059204dc26b0a42147402f8a9f03d21b7c393803b0a3e11a423e810908fe2b8c56d835f07be0fa44d78dd71a5e058202fca5d05122b4c01d828104c62adc00489e3025e09ac0f2809b15ae0e44141847d15c606043cc86c30d8e1c7437b8169150e017c06e4283825e12b204dc09b0076278c11dc44715c1079605981b386122b7204dc281156e00ec13189e304d61f8c123823b150d002601d89e304d62524290851d087e29740048455089e105c1428ab704c62b4c0e187e3048e2a1c04d81e903662a7c06ecc8715c9026e36b86d50d521b0c6f58a3b1d262b8c0c081b68013297421f803b13c604bc13585210a3a146c56b809b0502002454f828303d21b5c35487151e420b4405a83dd15b5026e56b809b01ba297421f803b13c609ac290851d0a362adc0e181e50bde17dc30d8295153e0a440f486d70d521c546f582d114762b6c23f882e852b09ac1348541150d079656b809b007611920e1c94903ee07fc0fd8a9f15ca2a1c143828d0a8d026e52e843f025e017428f851b019211e4798816d0136018419b871506121b1455c8adc813711e40648f31001210bc2fd86090bea297421f803b13c600b402e851f0a36026c19b87150e361ac46f58f211476001c0cb8685015626ba04dc26b0a420dec1bf837315ba2b9456d81c31da2155c4d78a9f052a079451d400982da297421f803b13c604bc13585210a3e147428d8281153e0a0c0f486d70db21aa438a869f1bd63c8419b8a3b0012016c0cb809b135d0a0e02e851f0a36018419b871506121b146ca8adc81bb10fc01d89e304d60174290851f0a3a146c11f826305022a7c06e86a70d5a1b5438b81e900c20cda0d9c26b1292148428e8455089e105c55b81ff03d22a7c143828d07a9017e28f851d08d211fc56d837906b500ee02f803b14b9017e02f8ab7025e07fc5728399003500ee060826b00ba2524290851f0a3a146c1418cc9087e115c56b803b153e07a436b86d50e2a1b0c19b82d100b62b6c0d9816d07b900ee143828d00750a0e02f8ab704d601744a4823f01ce0a9c29c86f702da1b1c0db405f825e01744a4846704f60a04141816d021200ec54f826504b2039c0208ad7059a2a1c75e8f15006207d456e836714b901764a485210a3a017452e811f024e049408c89e315be2adc508805f04d609ec140828300762a7c367848880bf297408c8a11023e278c0608125156e049c56f805f022a252428f851d0a3620942028e4708d210fc22b8adb19562b5a244c5210a3608fc12c81d3150d12062e285c711bd10f6187800d193910c6187848084271eb416342098d262ae20efc2e90305038607088bb0412223447e8937020a24e4212851b0c9e15c4452843d0ed604dc43640e1911a24dc15b852b11fa14b454a886d04520adc212851b0c9e081410986ff0d1e388c1608d9f05c604e443081df121a03843198933114a3de405141df9ec6077a109c205039e16cc3718212882719e444243a589a20e92063c0c707c3360439e87a8877b125c1dbc4230a3a18c43a943b589d612221d7c63f0461005e2768637002d03e608c8d2301f10d8e0978308802b00541b14235802a08d21d6c01507790e0e00a83ac83b700540ed434d802a16b21a1c0150c29020600a8080861300542b04301802a0ed212dc0150bc907ce00a834283ab005434640a7802a029a0e4c0150d05055e00a866e812b0054306406f802a17b2034c0150b3d019e00a834c8097005467a4047802a1642022c015076d00e600a8430806700546584029802a00a200dc01500dd00661c1823d1851005e17a866a802b005432c81d51011005640e804b002e00540228047003213c43c483af0a0e0bd401c40198f26006c2068017002a0064022804705fe10a40f98c7919a2132c273815700661efc3e387c50f961f2412d87c2803720240ea85170036019c04a8793002e00540e487fd0a2613b427384f50fe61f240ab835500d1072600684f909da0c0400b8015008a011c01cc15700721f4200dc1c9002e005400c801b0eba145c675800c80cf019c04ac309012a1bec20940678f26194c025804500ce025437d85d71b42332c78383d70c6e132c1018587101220043f087e70fee20543e9856b0ca20d546388ba507c216e22b3c4cd084e11ca0e4c4f1039101a60258045008e01a217dc4df05f5159617d88de8abb36b41cc863b0ba23ddc253806e8a9f22dc44382d710cd151e1ec83d4890313d4288800d12690d2e2c98e3884ab14f412a845308220d2a202c0c1021e120420242398bde08e22a1c7d901b114e60998d110e7a03046648cb308f208c2298c6bb031514be13881191b99101623c8404849302ac124819c8a4f0e5c2c64279885609e2292c3f31ac1148e18d8de888cf1cf40608d11050609ec233847907a90d8e63a81f106c61792139c443093903ce05f827301e5140e078845889fb140427884db801a1442263c3f31dd50b6e05b844701b1))) (q (ReplayFast.packedGroup 6 0x17c7048dea8077002c56b80b515be0df4004851f0a3a146c412846900722b6c18c871f0e2a00ea01cca5d007202cc56e8389019900e600488250906121c234800b15ae02d456f837d009605b452e805d1292148428d8039047e053c2298403150e094c55b81fb0d9606ea05ac04b14ba002c56b80310012017409780db0fda28ec05a8ae3034626bc01e80ab00ee034a05ac12f0012036c3f68a3b14ba20944f1810f016a012c0b6800b15ae017406e8adb0eda0f7c12480a5135d037602e851b0476150a06dc04b02da29740058ad70a3e147428d846908fa11fc5718adb06e60c6438f87110e2a1a7c3b28335077202c451d80db135e068456980dd0cba138206ecadb07be0f8c0098adc81b702ac1a940b180162b5c1b9851d06321c440258a5d032e06644d78ad307d2177a025ca5d00121cf40258adf19760592025c0090e7a278c0058ad700ba0df4222805f0e2a1c6c3a586b1093a37ac2348cdd1475004628f851d06ee0042011c31b0aa6384c7608557038e0fc41eb400b94ba012c005836315bd002e0258009004620944f1805d15c2110c05883b9079a25cc05781a5001628ec0b68cdc8163012c0608ab70012008c41289e315c2110c05840c983f603246ef8efe8163125402e851f0a3a1444323852515b60ddc25087510e921d9c38e807b06b22b941ef87b08047012c0608ab706c62b7c025838f019a278c23480b101b60e14572806701fe03ec01140db80ba09cc57040238536278c025800900ba2524290851b00c20ddc56d848506362b8c7098023150e032412386d11bc21b1421f819d02fe088c4d740238a7a008a058c49500960e3c066846900ba1d443a48d2b0da61d9c38e86c700f62b94058805b037902c64f1804b0a3e1474058835b00b202bc56d80c912e60c6c2598a86819b04ac00d40c58c920e141b4807a811b01ec22d8ed280970234025846914ba2b7456f83810166002405883a70a1d02c656f8a5d00ba278c570874d04e5012e52e8add0166002402e85210a3e20944f1802d016226bc01e804b016a031451d807702e20332025c0b1135e00f4004882513c600b452e8add011a2b7c1c080b300962adc02e811302da348402e8f030d122b940fd81f7150e035e3d38a9e8163002441289e314ba2b740468adf070202cc0258ab704422b4c06b80b10225035e01680c5043a28ec54f8173008207dc41040d38a42147c0878111016a05b4066c6731d9902361c8812f0035012e096804b03520e1c572839115b6297456f81a906e22b7400485210a3e147428d80b3011a278c39e882508d200e41ad823f04b21c7c54386d103fa074a046cadd016604b428f851d011a25cc06689af07ca176c1b740cd8012148403c80b1022211a410e80d3153d02c60d1850e811b034456e812d011202344d78721025a00243d68160811b00241f280cd02da05c43d68a3a807305b4664843f0f79002601c8a9f016204b40468ad7001207e40258ae481830e3c0d44009816204b40048adf01820e041c28add00ce2b92060c26b0a42147401c8a9f03d2146c05886df0efe023456b812d00122b7c0258ae50c8615f2046c0b100722a7c0048adf04d6148428f851d0a360df406d89e3018202340fa8a871c1e10fc06b833681b7002456f837d00722a7c13585210a3a017c06bc7190dba07b2058c039153e002456f826b0a42147455b81f703d21b5c38a80b113c6035c56b837d00bd035e55b8039153e07dc13585210a3a07a436b86d10162278c0648a8704c6002456f86df0efe01ec39c8ae48193148428d824703a502c60048adf156e09ac290851d00722a7c0fb81e90dbe1dfc03d8ae5025602340258ad681370e4c13082550a7a3b12046c26b0a42147401c8a9f03d21b5c38a800915be147c28d804d86fa00ee19b844115c100e60048adf1292147c28e851b05020a1c1468ab7007610fc01c812b08222b5c1be83370e321c4c38a87670e3a1b1403d8ae5009a0f641ea842b08a2036c0b68adb06b611ac57181a314ba26bc0558360809b002456f8281156e00ec21f851b0a3e0a1c14689490072104456b837d066e1c643b3807b15ca1c540958a8703f629742c2852715b62b7402182a4807300ec1408ab7051a0a1c0048adf04d6278c13180390dea1dec0268ad700f62b946438169150d01ee28e851b0c9207fc1c2857c809b00241ae803a8073278c21f8ab71292146c35486d1009a2a1c0e082690c360f5401c89e315be2b846e48a3b00f605aa01dc281156e002456f826b00ba147428d803b15ca19240ff83850afa1dfc37e82aa80bf147c28d8445066d00ee04681070202019c56e803b090610d456d805f015a02c44d7824312e500ee046803b05022adc146828704d62524290851b075e026c1ea408d80760a0455b828d050e09ac4a485210a3602341ea823101370f646648a8713c6091c0e986d10dea05a2046c28d050e25242fa808d00be2b6c1c683da811b2974055821d135d017e0048adf06ee010c01d8281156e0174290851b00be2b5c3d38261150e332401789e30d0a091c133405f80122b7c1bb804304d6017428f851d0a3600c454280630df21c9c38d835b066e125c22282a913c608fc664403b85022adc1468289050e25240e181fb0bea032454381c10f4e087c56b803b01b61e7404681d9025614dc033821d042e) (q (ReplayFast.packedGroup 6 0x113c28584a301a6043414281ae80eb010c01e89bf127a26e41eb83f51bf9017e08f812114b1017601685210a3e28c44d18a510172016e01e811f0825015e25980519462268c1978a508097291c255806680732c140ae8a751492047c01c40318012048c0188b0502ba292401cc0b91bee00b4290851f00e201e4209803d138500c600480390062299457d815d147e02e469a832f00b626d4738807902da0a2a01cc1230a3e14741bb835b1c9209ca018c4950a3a0e3c1e6803106da0a7447a88e70c760ed420f4031879a0e3c24a80d10f52124c3dc841f09d60fe41f98df7086e0084709855b0a3a2412004c03115be01440048a1100ae278c025811d15c100c602b89e30072297404d8973015e012c0188adb0012284402e850b036a2b8c36184710125012e04e80388063026c4b980091422015c4f180b7009600e40188ad7007e148428f831b08f62b8c02f8ea908d201d44d780730322141203ac07500622b5c18d809b12e600e423d8ae300be3aa42348009142237f41dc808902da061c6978a3a80eb026c03a897281130024508805d038a022202fc0091422015c4f180b7009600e401f83df07ee26bc05480730322017a04dc0ad00622b5c04d843f00720f3402b89e3001228442858a5d15c611c475a8adb015637f41fb89ae815b026c21f805713c600e40048a1114ba03343ef409d819a297204dc03115ae00e40748021007200c46fb8ad6811314d452e4075815e297202bc05702660c2401c405795be01d402b897280eb01d4028803900622b5c0048a1106da056456d8a5d14760ddc298804c80af01d4044809d150e02b403a8089013a2a1c059803115ae002450889490a42147455b80b515ca37e429e8027063e0c6c02b81dd0a322b6c1ea809b06ee01342aa8725153e1b743a140b580a2017406240b380622b5c0568ab703fe07dc06b8ae4815b383c0618166813b00c456b8039071e02740fd8033156d0276028805d015a2b94062809d156d02b604e8ab714ba0144025803900622b5c0048a11007e01744a480cd015e004407c8adb04d609c40118a9e813b00c456b8039071e00ca03ac051007200c456b8009142201744a485210a3a146c21f807512e6297406680af00aa1ef407c81b515b601841c2826b0d861b140e2831b15ca008c36a86d107723a4454f8a8702c6074c55b823f026101d621f8051001228440ac8a3b00ea2972028c46900a101d6759805b080d01561bb8f0f0099014e1e6831b1ac239041fa843680a300e40188ad700120274508404b807200c456b8009142200b4029805500a2278c52e80cd00962b7c03a843f019e11a404ec46d08de2b8c2928ada80eb00c456b8039005a278c0178a87005625cc0258adf079a14743ff838f001228441b6829d1ba22b6c01987d515ca11bc55b86490fe9012e1c78133003500e60188ad70012284456e803915be0e4452e80b3009600b401589e312e604cc22b815914763b2c759404b809601d44b98add14ba02cc0188ad700722b7c1c880091422017457083bf157207140b584690266115c256404b815a2974004804b142101d60568a5d0012284403a804b82f2012a03acadd14ba01d4056815913c60024508805d15721b0c359809d118502b603a89af015a278c0048a11016e29744d7817715ba02cc0188ad700722b7c1c8805d157239c4361843f0e3a1acc7328469016a2b6c6b08c3709e213cc19440b586ea02d2056ca5d001228440bb8add00ba05644b98ae104123b7a03aca5d15ba00245088a3b017e05bc05689af00ee01d2056ca5d0012284451d8add016639e404ec03115ae00e456f83910012050c09a8221043a09b201cc03914b901d6056803115ae0024508803f00ba148428f867500be1ad41ef83e501ea2b6c2348d6080bf148428f809c80732b74059803913c601d402f844315c1017e0048ea5142100e60048a1100be2b7424a850f01660e040188ad70012284406d843f0f7a11a42378adb1b8e35844d783df0072349c3618360807300245088e8d1d6200e206dc0b3070200c456b8009142201740da86c30e3a013456d8ebb07721b341ef8d6108d23acc0e28039807228ea026c51f0a3a11bc1ad403181b62b7c28d851f0062013206dca5d01ba2b740048a1101b6278c05b80310a3e146c0668ae1088e3bec02d8336819b00240668a1081bb036c4f180310a3e146c11d857481b7147c28d803101b62b941bf8335026603740d940db8266036c0338adc81b7146c28f803101b60cd406ec3bb15c1036e1bd80b115b903360b7817702f628ec4d78f0b15c502c60998066806329740188adf0162278c09981e514ba01d438a86c5001203dc50840b58a3e14741f2835881631c6c35880091422017416d8ae080eb0024508805f82ee05e44d7804b84422b4a018ca5d0e361ac40048a110062278c05b84451e4100e60ac8972806300c43898a5d007228ec52e87150d8a01740ac8973007702bc0de40398d660024508803f00ba148428f818b02de02fc0c7846f0ce62b8c56d807700ea26bc4b983ff1bae069c56980f3043a2a7a005c075017e19ca004c04b001200ec51d819b15c6002c4f18825007211a40588ada8017012c01d8a3b03362b8c0cb89af00162b5c05a8adf06fa297402e805f0e2a1b140ce403b80162b5c05a8adf06fa297401d89e3088a) (ReplayFast.packedGroup 6 0x2cac5678b1b025200e453e801d025628a401081b50d86002c0ad8a4c804305ec0b781771666293478589c8801700fc01585210a3e002a00ecb2b14fa0c6c0108129071e148428e858d1566056c526801d036a39a436183b90d661b5429781e9145209ac4128de919f63aea00ec17502de2ccc2918a2880230c5400e898f161a2cac567802b071e04a40108011007302bc53e402183f607dc54c8401156500461bb80430a421474343801100621b742348a29025620942c6826b03d22aca00ec3150a42147c28e8379003a0e3c010803912de26140ff807b0ef21c7436a835b009a11a44ad812b104a163413581e912d500e60208379008600ac0578039004a011c0fc81fd153a1004541404780860de40128521002200c42348a0f025620942c6826b1cf62a7201cc0af005600e4020c125024e2b22010c02112c600ac0208a7102522962020c041007300e4564404186f2010c52c802583fe396403d402192c602a453883790a3e147452c899f00f61de438e835b009a11a42358a031a22068c53c401d86f2010c4bd8abf160200ac0ff812900f61dfc03180af14c900164f48957000a00844f4801d062a277a00ecebb13da05fc01289f306ee04a402389fb1dee37443d889d907be07ec00e871d0081011e0948377008600ac0ff807b0efe018c05789d4804b3aec4f6802b13aa02bc092802513f600e60ff8038804b0e3c1a38027004a3aec0bf893f1dee1ec428583b30ba2011c10c840a8073010c28e851b06f2015a018c03f08de0042010c3cb000a05fc4ab802113da275401889f3075a277c05783b900723474362854c8063255c4ea80af07960ee41bb80390d2a347438886c5009615344ef402187960ee40bf831b004211ec1d689f713be2754057812500721a4c018402186360ee44f9805113be04a402a89f71bd2273401089d480ab27cc02889df07960ee40bf805513a900e649f803880ab04a449f80af00621b1468e80399dba00e2028c9f3077203044ea8103139a02bc01089f7006205ec23681c4804302bc292846906d6274473a83d1132500164ab802b087e00841a2800513da01444f9805900b603044ea8103139a0174057803f0a4a11a47a5805480b727cc1a2805a80bb0cfc20c8d6080b7277c21f8f19011a27ea02cc345062a277c0ff80559e3227ea028c021000a27b420c84a31ac1001601083c50796255c015851d0a36010c4ea80af000a01444ef812500aa27ec1bc81ff00af018c3bf86450af901561a28f1880a31c741c7805113f6019c0d48135139a27cc029c377009900161dc86c30d22092c76e89d113263c2c4fb8d090a6a27347898005021501461bc871d00970eb406089f3009a2732020c93f031200e611189928043255c21f80390f6200844fd89ed00860de401589d5015e01044ef83ad018227cc4e6810308de0152020c12503fe34c201cc95707be275401683fb132601cc18a831113be279c092817d042100c60ce81b51326060411089e6805b1444255830880430c6c6b084a304f1007628f851d06ee0d62003c009000e00741e6815d02be27441c780211d12264c20f83df13aa05c405582ca8043057c49f83cd071e10dc2ec841e803b057c4f440078012001c21f801d006201fc01680b914ca00844da894d078e3a2411140218a42147c01e80770ce61b0c010403182ba28fa010c0ab02e206d2003c0090062001c0108039160201fc0ae8a3f01720364358870f008226d46e783b90962142c5844041817200b4290851f0111008601685210a3e1474091815d147e02e406c86a70d521b54362802100962bec0288aa30082104c0388077136a0a2c532816d06c201640f3405180962bec1c48123017203643568723129a11a401685210a3e32bc586807b157e06a46528a150ab200fc209807100ee0a5c10c89b4809702e4091802d0a42147c021846f08d6104c50a8b0900ee396c4da40218246057451f80b901b21ab439186a70daa1acc1e3894d04d6012c5518021157e032403d8a8f161a30ec29b8215043e0f5a025c5210a3a07b2010c26b050209f450a8ae9030a230a003c009006211a40258007003b03a40108df6800f0f346e78df7092a03442498021003e0074038812302ba0e3c01685210a3e016c02b805d04ae014c02880070826010c01e89b8800f048c0168007017228b44cd8a4d01561a2a028c02d0a42147c0288a390172104a02dc3cd071e00b4290851f01921a6c0288413016e02e451c89ff04fe04b4669810c80a3010401f803d132e26ac19889a6809700241e6815d071e00c4234802d0a42147c6fb8dcf19823c6c010801f003a01c403e834700ea186c02880c90096016c22780790826045408f811700be280c0ed810e80f300fc01e8997127a26ac0978417021d00c6004803100f201fc01685210a3e29940ae8a3f017237ac35386a90d661b140c58a1501262c2472d89b5011300f4044409382ea06da044c077082501fe08f8a6480f30e3c1e6815d1bee008400f801d00e201fc03e8079068e395403a805d0192012c044805b805a148428f89bf00b629c2044c3cd071e00841a3844f1caa03440f9404b8c360f3405b80b913fe2504523804b1472113c22484170b361a6c72387e480eb0f3430d815d005a148428f82570a7e017c03a8413016e02e44ff8941145a291c4cd812f0156)))) (q (q (ReplayFast.packedGroup 6 0x2dc7c14037802e09ac00682b7006b03541ab403185ca08ac09e864f095e18a4195890d084e01046d286410e7e14a200bc00d0ce2229400b8933005619c40068031122e00d445d8d43002e24cc452888d0c2608a47028c7503e221b454a838d040a367c38187070d0200dc12d890c806f189c2138f5b074900d6338800d114a005c499816d006900c632a800d0ce2229400b89330c7a05b40aa88bb0056223417b8e0518ea21b42b1838d0146249c01b864b046600c41f3801b07ba02047de85171ac207447e740379c0a31d41c681da80570abc116863d05ee3d7a00bc00d0ce2229400b8d491175005e2e1856b001a19c44528017122e00dc43685b710da081409e82f7056e14747cb802b111a2a542f584250146169c0018927073e34ec46640378ce2003448b890d084e00ae17b8651056e189428e8f97111a21b454a8613045208146498d9e802f003433888a505ee005c2728c9109ee32040408fc30bf600c200bc00d0ce222942b282f70ca20adc312851d0ce23e5c446886d152a184c11485b7040a005c38286e105760b042108139031a38d425f890d073616e200bc7751ece2aec1cd87ab12190036675843d006e005c00684db09ce0134045804305ca09ac32982ff1936342c2f785fb1222241447a80c708c204f4078802b1791010e26d8017087a00dc026826b05ca022c27884e7001a152c2b5838b05fe326c2f782390f520f84196802b008604f47e288ff11aa0d545ff402b8056014e072801a8087307c60e83930c8e00cc60b4037806e13b40294037802e0adc01b82ad00861442029c84b002e00dc41a822b0c52194426584e709e2213c4218427197e01462e3851d0ad60d5455d879f0ee219043cb4037802e19441868515001e1cac01b84e710b2212c4158843109e14743128abb0c2608a42138dfe802f014400b800d00a6327441c83071069014e0288017001a18a464e883910960bd43c48d0b1086216428e835515761dc43bb83ab0e8a014c26584e7109e193c1d08567084e38e432087970272089c117882a80a7014426d8017861e005c41c405185fe1e242148d0b001a363c45a88a9115a12d434c88ae809b334467582ff1b3a139c44788931a16227c25a8894809715fc00d40498c1208dc06581d4808f0e9433f843a808b12ec49b4013808a10cc6408e33008e004c077404789c623dc27b84331f6a122c775850c808b13ec2718e3309ee38d465d83b10f59010e251800c808308ac17284270b2e0e942138f52807f248c69d88ca807b0e841aa84cd0d5e38e2014c33b005100ee16b8009089900e6159801a806308dc7cc402f9832190c60d402b81ce056c0368316804b0c9c4664023824e3462010c4270ba900762e2862d057d006617484c48023184c076400b84be34ba003c2f30589001649380e1122d000e3b088fc8003001c004800500060094000800b0022007452c401180220e5c0108019003a008c5414021806625ba00cc397006602bc0178119072e019c0998ac9007a26ac0238ac3006207d410e8a9c80230e5c0198a0e8003009400080110016280a008c0110016256a008c0190016049450581f7015e004200cc019015e00ac092803b0042002c0de86c70a920a8c50c402183f6002c50340198162287c005c12b00cd00060128021000200e4057800b02b628d400c854c8047097439c400b804a086c03381330076000401c800b15e609bc352815b148d002e057802b0236010438e800b007e00c4011821d0dee1b1c151828f137100fe075829b00c207ec0268945146200fc5494041815e00ac08d86f30d86008c0fd8a8b02f232da011c11b0062191c155826b04de252c0118aec80730084000811b0536295401d8a5103f6019c0998a71043629841378039128603ac38e800b145a00fc0298a68807f0c6c2a980231c26021435580488003258c0758001130a04cc22b87c102ae05fc0ad850b097a05140d584c313110006010896b0076259c0fd811b043625dc1378001015608744a9403b84ba321a000c4950a3e147401d897f06ee00c423780011d9100ee49d80eb0636155c2a980231c261e941f884c70d5639e41eb848d12be020c0e380448043019c099803f130a29c401086d50d86046c01d403f80421b54379827103ee046c112402592f600ac00e8abf00ce0454099812b1602285453280af004a2a8c0fb827100421b5401cc6f304490096033812b142a04cc5808115157e100454781fb00620a8c57d402183ee148428e8742803b0e5c01940038012001c001401980161b0a008c5210a3a1b6c0de4003800a000c099830880070c54008801d000625bc4c2897b12fe04a403d8649070a1c8c3a784a1093e10fc23484148007008400c83850c861444095851d074e09ac0128afb158629a41c781ff015e16340018aa6804b0e2400d402180322c04589831b1bd2144200cc02b00322c4c5618a1914d20e1411e803f015e009200cc02b007229945018a7114b2006418d803f004202a44cf8ed1048a08747d84039808200e45808a1f12a201041c4803d008626fa01ec0af00e605dc0da86c30d8a349c68e8eb1011e0f7c1dc841e807302bc0158039063600f4507804704a226aa023c9470087021c1e583c5044500f601080c5007e00f42348ed1132d00e655f8a15007e00861c28024803b004418a898f161a) (q (ReplayFast.packedGroup 6 0x21ac0ef8fa111ba34143dd83c9087610b44858cdf125d004626b84dd03960bea006c2dd000f0004012800b001a245400b85170a22132c0168033039a13cc48585651f9e0c74003876111720354008888a806700b400080250016003448a80170a22145c1cf85c5065200cc01a88dd083613ac0ed890b062e011c17788b8806b000400b85110996002c2e280391a9600d43b080d5111500e61cf85b50b8a193400085e30bc218ac49780390e5a0eac63d84b7040604f408288b880733d640f540358002002c2e2865f0f661c0477488b91f4221aa019c001065200b4012800b001a245400b85110996145c1cf85c511460f2431787b70f66352c3988761006613ac2b2804303d61cf41a882c70d3608e2019c3ab0996245448580471c72354c45c402d80160004016832905d600e4451402d80020094005800d122a005c28884cb0a2e0e7c2da864d039a13cc48585651f9e1ec400388b905ce228c702886b125e08142dc40178002002c00b803305c61e0c01c885f006a242c252802c80730ba477488b8806b000400b803305c63e5c4458783073e002c2e280071172006c43584a90076000c3ac873a8067005c1cf80010016171401b890b099e18b418e865f0ec21edc3d980d50756222c71c81391b7a22e4018c03b10d500b627781430361005e0008017006e242a00bc00b0002228c24a85c5084e078442f80170c3a22e200bc0010016171445184cf0c5e0adc173831d0cbe0c4c3d980d50e0200b4445400d800200940058cff1d4222e419482e9001a222c00b8fc70aca0bec0084017800233fc45c8ea106520094006801711160e5401884f7083d00c6000800b06520ba42e2890b08761ecc380802d9c4621aa00fc2d710d5005e000888b00160ba40128511099613942b28011830621aa006c00b00023a841948cff11720ba42da880f10261714326823f01aa000c00685110a2e132c27284e3081a1594485839d037218b421187b70f6a1ccc3c083210dda025c497802b114608ac07881e104ee082c2ee400d80020354001800b1d420ca467f88b905d216d42e2864d092a00347e385130aca0bec271839d121606e421187b703c20c84451802b125d0036285839511ee025400f801b007204cc1a6400b800224e2002ce0505ee10740ed801b0c96080471e40018ce200340028861000200dc0e64001801a19c400884810aca0014430890d0c4e002c06a844b111a350c48b8613074213342138017000e22ec1148001005a21b4102888d117608a44368a950b6e00be0048e2c805b206c40b82d505a621b40a0813f0b6e0814716851f0a423eba000c671001a001443080110016159422589170742005c00388bb121a109c26680d5111a184c6a1843f0c4e120440d8817005a125424c849b0a2e00bc16a82d310da050409f85b7040a02ec716851f0a4219cc2098713066e0002017c671001a001443080110016159422589170742005c00388bb005a125428b890d0c4e13346a1842700a224cc06a82fd062e019c70282b4800f0bcc16e8149000e0c5a016c671001a00144308011001615942258917121a109c26680d5111a184c6a1843f0c4e120415b83a11036205c4368a950b6e0814716851f0a420b4c0a0813f0ce61b0c3af81b714ea29c4264850b1f7d005e2258d4301aa223424084ab01ca145c22f8ce100863f3c0cf82d5068a22ec4368927040a02ea005c671001a0014430890d0022159400182930c3a184445d83570ca20be4307888d0452002c26583b71266005c15880fd0465005e338800d000a2184005861d06ae000c30880110aca243445d860f111a08a4328829309960edc499863d09d2245c31380170a1612b46ad83911e76009468f840f16420ce200bc9170a2e005c0ab8d1e802f2ca419c400b8ce2003400288610c3a0d5c0088fc105f21da415880fd001606b2008c671001a001443084f3002e18741ab8011014a1da2008c671001a001443084f300223f0400bc671001a001443084f3005a0d92008c671001a001443084f319f619c4006800510c21874338800d000a21841858356800b19c40068005122e3404338800d0022223400b826b000a245c009890d01e222ec17284590dd61c04711886c8023005c006826b006a19c400680051aea245a002c671001a004445d8cb50ce2003400888bb095e005c13582dd005e0b8c18b820d00da01a40198d690eb6145c0b581470bee33840a88df703a20012017c0170ce20034446802f0a2201342898395006212bc195804112190136338800d002235cc45d402f8ce2003400888bb1ae6132c338800d002e2234020890d09d61204017404388be05ac1e6869a8083089c309864f0c5203c421384590dd60eac1a58796805f0034257816d0a1200bc28b8037894a00c6253801a805f19c40068565074212bc0b68509002e132c44680111176193c206850b005e000c2128f470eb21d5c39886ed08720bc41f6845902ee2982017c40d0ce2003400b888d054209ac0b680311f9e107c0368389071e0e5c11c8213005d00c64468d3b10da249c027857105b21d8c3c785dc8023005c1358671001a206c40b82b706ae00c42518037111a144428b84cb09d610342b28481152a0e84150861305ca08ac045813d0c520af438287030e0e1cc437486ed0d020fb4008824d08b209d41d18099037e) (ReplayFast.packedGroup 6 0x2362004c4fb0007002445089070006216c0068887001624dc26e8011002a22dc1748017125631d443383511f421bc438188d90e8224d42a28c9111f1005e42d82e909ba221c21687b30e023e8443340159a020046483800310b6002c49b800d110e00244508913002e352445b400d80120d3a001c00911420bdc7cb8907110e002c49b862d0012228467188b70452194449a8613001a004446c80031226052c22583fd11f20ef44954003920e00244508ce3110e002c49b862d126a184c006801102da0bdc46c83a1120e109c2e688870c2618b445b82290ca2002445088670a9e08141698141027e000c2d8858b0b761b843c3891f0eea1d1400a8305125500563e785f70531000e4508803100e38b4001851f0a4224ac33d867703e21b7436381ed036e2952008c8b7110e08a427f8f3d19b6244c46481390a9e109c1cf82d2801700246ce88a08013002c004861d10b5003626784d9122613fc46c400b84d6002c0048c7910b500260068009126d0036175890709ba03c449a8011110e140c37786ed0e8a1ed47c481b911f22364648800c802309ac49a8cb5097500364838913012222dc17584dd196a1d6c4438139008224d2005c0451269002617f8da100123674000833d001636843d485fb0bde117449680528017002c25584a90035002e6ce80011b420cf4004c5fd05ba1c22003c1530866025425c804903de081c2d28490800b188c1758d930e661ed40bb848e8007147431284748003000c000800519d6242a002c0030002001445c82f5000e1e2446e40078002004442f8003000a22e417a8d0b125e002c66882cf0272139c48a83ef0bb600f2002c001000633440048001000636744518ceb1216004442f80050456326c3108cd109960034497880f102604f421380071b4a1cfc03284fd11b900460008431000500366af80028017000c00085c31abe24ba004c4e71229001e078813d0042109c6d281e30d821cfc0ca81930a5211dc0558022800b0b946ce88a28007000401288b90012000c00f888a8007000400585c50022000c01288b9000e001448a8d0d001a38cc6a38329121618b421182e908761ecc38080190f6a1d042b2886b1932228c03281e10e6e24bc24a81390ba6145c0b383cf014d0026000800b0b8a004400180251172001c00289151a1a00347198d470652242c316842305d210ec3d987010032002400a888b10d638bc64c88a280330ba416a82e10bd2222c00ac6191aa10016000800b004a22e40088003001a159400385c50c9a0e84212801905aa0b84445886b0c3208a42db820508c602ec49785950b7e009c17388a3002a0012013c205074219347118ee51a0a1ecc2cc40058c7a0b8463a81f11e4a358429d800507a5006600080110006109400685650742002c01288b90b8a193400c82e30cb60b9c18b88a3055e222c435861904520b5c2db8205005d0066000800d0aca002c26980191146009c0dc842d12160054497402780020044001800d0aca002c1d08025117217143db87b307563dac42f84090062222a00cc0010022000c212800d0aca002c26983a1004a22e400385c50c9a18bc115865f0f6e1ecc00c8da510be04e47db816510d616dc102803b1ece19b4445892f0b2a038c06f804b039100960008011000600342b2800b0c3a0b7467f8d49065224544518d930f660eac00ecd731e8d0046000800d0aca002c00e801111720b7467f891509a600941e4861d10bd0096000800d0aca002c00888b905ba001c67f891509a60e8400e88a30c5e21ac06a888b087e0ee42e2864d0f6e1ed43d9876f0e620eac012806b060614cc09b8427069238da012ccff122a0ee42ca803f05be242c71d8e1c8023002c000801d11460b9c008401d8002001c43585b701aa222c0068565001617143268d491172081416b80110cba0ba442f8d0d0786245448583a10b7202ec497858f0b29004600080d51116001c43582d7001a15941dc800b0de2388c382890b0dce02f401f400d800e000400585c508323c7c1b285130a2e245419484cb09d61254485862d084e0784451800d01aa339444589230c2e146c6a888b905ba04146db82ef041a083c2a8814d0051003600580010b8a001c20c8517092a0d94194851309d6242c78f8915084e0784451800d0b7e33dc1a08265095a0a7c44580111172005e174813d0585004616e82ef0f05003600080070832144c27585170016171424a83650652242c78f8915084e0784451862d0996248c28d813b001a154408288b9003a354416a8c9911150036000800b124604ec28d80070832144c27585171b56171424a83650652242c78f8915084e0784451862d10d61934721826507223ce47bf829f03b6009c49782ed1116075c18181cf0ed62ef41208c48800f0004005800d10be001c16a80250b6a171432682dd05c222e4445886b040a0044485862d002e228c17c802d00661594350892f1e4a31d4013832306a2358403781eb0f0a2454397872d0bce1d041d5829908e61df42fb849508ba1d82019c4f3059203f41a18512805b133c26c891509fe237200bc62d1c5e0b9c68286f10f76237432f84ff099e2452008c205045213bc0e684fb19f62454001839f084a18646398463027224bc2ae856509a6060c17182e70abd00360038001004a002c2e2800d11720ba400882e11116))) (q (ReplayFast.packedGroup 3 0x1bb437487b70e620bac00389130742173449a80450c5200244018fa705ba145c4438043081a089c30987a308b20344002873307d61b94127809703ea0bc40508c308023003449b88a110b6364c3d983ab000e244c49a8045003a23e2006cceb00050026004885b000e244c63c893709a62364005cc79126e000c49a861d061612ea004c0071226000c26a84d70015001e00184330012216c0038013001e24dc26f8c8111b1002e0058936800f000c27180030026000c04f8887001a24dc00888d90012216c2198007098236dc1d488b711920ba40c18866800f000c00882f7000d004627b8002801b3364001400b8a02) (q (ReplayFast.packedGroup 2 0xdc0028003039a216c6a48005126a000c00789370c4622dc00389130a22153c27582bf0b9a2362002c8a1000624d4314800d126e0014275800b10b60bac288800309d6002400389130946157447c83c11a963534464400b8016001649a800d008a187400188d90022128c21f800d126e228442d8d930f6a) (ReplayFast.packedGroup 1 0x40018005001208d40028009126a001c4898003116e003c2bb893710b6188c64c802b05aa0f0415f40098006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22686 : (runProg 6 (evenMask 217) (s22686,get4 s22686 0) p22686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [6] [48, 60] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [48, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [48, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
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
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6113 := (m.poolC false [9, 17] [48] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 33] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6161 := (m.poolC false [9, 51] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6421 := (m.poolC false [18, 34] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h62 h64 h78 h87 h88 h96 h110 h112 h124 h126
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u96 (R u88 (R u87 Z1210 87) 88) 96)
  have u84 := (R u96 (R u88 (R u87 Z1213 87) 88) 96)
  have u72 := (R u96 (R u88 (R u87 Z1216 87) 88) 96)
  have u120 := (R u96 (R u88 (R u87 Z1217 87) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22686 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4704 u62 62) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z992 u24 24),Z6170,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2024,Z7259,Z2024,Z2024⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z212 65),(R Z5408 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1375,Z6350,Z1375,Z1375⟩,Z2225,Z3337⟩,⟨⟨Z529,Z5802,Z529,Z529⟩,⟨(R u96 Z1589 96),Z6609,(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2444,Z3591⟩,⟨⟨Z715,Z6002,Z715,Z715⟩,⟨(R u4 Z1836 4),Z6925,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),Z3800⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4910 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u87 Z1163 87) 88),Z6214,(R u88 (R u87 Z1163 87) 88),(R u88 (R u87 Z1163 87) 88)⟩,⟨Z2083,Z7381,Z2083,Z2083⟩,Z2999⟩,⟨⟨(R Z306 u23 23),(R (R (R Z5504 u62 62) u120 120) u126 126),(R Z306 u23 23),(R Z306 u23 23)⟩,⟨Z1398,Z6410,Z1398,Z1398⟩,(R Z2268 u48 48),Z3386⟩,⟨⟨(R u4 Z560 4),(R Z5859 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u65 Z1698 65),(R Z6657 u110 110),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 (R u53 Z2525 53) 57),Z3645⟩,⟨⟨Z748,(R Z6042 u80 80),Z748,Z748⟩,⟨(R u53 Z1885 53),Z7003,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2741 117),Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5009 u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1291,Z6262,Z1291,Z1291⟩,⟨Z2147,(R (R Z7475 u80 80) u110 110),Z2147,Z2147⟩,(R u64 Z3064 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z5685 u62 62) u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1472,Z6502,Z1472,Z1472⟩,Z2347,Z3462⟩,⟨⟨Z619,Z5890,Z619,Z619⟩,⟨Z1750,Z6740,Z1750,Z1750⟩,Z2607,Z3719⟩,⟨⟨(R u65 Z840 65),Z6082,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1942,Z7143,Z1942,Z1942⟩,(R (R (R Z2805 u86 86) u120 120) u126 126),Z4082⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5056 u62 62) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1336,(R Z6313 u80 80),Z1336,Z1336⟩,⟨(R Z2185 u110 110),Z7716,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3254⟩,⟨⟨(R u78 Z473 78),Z5755,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R Z6553 u110 110),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,(R Z2426 u48 48),Z3512⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5966,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1794,Z6884,Z1794,Z1794⟩,Z2665,Z3745⟩,⟨⟨Z917,Z6126,Z917,Z917⟩,⟨Z1981,(R Z7200 u80 80),Z1981,Z1981⟩,(R u57 Z2920 57),(R (R Z4416 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4716 u62 62) u120 120) u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z6178,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2028,Z7269,Z2028,Z2028⟩,(R u121 Z2944 121)⟩,⟨⟨Z228,(R Z5414 u120 120),Z228,Z228⟩,⟨Z1384,Z6362,Z1384,Z1384⟩,Z2236,Z3353⟩,⟨⟨Z538,(R Z5813 u120 120),Z538,Z538⟩,⟨(R u87 Z1594 87),Z6617,(R u87 Z1594 87),(R u87 Z1594 87)⟩,Z2453,Z3596⟩,⟨⟨Z719,(R Z6013 u110 110),Z719,Z719⟩,⟨(R u68 Z1851 68),(R Z6937 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4943,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1242 57),Z6225,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2100 57),(R Z7439 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z5540 u62 62) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1418,Z6422,Z1418,Z1418⟩,(R u112 Z2279 112),Z3413⟩,⟨⟨(R u4 Z566 4),(R (R Z5863 u120 120) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1712,(R Z6673 u110 110),Z1712,Z1712⟩,(R u121 (R u117 Z2551 117) 121),Z3671⟩,⟨⟨(R Z752 u80 80),Z6050,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u117 Z1905 117),Z7042,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2747 117),Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5026 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1305,(R Z6277 u110 110),Z1305,Z1305⟩,⟨Z2157,Z7520,Z2157,Z2157⟩,Z3072⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5703 u62 62) u120 120) u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,Z6513,Z1485,Z1485⟩,(R (R (R Z2374 u14 14) u48 48) u62 62),Z3472⟩,⟨⟨(R u78 Z628 78),Z5914,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1761,Z6750,Z1761,Z1761⟩,Z2611,Z3725⟩,⟨⟨Z859,Z6093,Z859,Z859⟩,⟨Z1957,Z7179,Z1957,Z1957⟩,(R u53 Z2817 53),(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5189 u86 86) u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1340,(R Z6321 u80 80),Z1340,Z1340⟩,⟨Z2189,(R Z7792 u110 110),Z2189,Z2189⟩,(R Z3259 u128 128)⟩,⟨⟨Z490,Z5762,Z490,Z490⟩,⟨Z1569,Z6569,Z1569,Z1569⟩,(R u112 Z2431 112),Z3566⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5974,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1814,Z6899,Z1814,Z1814⟩,Z2669,Z3763⟩,⟨⟨Z941,Z6137,Z941,Z941⟩,⟨Z1995,Z7213,Z1995,Z1995⟩,(R u57 Z2927 57),Z4554⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1093,Z6193,Z1093,Z1093⟩,⟨Z2036,(R Z7298 u80 80),Z2036,Z2036⟩,(R u57 Z2949 57)⟩,⟨⟨(R u78 Z263 78),(R (R Z5471 u62 62) u126 126),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1389,Z6370,Z1389,Z1389⟩,Z2240,Z3372⟩,⟨⟨Z544,(R (R Z5830 u62 62) u126 126),Z544,Z544⟩,⟨(R u96 (R u88 Z1634 88) 96),Z6630,(R u96 (R u88 Z1634 88) 96),(R u96 (R u88 Z1634 88) 96)⟩,(R (R u112 (R (R Z2503 u80 80) u110 110) 112) u128 128),Z3620⟩,⟨⟨Z723,Z6022,Z723,Z723⟩,⟨(R u68 Z1859 68),(R Z6943 u80 80),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2729 53),Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4961,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1270 121),Z6237,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),(R Z7456 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z347 4),Z5572,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1426 96),Z6438,(R u96 Z1426 96),(R u96 Z1426 96)⟩,Z2299,Z3420⟩,⟨⟨(R u68 Z586 68),(R Z5867 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1729,(R Z6694 u110 110),Z1729,Z1729⟩,Z2582,Z3684⟩,⟨⟨(R Z756 u80 80),Z6062,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u117 Z1913 117),(R Z7071 u80 80),(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2753,Z3881⟩⟩,⟨⟨⟨(R u4 Z148 4),Z5042,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1316,(R Z6293 u80 80),Z1316,Z1316⟩,⟨Z2166,Z7578,Z2166,Z2166⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z440,Z5719,Z440,Z440⟩,⟨Z1498,Z6526,Z1498,Z1498⟩,Z2414,Z3489⟩,⟨⟨(R u78 Z633 78),Z5934,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1765,(R Z6782 u80 80),Z1765,Z1765⟩,Z2635,Z3730⟩,⟨⟨Z885,Z6105,Z885,Z885⟩,⟨Z1969,Z7186,Z1969,Z1969⟩,(R u117 Z2844 117),(R (R Z4116 u62 62) u126 126)⟩⟩,⟨⟨⟨Z175,Z5382,Z175,Z175⟩,⟨Z1349,(R Z6329 u80 80),Z1349,Z1349⟩,⟨Z2207,Z7821,Z2207,Z2207⟩,(R u64 Z3269 64)⟩,⟨⟨Z512,(R Z5779 u120 120),Z512,Z512⟩,⟨(R u96 (R u87 Z1581 87) 96),Z6578,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,(R u112 Z2435 112),Z3579⟩,⟨⟨Z707,Z5986,Z707,Z707⟩,⟨Z1818,Z6906,Z1818,Z1818⟩,Z2677,Z3786⟩,⟨⟨(R u87 Z961 87),Z6146,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2004,Z7239,Z2004,Z2004⟩,(R u121 Z2931 121),Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4730 u62 62) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u87 Z1158 87) 88),Z6205,(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨(R u112 Z2058 112),Z7348,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u57 Z2956 57)⟩,⟨⟨Z296,(R Z5496 u124 124),Z296,Z296⟩,⟨Z1393,Z6393,Z1393,Z1393⟩,Z2250,Z3380⟩,⟨⟨(R u4 Z551 4),(R Z5854 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u1 Z1663 1),Z6642,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2507,Z3639⟩,⟨⟨Z743,Z6034,Z743,Z743⟩,⟨(R u68 Z1864 68),Z6983,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2736 53),Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4977 u62 62) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1277 121),Z6249,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R (R Z7464 u80 80) u110 110),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5584 u62 62) u124 124) u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1450,Z6494,Z1450,Z1450⟩,(R Z2342 u110 110),Z3427⟩,⟨⟨Z599,(R (R (R Z5872 u62 62) u124 124) u126 126),Z599,Z599⟩,⟨Z1738,(R Z6716 u80 80),Z1738,Z1738⟩,Z2600,Z3691⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z6073,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨Z1924,(R Z7080 u80 80),Z1924,Z1924⟩,(R u53 Z2759 53),Z3885⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5049 u62 62) u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1328,(R Z6305 u80 80),Z1328,Z1328⟩,⟨Z2178,Z7599,Z2178,Z2178⟩,Z3211⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5748 u62 62) u120 120) u126 126),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),Z6538,(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,Z2418,Z3501⟩,⟨⟨(R u78 Z683 78),Z5958,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1788,Z6804,Z1788,Z1788⟩,Z2658,Z3738⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z6113,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1974 u110 110),(R Z7196 u80 80),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u117 (R u87 Z2848 87) 117),Z4330⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5403,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1367,(R Z6337 u80 80),Z1367,Z1367⟩,Z2219,Z3323⟩,⟨⟨Z518,(R (R (R Z5784 u62 62) u120 120) u126 126),Z518,Z518⟩,⟨(R u96 Z1585 96),Z6594,(R u96 Z1585 96),(R u96 Z1585 96)⟩,Z2439,Z3585⟩,⟨⟨Z711,Z5994,Z711,Z711⟩,⟨(R u4 Z1828 4),Z6914,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2683,Z3793⟩,⟨⟨(R u4 Z980 4),Z6158,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2011,Z7246,Z2011,Z2011⟩,(R u121 Z2936 121),Z4674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4713 u62 62) u120 120) u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z6173 u80 80),Z1023,Z1023⟩,⟨Z2025,(R Z7261 u110 110),Z2025,Z2025⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z218 65),(R Z5409 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1377,Z6357,Z1377,Z1377⟩,Z2230,Z3341⟩,⟨⟨Z531,(R Z5804 u124 124),Z531,Z531⟩,⟨(R u87 Z1590 87),Z6610,(R u87 Z1590 87),(R u87 Z1590 87)⟩,Z2445,Z3593⟩,⟨⟨Z716,Z6006,Z716,Z716⟩,⟨(R u4 Z1837 4),Z6929,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R (R Z2715 u84 84) u120 120),Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4919 u62 62) u86 86) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u87 Z1165 87) 88),(R Z6217 u110 110),(R u88 (R u87 Z1165 87) 88),(R u88 (R u87 Z1165 87) 88)⟩,⟨(R u57 Z2086 57),Z7386,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u87 Z321 87),(R (R (R Z5506 u62 62) u124 124) u126 126),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1403,Z6417,Z1403,Z1403⟩,(R u112 Z2269 112),Z3388⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5860 u62 62) u124 124) u126 126),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1700 65),(R Z6658 u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 (R u117 Z2538 117) 121),Z3647⟩,⟨⟨Z749,Z6045,Z749,Z749⟩,⟨(R u53 Z1888 53),Z7007,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2742 117),Z3860⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5010 u62 62) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1299,Z6266,Z1299,Z1299⟩,⟨Z2149,(R Z7477 u80 80),Z2149,Z2149⟩,(R u64 Z3069 64)⟩,⟨⟨(R u65 Z418 65),(R Z5698 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1473,Z6505,Z1473,Z1473⟩,Z2353,Z3469⟩,⟨⟨(R Z621 u14 14),(R Z5894 u80 80),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1752,Z6742,Z1752,Z1752⟩,Z2608,Z3721⟩,⟨⟨(R u65 Z843 65),(R Z6085 u110 110),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1948,Z7152,Z1948,Z1948⟩,(R u53 Z2807 53),Z4088⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5164 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1337,(R Z6314 u80 80),Z1337,Z1337⟩,⟨Z2186,Z7721,Z2186,Z2186⟩,Z3256⟩,⟨⟨(R u78 Z478 78),Z5756,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1553,Z6557,Z1553,Z1553⟩,(R u112 Z2428 112),Z3527⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z5969 u80 80),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨Z1799,(R Z6886 u80 80),Z1799,Z1799⟩,Z2666,Z3749⟩,⟨⟨Z926,Z6129,Z926,Z926⟩,⟨Z1982,Z7204,Z1982,Z1982⟩,(R u57 Z2921 57),(R Z4538 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4718 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z6181,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2029,Z7281,Z2029,Z2029⟩,(R u121 Z2945 121)⟩,⟨⟨Z238,(R (R (R Z5415 u62 62) u124 124) u126 126),Z238,Z238⟩,⟨Z1386,Z6365,Z1386,Z1386⟩,Z2237,Z3355⟩,⟨⟨Z540,(R (R (R Z5814 u62 62) u124 124) u126 126),Z540,Z540⟩,⟨(R u87 Z1596 87),Z6618,(R u87 Z1596 87),(R u87 Z1596 87)⟩,(R u112 Z2485 112),Z3599⟩,⟨⟨Z720,(R Z6014 u110 110),Z720,Z720⟩,⟨(R u68 Z1853 68),(R Z6939 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2722 53),Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4950 u62 62) u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1248 57),Z6226,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2112 121),(R (R Z7440 u80 80) u110 110),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z339 4),(R (R Z5549 u62 62) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1419 u32 32),Z6426,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u112 Z2281 112),Z3415⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5864 u62 62) u120 120) u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1717,Z6681,Z1717,Z1717⟩,Z2560,Z3675⟩,⟨⟨(R Z753 u80 80),Z6057,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u117 Z1907 117),Z7044,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2748 117),Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5027 u62 62) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1310,Z6282,Z1310,Z1310⟩,⟨Z2159,Z7537,Z2159,Z2159⟩,Z3076⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5705 u62 62) u124 124) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1495,Z6514,Z1495,Z1495⟩,Z2401,Z3473⟩,⟨⟨(R u78 Z629 78),Z5918,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1762,Z6753,Z1762,Z1762⟩,Z2613,Z3726⟩,⟨⟨Z864,Z6094,Z864,Z864⟩,⟨Z1962,Z7181,Z1962,Z1962⟩,(R u53 Z2818 53),(R Z4112 u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R (R Z5190 u62 62) u86 86) u124 124) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1341,(R Z6322 u80 80),Z1341,Z1341⟩,⟨Z2194,Z7797,Z2194,Z2194⟩,(R Z3260 u128 128)⟩,⟨⟨Z493,(R (R Z5766 u62 62) u126 126),Z493,Z493⟩,⟨Z1572,Z6570,Z1572,Z1572⟩,(R u112 Z2432 112),Z3574⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),Z5977,(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1815,Z6901,Z1815,Z1815⟩,Z2671,Z3775⟩,⟨⟨(R Z942 u23 23),Z6138,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1998,Z7217,Z1998,Z1998⟩,(R u57 Z2928 57),Z4558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4723 u62 62) u124 124) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1098 u24 24),Z6194,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2040,(R Z7300 u80 80),Z2040,Z2040⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z277 u72 72) u86 86),(R (R Z5479 u62 62) u126 126),(R (R Z277 u72 72) u86 86),(R (R Z277 u72 72) u86 86)⟩,⟨Z1390,Z6373,Z1390,Z1390⟩,Z2241,Z3373⟩,⟨⟨Z545,(R (R (R Z5833 u62 62) u120 120) u126 126),Z545,Z545⟩,⟨(R u96 (R u88 Z1637 88) 96),Z6633,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,(R (R u112 (R (R Z2504 u80 80) u110 110) 112) u128 128),Z3632⟩,⟨⟨Z728,Z6029,Z728,Z728⟩,⟨(R u68 Z1860 68),(R Z6944 u80 80),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2731 53),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4963 u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1271 121),Z6238,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2121 121),(R Z7459 u80 80),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z5575 u62 62) u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1432 96),Z6441,(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2316,Z3422⟩,⟨⟨(R u68 Z587 68),(R (R Z5868 u62 62) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1734,Z6701,Z1734,Z1734⟩,Z2585,Z3686⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z6066,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u117 Z1914 117),(R Z7076 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2754 53),Z3882⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z5044 u124 124),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1317,(R Z6294 u80 80),Z1317,Z1317⟩,⟨Z2171,Z7582,Z2171,Z2171⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z450,(R (R Z5723 u62 62) u126 126),Z450,Z450⟩,⟨Z1499,Z6533,Z1499,Z1499⟩,Z2415,Z3495⟩,⟨⟨(R u78 Z634 78),Z5953,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1770,(R Z6787 u80 80),Z1770,Z1770⟩,Z2645,Z3733⟩,⟨⟨Z888,Z6106,Z888,Z888⟩,⟨(R Z1971 u110 110),(R Z7191 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u117 (R u87 Z2845 87) 117),(R (R (R Z4184 u62 62) u86 86) u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5388 u62 62) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1358,(R Z6330 u80 80),Z1358,Z1358⟩,Z2210,Z3317⟩,⟨⟨Z514,(R Z5780 u124 124),Z514,Z514⟩,⟨(R u96 Z1582 96),Z6581,(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u112 Z2436 112),Z3581⟩,⟨⟨Z708,Z5989,Z708,Z708⟩,⟨(R u4 Z1822 4),Z6908,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2678,Z3787⟩,⟨⟨(R Z967 u84 84),Z6149,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2008,Z7240,Z2008,Z2008⟩,(R u121 Z2932 121),(R Z4608 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4731 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u87 Z1160 87) 88),Z6206,(R u88 (R u87 Z1160 87) 88),(R u88 (R u87 Z1160 87) 88)⟩,⟨(R u112 Z2061 112),Z7351,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z302 u23 23),(R (R Z5497 u62 62) u126 126),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨Z1394,Z6394,Z1394,Z1394⟩,Z2252,Z3382⟩,⟨⟨(R u4 Z554 4),(R (R Z5855 u62 62) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u65 Z1689 65),Z6645,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 (R u53 Z2512 53) 57),Z3641⟩,⟨⟨Z744,Z6037,Z744,Z744⟩,⟨Z1871,Z6986,Z1871,Z1871⟩,(R u117 Z2737 117),Z3839⟩⟩,⟨⟨⟨Z88,Z4993,Z88,Z88⟩,⟨(R u121 Z1279 121),Z6253,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z7468 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z395 1),(R (R Z5586 u62 62) u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1469,Z6497,Z1469,Z1469⟩,(R Z2344 u110 110),Z3430⟩,⟨⟨Z611,Z5874,Z611,Z611⟩,⟨Z1743,Z6725,Z1743,Z1743⟩,Z2601,Z3696⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z6074,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1935,Z7084,Z1935,Z1935⟩,(R u53 Z2760 53),Z3886⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5052 u62 62) u120 120) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1330,(R Z6306 u80 80),Z1330,Z1330⟩,⟨Z2182,Z7688,Z2182,Z2182⟩,(R u64 Z3218 64)⟩,⟨⟨Z464,(R Z5749 u120 120),Z464,Z464⟩,⟨(R u96 Z1527 96),Z6541,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2419,Z3503⟩,⟨⟨(R u78 Z684 78),Z5961,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1789,Z6837,Z1789,Z1789⟩,Z2660,Z3739⟩,⟨⟨(R Z914 u84 84),Z6114,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1975 u110 110),(R Z7197 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u64 Z2876 64),(R (R Z4362 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5404 u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1370,(R Z6338 u80 80),Z1370,Z1370⟩,Z2220,Z3325⟩,⟨⟨Z523,(R (R (R Z5786 u62 62) u124 124) u126 126),Z523,Z523⟩,⟨(R u96 Z1586 96),Z6601,(R u96 Z1586 96),(R u96 Z1586 96)⟩,Z2440,Z3586⟩,⟨⟨Z712,Z5997,Z712,Z712⟩,⟨(R u4 Z1831 4),Z6915,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2684,Z3794⟩,⟨⟨(R u4 Z984 4),Z6161,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2012,Z7248,Z2012,Z2012⟩,(R u121 Z2937 121),Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4714 u62 62) u120 120) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1032 53),(R Z6174 u80 80),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2026,Z7263,Z2026,Z2026⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z219 65),(R (R Z5412 u120 120) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1379,Z6358,Z1379,Z1379⟩,Z2233,Z3351⟩,⟨⟨Z532,(R (R Z5809 u62 62) u126 126),Z532,Z532⟩,⟨Z1591,(R Z6613 u110 110),Z1591,Z1591⟩,Z2446,Z3594⟩,⟨⟨Z717,Z6009,Z717,Z717⟩,⟨(R u4 Z1838 4),Z6930,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R (R Z2716 u84 84) u124 124),Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4937,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z1181 87),(R Z6218 u110 110),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u57 Z2089 57),(R Z7409 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u87 Z327 87),(R (R Z5508 u62 62) u126 126),(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1404,Z6418,Z1404,Z1404⟩,(R u112 Z2273 112),Z3390⟩,⟨⟨(R u4 Z563 4),(R Z5861 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u65 Z1703 65),Z6662,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 (R u117 Z2544 117) 121),Z3649⟩,⟨⟨Z750,Z6046,Z750,Z750⟩,⟨(R u117 Z1900 117),Z7020,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2744 117),Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5019 u62 62) u126 126),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1300,Z6270,Z1300,Z1300⟩,⟨Z2151,(R (R Z7484 u80 80) u110 110),Z2151,Z2151⟩,(R u64 Z3070 64)⟩,⟨⟨(R u65 Z424 65),(R Z5699 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,Z6509,Z1476,Z1476⟩,(R (R Z2370 u14 14) u48 48),Z3470⟩,⟨⟨(R u78 Z626 78),Z5898,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1755,Z6746,Z1755,Z1755⟩,Z2609,Z3722⟩,⟨⟨(R u65 Z845 65),(R Z6086 u110 110),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1951,Z7161,Z1951,Z1951⟩,(R u53 Z2808 53),Z4092⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5181 u62 62) u86 86) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1338,(R Z6317 u80 80),Z1338,Z1338⟩,⟨(R Z2187 u110 110),(R Z7728 u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3257⟩,⟨⟨(R u78 Z479 78),(R Z5758 u124 124),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1565,Z6561,Z1565,Z1565⟩,(R u112 Z2429 112),Z3530⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R Z5970 u80 80),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨Z1808,Z6892,Z1808,Z1808⟩,Z2667,Z3753⟩,⟨⟨(R Z938 u23 23),Z6130,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1984,Z7209,Z1984,Z1984⟩,(R u57 Z2922 57),(R Z4540 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4720 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1067 117),Z6182,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,(R Z7283 u110 110),Z2030,Z2030⟩,Z2946⟩,⟨⟨(R Z249 u14 14),(R (R Z5417 u62 62) u126 126),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1387,Z6366,Z1387,Z1387⟩,Z2238,Z3357⟩,⟨⟨Z541,(R (R Z5816 u62 62) u126 126),Z541,Z541⟩,⟨(R u87 Z1597 87),Z6621,(R u87 Z1597 87),(R u87 Z1597 87)⟩,(R (R u112 (R Z2501 u110 110) 112) u128 128),Z3606⟩,⟨⟨Z721,Z6018,Z721,Z721⟩,⟨(R u68 Z1854 68),(R Z6940 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2726 53),Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4952,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1265 121),(R Z6233 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2115 121),(R Z7442 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z5557 u62 62) u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1420 u32 32),Z6430,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R Z2292 u124 124),Z3417⟩,⟨⟨(R u68 Z580 68),(R Z5865 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1723,Z6682,Z1723,Z1723⟩,Z2576,Z3682⟩,⟨⟨(R Z754 u80 80),Z6058,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u117 Z1909 117),Z7048,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2751 117),Z3875⟩⟩,⟨⟨⟨(R u4 Z144 4),Z5030,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1311,Z6285,Z1311,Z1311⟩,⟨Z2160,Z7555,Z2160,Z2160⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z431 65),(R (R Z5707 u62 62) u126 126),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1496,Z6521,Z1496,Z1496⟩,Z2412,Z3475⟩,⟨⟨(R u78 Z631 78),Z5922,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1763,Z6755,Z1763,Z1763⟩,Z2623,Z3727⟩,⟨⟨Z875,Z6101,Z875,Z875⟩,⟨Z1963,Z7183,Z1963,Z1963⟩,(R u53 Z2820 53),(R (R Z4113 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5192 u62 62) u86 86) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1346,(R Z6325 u80 80),Z1346,Z1346⟩,⟨Z2196,Z7801,Z2196,Z2196⟩,(R Z3261 u128 128)⟩,⟨⟨Z503,(R Z5776 u124 124),Z503,Z503⟩,⟨(R (R Z1577 u23 23) u32 32),Z6573,(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,(R u112 Z2433 112),Z3575⟩,⟨⟨Z705,Z5978,Z705,Z705⟩,⟨Z1816,(R Z6902 u80 80),Z1816,Z1816⟩,Z2672,Z3778⟩,⟨⟨(R Z943 u23 23),Z6141,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2001,Z7221,Z2001,Z2001⟩,(R u57 Z2929 57),Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u87 Z1156 87) 88),Z6201,(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨(R Z2052 u48 48),(R Z7304 u80 80),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z2954 57)⟩,⟨⟨Z281,(R (R Z5486 u62 62) u126 126),Z281,Z281⟩,⟨Z1391,Z6374,Z1391,Z1391⟩,Z2242,Z3375⟩,⟨⟨Z546,(R (R (R Z5835 u62 62) u124 124) u126 126),Z546,Z546⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6634,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,(R (R u112 (R Z2505 u80 80) 112) u128 128),Z3633⟩,⟨⟨Z731,Z6030,Z731,Z731⟩,⟨(R u68 Z1862 68),Z6948,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2732 53),Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4964 u62 62) u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1274 121),Z6241,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2123 121),(R Z7461 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3036 121)⟩,⟨⟨Z387,(R (R Z5579 u62 62) u126 126),Z387,Z387⟩,⟨(R (R Z1444 u84 84) u124 124),Z6442,(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,Z2320,Z3424⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z5869 u62 62) u120 120) u124 124) u126 126),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1735,Z6702,Z1735,Z1735⟩,Z2598,Z3689⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z6069,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u117 Z1917 117),(R Z7077 u80 80),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2756 53),Z3883⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z5045 u62 62) u126 126),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1322,(R Z6297 u80 80),Z1322,Z1322⟩,⟨Z2176,(R Z7584 u110 110),Z2176,Z2176⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z456,(R (R Z5730 u62 62) u126 126),Z456,Z456⟩,⟨Z1500,Z6534,Z1500,Z1500⟩,Z2416,Z3498⟩,⟨⟨(R u78 Z635 78),Z5954,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1782,(R (R Z6789 u80 80) u110 110),Z1782,Z1782⟩,Z2648,Z3735⟩,⟨⟨Z899,(R Z6109 u80 80),Z899,Z899⟩,⟨(R Z1972 u110 110),(R Z7193 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u117 Z2846 117),Z4272⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5389,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1363,(R (R Z6333 u80 80) u110 110),Z1363,Z1363⟩,Z2212,Z3319⟩,⟨⟨Z515,(R (R Z5781 u62 62) u126 126),Z515,Z515⟩,⟨(R u96 Z1583 96),Z6582,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u112 Z2437 112),Z3582⟩,⟨⟨Z709,Z5990,Z709,Z709⟩,⟨(R u4 Z1825 4),Z6910,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2679,Z3789⟩,⟨⟨(R u4 Z973 4),(R Z6154 u110 110),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2009,Z7242,Z2009,Z2009⟩,(R u121 Z2933 121),(R Z4609 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4732 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u87 Z1161 87) 88),Z6210,(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨(R u112 Z2067 112),Z7365,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 Z2981 121)⟩,⟨⟨Z303,(R Z5500 u124 124),Z303,Z303⟩,⟨Z1396,Z6405,Z1396,Z1396⟩,(R Z2264 u48 48),Z3384⟩,⟨⟨(R u4 Z555 4),Z5856,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1692 65),Z6646,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 (R u53 Z2518 53) 57),Z3642⟩,⟨⟨Z746,Z6038,Z746,Z746⟩,⟨(R u53 Z1874 53),Z6990,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2738 117),Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5000 u62 62) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1282,Z6254,Z1282,Z1282⟩,⟨Z2131,(R (R Z7470 u80 80) u110 110),Z2131,Z2131⟩,(R u121 Z3040 121)⟩,⟨⟨(R u1 Z396 1),Z5663,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1470,Z6498,Z1470,Z1470⟩,(R Z2345 u110 110),Z3445⟩,⟨⟨Z615,Z5878,Z615,Z615⟩,⟨Z1744,(R Z6733 u80 80),Z1744,Z1744⟩,Z2602,Z3710⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),Z6078,(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1937,Z7093,Z1937,Z1937⟩,(R u53 Z2763 53),Z4066⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5053 u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1331,(R Z6309 u80 80),Z1331,Z1331⟩,⟨(R Z2183 u110 110),Z7699,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u64 Z3221 64)⟩,⟨⟨(R Z466 u14 14),(R (R (R Z5750 u62 62) u124 124) u126 126),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z6545,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,Z2420,Z3505⟩,⟨⟨(R u78 Z686 78),Z5962,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1790,Z6861,Z1790,Z1790⟩,Z2661,Z3741⟩,⟨⟨(R Z915 u86 86),Z6118,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z1976 u110 110),(R (R Z7198 u80 80) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R Z2882 u24 24),Z4382⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5405 u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1372,(R Z6341 u80 80),Z1372,Z1372⟩,Z2222,Z3327⟩,⟨⟨Z525,(R (R Z5788 u62 62) u126 126),Z525,Z525⟩,⟨(R u96 (R u87 Z1587 87) 96),Z6602,(R u96 (R u87 Z1587 87) 96),(R u96 (R u87 Z1587 87) 96)⟩,Z2441,Z3587⟩,⟨⟨Z713,Z5998,Z713,Z713⟩,⟨(R u4 Z1833 4),(R Z6917 u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2690,Z3797⟩,⟨⟨(R u4 Z986 4),Z6162,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2014,Z7257,Z2014,Z2014⟩,(R u121 Z2938 121),(R Z4696 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4715 u62 62) u120 120) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z6177,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2027,Z7267,Z2027,Z2027⟩,(R u121 Z2943 121)⟩,⟨⟨Z225,(R (R (R Z5413 u62 62) u120 120) u126 126),Z225,Z225⟩,⟨Z1381,Z6361,Z1381,Z1381⟩,Z2235,Z3352⟩,⟨⟨Z535,(R (R (R Z5812 u62 62) u120 120) u126 126),Z535,Z535⟩,⟨Z1592,(R Z6614 u110 110),Z1592,Z1592⟩,Z2447,Z3595⟩,⟨⟨Z718,Z6010,Z718,Z718⟩,⟨(R u68 Z1848 68),(R Z6935 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),Z3805⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4941,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1239 57),Z6222,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2095 57),(R Z7438 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z329 u72 72),(R (R Z5530 u62 62) u126 126),(R Z329 u72 72),(R Z329 u72 72)⟩,⟨(R Z1415 u32 32),Z6421,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u112 Z2275 112),Z3412⟩,⟨⟨(R u4 Z564 4),(R (R Z5862 u62 62) u126 126),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1706,Z6666,Z1706,Z1706⟩,(R u121 (R u117 Z2550 117) 121),Z3651⟩,⟨⟨Z751,Z6049,Z751,Z751⟩,⟨(R u117 Z1903 117),(R Z7038 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2745 117),Z3862⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5023,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1302,Z6273,Z1302,Z1302⟩,⟨Z2154,(R Z7518 u110 110),Z2154,Z2154⟩,(R u64 Z3071 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z5702 u120 120) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1481,Z6510,Z1481,Z1481⟩,(R (R (R Z2372 u14 14) u48 48) u62 62),Z3471⟩,⟨⟨(R u78 Z627 78),Z5910,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1760,(R Z6749 u80 80),Z1760,Z1760⟩,Z2610,Z3724⟩,⟨⟨(R u65 Z849 65),Z6090,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,(R Z7173 u80 80),Z1954,Z1954⟩,(R u53 Z2809 53),Z4104⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R (R Z5188 u62 62) u86 86) u120 120) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1339,(R Z6318 u80 80),Z1339,Z1339⟩,⟨(R Z2188 u110 110),Z7785,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z485 78),(R (R Z5759 u62 62) u126 126),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1566,Z6562,Z1566,Z1566⟩,(R u112 Z2430 112),Z3531⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z5973,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1813,Z6895,Z1813,Z1813⟩,Z2668,Z3756⟩,⟨⟨(R Z940 u23 23),Z6133,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1986,(R Z7211 u110 110),Z1986,Z1986⟩,(R u57 Z2926 57),(R (R Z4548 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4721 u62 62) u124 124) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),Z6189,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2033,(R Z7288 u110 110),Z2033,Z2033⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z250 u14 14),(R (R Z5462 u62 62) u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1388,Z6369,Z1388,Z1388⟩,Z2239,Z3359⟩,⟨⟨Z543,Z5823,Z543,Z543⟩,⟨(R u87 Z1599 87),Z6622,(R u87 Z1599 87),(R u87 Z1599 87)⟩,(R u112 (R (R Z2502 u80 80) u110 110) 112),Z3613⟩,⟨⟨Z722,Z6021,Z722,Z722⟩,⟨(R u68 Z1857 68),(R (R Z6942 u80 80) u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2728 53),Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4960,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1268 121),(R Z6234 u80 80),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),(R Z7455 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z345 4),(R (R Z5564 u62 62) u126 126),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1421 96),(R Z6434 u110 110),(R u96 Z1421 96),(R u96 Z1421 96)⟩,Z2295,Z3418⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5866 u62 62) u124 124) u126 126),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1726,(R Z6690 u110 110),Z1726,Z1726⟩,Z2581,Z3683⟩,⟨⟨(R Z755 u80 80),Z6061,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u117 Z1911 117),Z7066,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2752 117),Z3880⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5034 u62 62) u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1312,Z6286,Z1312,Z1312⟩,⟨Z2164,(R Z7562 u110 110),Z2164,Z2164⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z436,(R (R Z5715 u62 62) u126 126),Z436,Z436⟩,⟨Z1497,Z6525,Z1497,Z1497⟩,Z2413,Z3488⟩,⟨⟨(R u78 Z632 78),Z5923,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1764,Z6762,Z1764,Z1764⟩,Z2634,Z3729⟩,⟨⟨Z882,Z6102,Z882,Z882⟩,⟨Z1966,Z7185,Z1966,Z1966⟩,(R u117 Z2843 117),(R (R Z4115 u62 62) u126 126)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u84 84),Z5376,(R (R (R u68 Z174 68) u72 72) u84 84),(R (R (R u68 Z174 68) u72 72) u84 84)⟩,⟨Z1347,(R Z6326 u80 80),Z1347,Z1347⟩,⟨Z2198,Z7806,Z2198,Z2198⟩,Z3263⟩,⟨⟨Z509,(R (R Z5777 u62 62) u126 126),Z509,Z509⟩,⟨(R u96 Z1580 96),Z6574,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R u112 Z2434 112),Z3578⟩,⟨⟨Z706,Z5985,Z706,Z706⟩,⟨Z1817,Z6903,Z1817,Z1817⟩,Z2673,Z3780⟩,⟨⟨(R u87 Z954 87),Z6142,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z2003,Z7238,Z2003,Z2003⟩,(R u121 Z2930 121),(R Z4578 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4729 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u87 Z1157 87) 88),Z6202,(R u88 (R u87 Z1157 87) 88),(R u88 (R u87 Z1157 87) 88)⟩,⟨(R Z2055 u48 48),Z7344,(R Z2055 u48 48),(R Z2055 u48 48)⟩,(R u57 Z2955 57)⟩,⟨⟨Z290,Z5494,Z290,Z290⟩,⟨Z1392,Z6390,Z1392,Z1392⟩,Z2245,Z3376⟩,⟨⟨(R u4 Z548 4),(R (R Z5837 u62 62) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z6638 u110 110),(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,(R (R u112 (R (R Z2506 u80 80) u110 110) 112) u128 128),Z3637⟩,⟨⟨Z742,Z6033,Z742,Z742⟩,⟨(R u68 Z1863 68),Z6957,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2735 53),Z3835⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4968,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1276 121),Z6242,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2125 121),(R Z7462 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5582 u62 62) u120 120) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1447,Z6493,Z1447,Z1447⟩,Z2321,Z3425⟩,⟨⟨(R Z595 u80 80),(R (R (R Z5871 u62 62) u120 120) u126 126),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1736,Z6715,Z1736,Z1736⟩,Z2599,Z3690⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z6070,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨Z1919,(R (R Z7078 u80 80) u110 110),Z1919,Z1919⟩,(R u53 Z2757 53),Z3884⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5048 u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1325,(R Z6298 u80 80),Z1325,Z1325⟩,⟨Z2177,Z7588,Z2177,Z2177⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z461 u14 14),(R Z5740 u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1505,Z6537,Z1505,Z1505⟩,Z2417,Z3500⟩,⟨⟨Z651,Z5957,Z651,Z651⟩,⟨Z1787,(R Z6791 u80 80),Z1787,Z1787⟩,Z2649,Z3737⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z6110 u80 80),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1973,(R Z7195 u80 80),Z1973,Z1973⟩,(R u117 (R u87 Z2847 87) 117),Z4314⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5395 u62 62) u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1364,(R (R Z6334 u80 80) u110 110),Z1364,Z1364⟩,Z2215,Z3321⟩,⟨⟨Z517,(R (R Z5783 u120 120) u124 124),Z517,Z517⟩,⟨(R u96 (R u87 Z1584 87) 96),Z6590,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,Z2438,Z3583⟩,⟨⟨Z710,Z5993,Z710,Z710⟩,⟨(R u4 Z1827 4),Z6911,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2680,Z3791⟩,⟨⟨(R u4 Z978 4),Z6157,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2010,(R Z7244 u110 110),Z2010,Z2010⟩,(R u121 Z2934 121),(R (R Z4616 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4906 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u87 Z1162 87) 88),Z6213,(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨(R (R Z2079 u72 72) u120 120),Z7368,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z304 u23 23),(R (R Z5501 u62 62) u126 126),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1397,Z6409,Z1397,Z1397⟩,(R Z2267 u48 48),Z3385⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5858 u62 62) u120 120) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1694 65),Z6654,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 (R u53 Z2524 53) 57),Z3644⟩,⟨⟨Z747,(R Z6041 u80 80),Z747,Z747⟩,⟨(R u53 Z1879 53),Z6999,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2740 117),Z3841⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5006,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1288,Z6261,Z1288,Z1288⟩,⟨Z2136,(R Z7472 u80 80),Z2136,Z2136⟩,(R u121 Z3041 121)⟩,⟨⟨(R u1 Z398 1),Z5675,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1471,Z6501,Z1471,Z1471⟩,(R Z2346 u110 110),Z3446⟩,⟨⟨Z618,Z5882,Z618,Z618⟩,⟨Z1746,Z6734,Z1746,Z1746⟩,Z2605,Z3718⟩,⟨⟨(R u1 Z814 1),Z6081,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1939,Z7126,Z1939,Z1939⟩,(R u117 Z2785 117),Z4080⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5054 u62 62) u124 124) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1335,(R Z6310 u80 80),Z1335,Z1335⟩,⟨(R Z2184 u110 110),Z7703,(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3237⟩,⟨⟨(R u78 Z472 78),(R (R Z5752 u62 62) u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u78 Z1532 78),Z6549,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2421,Z3506⟩,⟨⟨(R u78 Z695 78),Z5965,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1791,Z6872,Z1791,Z1791⟩,Z2662,Z3742⟩,⟨⟨(R (R Z916 u84 84) u86 86),Z6125,(R (R Z916 u84 84) u86 86),(R (R Z916 u84 84) u86 86)⟩,⟨Z1977,(R Z7199 u80 80),Z1977,Z1977⟩,(R u57 Z2919 57),Z4386⟩⟩,⟨⟨⟨(R u65 Z208 65),Z5407,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1373,(R Z6342 u80 80),Z1373,Z1373⟩,Z2224,Z3331⟩,⟨⟨Z526,(R (R Z5794 u62 62) u126 126),Z526,Z526⟩,⟨(R u96 (R u87 Z1588 87) 96),Z6606,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,Z2442,Z3589⟩,⟨⟨Z714,Z6001,Z714,Z714⟩,⟨(R u4 Z1834 4),Z6923,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2695,Z3799⟩,⟨⟨(R u4 Z990 4),Z6169,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2021,Z7258,Z2021,Z2021⟩,(R u121 Z2939 121),(R (R Z4701 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22686 ok22686)
