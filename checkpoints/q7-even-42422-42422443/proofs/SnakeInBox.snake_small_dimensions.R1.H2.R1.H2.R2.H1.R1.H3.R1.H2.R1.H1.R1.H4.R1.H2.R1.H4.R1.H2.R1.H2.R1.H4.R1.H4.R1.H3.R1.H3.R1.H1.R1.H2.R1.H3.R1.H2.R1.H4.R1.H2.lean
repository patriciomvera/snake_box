import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s23983 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 116557158711374) (lf 90119) (lf 90119)) (node (lf 1035923583015338118) (lf 837765196658720814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 1022431475763118118) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798679) (lf 7969840199041750106134) (lf 7986798679) (lf 7986798679))) (node (node (lf 5033271307) (lf 954857684640038940) (lf 5033271307) (lf 5033271307)) (node (lf 26941189316623) (lf 918836585008037946) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 124809335472216) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260711) (lf 990895283926171696) (lf 3260711) (lf 3260711))) (node (node (lf 14161191059) (lf 119855223881756) (lf 14161191059) (lf 14161191059)) (node (lf 34638710399003) (lf 1026937269984690260) (lf 34638710399003) (lf 34638710399003)) (node (lf 12913153246644708950046) (lf 990896381021896716) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3408241)) (node (node (lf 10478020865789331144716) (lf 86869875327006) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125908377182403) (lf 1022420479036063758) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859787) (lf 7010456383720266088468) (lf 1859787) (lf 1859787)) (lf 837764097616855084))) (node (node (node (lf 1597579) (lf 116556554731525) (lf 1597579) (lf 1597579)) (node (lf 15637749925) (lf 1026916379263762478) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412365) (lf 1044959919931719728) (lf 53331750412365) (lf 53331750412365)) (node (lf 14020088513050675347516) (lf 120956614279194) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 81000833945388945089052676) (lf 1026916379263352860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131404458745999) (lf 963872583295090746) (lf 131404458745999) (lf 131404458745999)) (node (lf 12691792317210438565960) (lf 666609714423037964) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3522871) (lf 120960238354488) (lf 3522871) (lf 3522871))) (node (node (lf 84022336846697872777953286) (lf 774706005782396958) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548349) (lf 119855089713242) (lf 1548349) (lf 1548349)) (node (lf 128108474179749) (lf 990873291411587086) (lf 128108474179749) (lf 128108474179749)) (lf 3441021)) (node (node (lf 87421577519247) (lf 94566456148012) (lf 87421577519247) (lf 87421577519247)) (node (lf 963880284776317062) (lf 1022435872601735188) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676941) (lf 6936768486617095995412) (lf 15906676941) (lf 15906676941)) (lf 837765197128482862))) (node (node (node (lf 188423) (lf 8322285573) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 102263037575222) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 1130522266342981692) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 120957285367844) (lf 3178765) (lf 3178765))) (node (node (lf 96217938927759) (lf 102261024309276) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702673) (lf 8043744298613848326220) (lf 11879702673) (lf 11879702673)) (node (lf 121510733439131) (lf 693631312187310092) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195205) (lf 990906279982137406) (lf 3195205) (lf 3195205))) (node (node (lf 466969) (lf 837756400565698590) (lf 466969) (lf 466969)) (node (lf 69823216705567) (lf 1035953267077333092) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076870067985174806694) (lf 693632411698937870) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 8925921308)) (node (node (lf 1297089471254331416) (lf 963864884700430380) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 13490512069) (lf 1044959918186889238) (lf 13490512069) (lf 13490512069)) (node (lf 16040902830) (lf 7674701299961603538964) (lf 16040902830) (lf 16040902830)) (lf 117656670355510))) (node (node (node (lf 1646727) (lf 8926494832) (lf 1646727) (lf 1646727)) (node (lf 97318390243469) (lf 119853210615862) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486509076) (lf 1022435875822960708) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3277079) (lf 7674692302657953431590) (lf 3277079) (lf 3277079))) (node (node (lf 663569) (lf 8456355868) (lf 663569) (lf 663569)) (node (lf 12684927125) (lf 117656200593486) (lf 12684927125) (lf 12684927125)) (node (lf 6510272591) (lf 7674638245168773726220) (lf 6510272591) (lf 6510272591)) (lf 3342681)) (node (node (lf 120409073901723) (lf 954849990877544478) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 124803965452300) (lf 1597507) (lf 1597507)) (node (lf 893003) (lf 8560181040999756775438) (lf 893003) (lf 893003)) (lf 8321728519)) (node (node (lf 11611218085) (lf 94566456623148) (lf 11611218085) (lf 11611218085)) (node (lf 14698520779) (lf 124805576065060) (lf 14698520779) (lf 14698520779)) (node (lf 2023651) (lf 747680005273993238) (lf 2023651) (lf 2023651)) (lf 102261024309253)))) (node (node (node (node (lf 155659) (lf 8926265422) (lf 155659) (lf 155659)) (node (lf 3825541159) (lf 981880382318821422) (lf 3825541159) (lf 3825541159)) (node (lf 8707854109071898132676) (lf 1044959919260631078) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023639) (lf 990900779739562006) (lf 2023639) (lf 2023639))) (node (node (lf 11476770955) (lf 1026915279751708700) (lf 11476770955) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 981886979388588090) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 135804250415303) (lf 138004280344680) (lf 135804250415303) (lf 135804250415303)) (node (lf 3457325) (lf 7969930285327948841008) (lf 3457325) (lf 3457325))) (node (node (lf 12013756563) (lf 8322285596) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 116556689178708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288977) (lf 7674737324360576057356) (lf 6510288977) (lf 6510288977)) (lf 3539313)) (node (node (lf 4228112411) (lf 7822203208151649861676) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 1022435872199081998) (lf 125908377247941) (lf 125908377247941)) (node (lf 1663147) (lf 8559982885914686996500) (lf 1663147) (lf 1663147)) (lf 1026915281966759980))) (node (node (node (lf 7158066364012550996100) (lf 1035945568885194757) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 8486529190285791756334) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192781) (lf 124807723647032) (lf 62128917192781) (lf 62128917192781)) (node (lf 14093884496544902529086) (lf 990895282449776666) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 112709673787531) (lf 112155286749212) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959783715651726) (lf 1026922976333529146) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12691792317210438467608) (lf 7674512144379207122956) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277113) (lf 7969849227131725791292) (lf 3277113) (lf 3277113))) (node (node (lf 118208171532435) (lf 8412499010814847860766) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570745373) (lf 119855089844314) (lf 68723570745373) (lf 68723570745373)) (node (lf 1044961022799544484) (lf 6493929531958414721038) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3359103)) (node (node (lf 855771350710796430) (lf 8412553061706957799468) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1035945575395639430) (lf 1022407285433204758) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1957999) (lf 990888684977258516) (lf 1957999) (lf 1957999)) (lf 954858787440328750))) (node (node (node (lf 1237127) (lf 8456503303) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 6443089974) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 1022424880303865918) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 990899681167441956) (lf 3293453) (lf 3293453))) (node (node (lf 783705509597364358) (lf 112155421147164) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 981896876469731404) (lf 1466419) (lf 1466419)) (node (lf 1126020867820175514) (lf 7969687071156861091852) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3342661) (lf 8560181070686570725444) (lf 3342661) (lf 3342661))) (node (node (lf 14563877015) (lf 918821192918990878) (lf 14563877015) (lf 14563877015)) (node (lf 69823216607263) (lf 126452293927014) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273498665) (lf 7674593210272011567118) (lf 57731273498665) (lf 57731273498665)) (lf 116557158711324)) (node (node (lf 2617548835) (lf 8412697176895033917484) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 124804904976410) (lf 14027399365) (lf 14027399365)) (node (lf 13577312605488510992432) (lf 7674728321559367811092) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 8321941509))) (node (node (node (lf 1646725) (lf 8926511228) (lf 1646725) (lf 1646725)) (node (lf 103915460010125) (lf 125351037239350) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510599237829) (lf 1022431477910601798) (lf 121510599237829) (lf 121510599237829)) (node (lf 3490077) (lf 990896382766727206) (lf 3490077) (lf 3490077))) (node (node (lf 14026940559) (lf 116556688949276) (lf 14026940559) (lf 14026940559)) (node (lf 103366039732372) (lf 119855223881806) (lf 103366039732372) (lf 103366039732372)) (node (lf 6510207007) (lf 855760899175546892) (lf 6510207007) (lf 6510207007)) (lf 3391845)) (node (node (lf 981871590588432522) (lf 981871586628550686) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 1022425976460066828) (lf 14161584323) (lf 14161584323)) (node (lf 811051) (lf 6051207677487115059220) (lf 811051) (lf 811051)) (lf 86865042718727)) (node (node (lf 8412490009117514285188) (lf 963865983540707374) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 1022425978070679588) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 7969741119849947774998) (lf 2056403) (lf 2056403)) (lf 102263507779642)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8926494798) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 8412670156396781273134) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 1130507971886301232) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908953) (lf 990882088310046746) (lf 1908953) (lf 1908953))) (node (node (lf 13624270987) (lf 95661135872028) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 102262903521338) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135804116066455) (lf 7010402336126691033100) (lf 135804116066455) (lf 135804116066455)) (node (lf 3522863) (lf 936852081955274808) (lf 3522863) (lf 3522863))) (node (node (lf 83418980732527781374738436) (lf 126452293746716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916399648923) (lf 1026938369496318038) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892579) (lf 8560226075896518934540) (lf 1892579) (lf 1892579)) (lf 3539315)) (node (node (lf 253975) (lf 8412499018511429255212) (lf 253975) (lf 253975)) (node (lf 8412670172895966150788) (lf 1022407285298987028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8389533805) (lf 7231862348601457147924) (lf 8389533805) (lf 8389533805)) (lf 94565516541957))) (node (node (node (lf 303109) (lf 117656804900950) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 95665834033198) (lf 11611234467) (lf 11611234467)) (node (lf 14027423944) (lf 124809065988152) (lf 14027423944) (lf 14027423944)) (node (lf 3547567) (lf 990899680496353306) (lf 3547567) (lf 3547567))) (node (node (lf 918813498284261508) (lf 6442893340) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62125695688749) (lf 102263037886522) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564384969) (lf 5682272791614206427148) (lf 14564384969) (lf 14564384969)) (node (lf 3391803) (lf 990900782289698876) (lf 3391803) (lf 3391803))) (node (node (lf 963857191877664902) (lf 86866653528094) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685107373) (lf 125352782102624) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 7231799294908138962958) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473791)) (node (node (lf 104464276177038) (lf 918828889500385324) (lf 104464276177038) (lf 104464276177038)) (node (lf 5973286983) (lf 1022421579084578838) (lf 5973286983) (lf 5973286983)) (node (lf 7584210991) (lf 972858889278521364) (lf 7584210991) (lf 7584210991)) (lf 95665967710213))) (node (node (node (lf 204817) (lf 125353251962980) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651596) (lf 8456355894) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14430134419) (lf 1022435875420307518) (lf 14430134419) (lf 14430134419)) (node (lf 3178773) (lf 792724797640802342) (lf 3178773) (lf 3178773))) (node (node (lf 1140973581) (lf 112158508154908) (lf 1140973581) (lf 1140973581)) (node (lf 1532083) (lf 1026932873548824652) (lf 1532083) (lf 1532083)) (node (lf 14832845012) (lf 990882087370522636) (lf 14832845012) (lf 14832845012)) (node (lf 3490125) (lf 8560262135479863541828) (lf 3490125) (lf 3490125))) (node (node (lf 32437673631771) (lf 981871586225799198) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 666609717308719116) (lf 12819226783) (lf 12819226783)) (node (lf 15638257893) (lf 990888684574605326) (lf 15638257893) (lf 15638257893)) (lf 9060483100)) (node (node (lf 8338730055520019054755) (lf 94565516967980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 1022431474957811738) (lf 15638077641) (lf 15638077641)) (node (lf 958563) (lf 990906277163565076) (lf 958563) (lf 958563)) (lf 8926511158))) (node (node (node (lf 1384601) (lf 86866653331484) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486564) (lf 1035953265466703926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990910679573217476) (lf 1044959921408114758) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3277089) (lf 855780690384846896) (lf 3277089) (lf 3277089))) (node (node (lf 936845489248256140) (lf 1035945568885194780) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 31339772698647) (lf 126451354222670) (lf 31339772698647) (lf 31339772698647)) (node (lf 6107619359) (lf 1044912086343680012) (lf 6107619359) (lf 6107619359)) (lf 3424615)) (node (node (lf 8043618172539877081226) (lf 86868935573534) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042021443) (lf 138003474382860) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941731) (lf 7010438369321756573716) (lf 1941731) (lf 1941731)) (lf 1035914782559158277)) (node (node (lf 88859811084653856798556166) (lf 7527109347266800336942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386380) (lf 1044959919126413348) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1728691) (lf 7010555464011580047382) (lf 1728691) (lf 1728691)) (lf 102263507894330)))) (node (node (node (node (lf 1138823) (lf 116557293027412) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 981880382721572910) (lf 11342766245) (lf 11342766245)) (node (lf 5436465167) (lf 1130517867491098672) (lf 5436465167) (lf 5436465167)) (node (lf 1007675) (lf 7969786158045244817434) (lf 1007675) (lf 1007675))) (node (node (lf 1155085) (lf 954858784151683100) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 954865383100809274) (lf 105015240155279) (lf 105015240155279)) (node (lf 9076770979996205891734) (lf 5682263784414951669772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260721) (lf 120959030247480) (lf 3260721) (lf 3260721))) (node (node (lf 14295408787) (lf 6862963501421172195358) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150620029082) (lf 117656200675414) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598678076773038304280644) (lf 6493920524759159963662) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3219847)) (node (node (lf 17044242358287) (lf 94563234922540) (lf 17044242358287) (lf 17044242358287)) (node (lf 98530627489893313900199942) (lf 1022424877485293588) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693645) (lf 6936723450620822208532) (lf 7315693645) (lf 7315693645)) (lf 94566456066053))) (node (node (node (lf 1351813) (lf 119855693938778) (lf 1351813) (lf 1351813)) (node (lf 12550791339) (lf 963872580610506806) (lf 12550791339) (lf 12550791339)) (node (lf 14027391120) (lf 1022421581634715708) (lf 14027391120) (lf 14027391120)) (node (lf 3227913) (lf 1044956070164627482) (lf 3227913) (lf 3227913))) (node (node (lf 81605370651179753903570950) (lf 918836583665713180) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524526761) (lf 102263038017594) (lf 97318524526761) (lf 97318524526761)) (node (lf 977398781112287384) (lf 7969669056758351577100) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3195197) (lf 8560262131081817030716) (lf 3195197) (lf 3195197))) (node (node (lf 3825410071) (lf 86869874753566) (lf 3825410071) (lf 3825410071)) (node (lf 34638576148511) (lf 8322416736) (lf 34638576148511) (lf 34638576148511)) (node (lf 128108608413863) (lf 990874390923231246) (lf 128108608413863) (lf 128108608413863)) (lf 94560953008133)) (node (node (lf 6509797401) (lf 8043735273822407524396) (lf 6509797401) (lf 6509797401)) (node (lf 7047028805) (lf 1130517865746268182) (lf 7047028805) (lf 7047028805)) (node (lf 8523735119) (lf 7674692292762348781588) (lf 8523735119) (lf 8523735119)) (lf 102263507337270))) (node (node (node (lf 79791760605869320014184452) (lf 126452159528965) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318390292621) (lf 116556688949302) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 1044959920871243838) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326229) (lf 936839987327336486) (lf 3326229) (lf 3326229))) (node (node (lf 139277) (lf 6443089948) (lf 139277) (lf 139277)) (node (lf 12550824083) (lf 981902372551442510) (lf 12550824083) (lf 12550824083)) (node (lf 6510305367) (lf 990883186882166796) (lf 6510305367) (lf 6510305367)) (lf 3178841)) (node (node (lf 102815008776339) (lf 86869874950174) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564861) (lf 1022401787203895308) (lf 1564861) (lf 1564861)) (node (lf 15638241449) (lf 7969840194643703595022) (lf 15638241449) (lf 15638241449)) (lf 126450682527749)) (node (node (lf 95119098552483) (lf 1026915281362780204) (lf 95119098552483) (lf 95119098552483)) (node (lf 6107553867) (lf 138003474497562) (lf 6107553867) (lf 6107553867)) (node (lf 974899) (lf 693636809745448982) (lf 974899) (lf 974899)) (lf 918836587491065914))) (node (node (node (lf 1138699) (lf 783720896249823260) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 8456634422) (lf 1433647) (lf 1433647)) (node (lf 990910679573102740) (lf 124809335406672) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260709) (lf 1044931877552980016) (lf 3260709) (lf 3260709))) (node (node (lf 1812127763) (lf 119853210615836) (lf 1812127763) (lf 1812127763)) (node (lf 171527639580696) (lf 8456732750) (lf 171527639580696) (lf 171527639580696)) (node (lf 8523538511) (lf 990895281510252556) (lf 8523538511) (lf 8523538511)) (lf 3359083)) (node (node (lf 15944730714125) (lf 1026907584915603486) (lf 15944730714125) (lf 15944730714125)) (node (lf 97926681079912863791333380) (lf 1022407284896333838) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958115) (lf 6125012668180596998164) (lf 1958115) (lf 1958115)) (lf 783720902088310828)) (node (node (lf 783718705347707014) (lf 837765194645454894) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121509793849485) (lf 1130506871703568422) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852564565) (lf 972859988790149142) (lf 7852564565) (lf 7852564565)) (lf 112159112429644))))) (node (node (node (node (node (lf 155655) (lf 117656670355534) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 8412634127599762243630) (lf 1384489) (lf 1384489)) (node (lf 130306960629957) (lf 1130517866820010022) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986798647) (lf 990895282181341206) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812062219) (lf 963864884028997660) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994319) (lf 918836586081779770) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839052823) (lf 138003475005528) (lf 5839052823) (lf 5839052823)) (node (lf 3309863) (lf 7674701315354766327856) (lf 3309863) (lf 3309863))) (node (node (lf 10403111059) (lf 125351037239324) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 116555749523540) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288977) (lf 8560145011103226118156) (lf 6510288977) (lf 6510288977)) (lf 3441009)) (node (node (lf 1302559) (lf 783720896786710572) (lf 1302559) (lf 1302559)) (node (lf 117111747322053) (lf 1022424877082640398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1859755) (lf 7674539170375017906196) (lf 1859755) (lf 1859755)) (lf 918828887084204037))) (node (node (node (lf 1335443) (lf 116557159055444) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 95665028595758) (lf 15637815465) (lf 15637815465)) (node (lf 62127843434573) (lf 124807186710584) (lf 62127843434573) (lf 62127843434573)) (node (lf 1711436586065756220) (lf 7010609509406131847194) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 81000834017446539126980612) (lf 95665028186140) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010555477762724118670) (lf 981886979791339578) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 103971162662587912732344344) (lf 6936642381429482881036) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178809) (lf 1044949469739221048) (lf 3178809) (lf 3178809))) (node (node (lf 84023517438318590189256710) (lf 6862972508620426952734) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33539064438813) (lf 119855223930970) (lf 33539064438813) (lf 33539064438813)) (node (lf 130307497435301) (lf 8559955861018387841038) (lf 130307497435301) (lf 130307497435301)) (lf 3473789)) (node (node (lf 105014032031895) (lf 837764093925867564) (lf 105014032031895) (lf 105014032031895)) (node (lf 1035937878814244998) (lf 124809334915092) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676909) (lf 7010555462912068419604) (lf 15906676909) (lf 15906676909)) (lf 837765192095219719))) (node (node (node (lf 319495) (lf 8926494816) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 963882476215304246) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 124809335242812) (lf 6107619411) (lf 6107619411)) (node (lf 3195149) (lf 7674701308757696561188) (lf 3195149) (lf 3195149))) (node (node (lf 96217938911371) (lf 102262098051100) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879686313) (lf 963882476886474828) (lf 11879686313) (lf 11879686313)) (node (lf 121510733373595) (lf 6936669403027247153164) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227973) (lf 8560226103384309628990) (lf 3227973) (lf 3227973))) (node (node (lf 729113) (lf 918821190637289502) (lf 729113) (lf 729113)) (node (lf 34638307647519) (lf 125352782200932) (lf 34638307647519) (lf 34638307647519)) (node (lf 1908841) (lf 6936669404126758780942) (lf 1908841) (lf 1908841)) (lf 9060139036)) (node (node (lf 1297089471254331408) (lf 8412679162496524402732) (lf 1297089471254331408) (lf 1297089471254331408)) (node (lf 14027399367) (lf 1022407285701640218) (lf 14027399367) (lf 14027399367)) (node (lf 62129856913457) (lf 7969849205141493235732) (lf 62129856913457) (lf 62129856913457)) (lf 8926265398))) (node (node (node (lf 1187973) (lf 9060712560) (lf 1187973) (lf 1187973)) (node (lf 130304007577765) (lf 119854284357686) (lf 130304007577765) (lf 130304007577765)) (node (lf 119311307530437) (lf 124809335308356) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293463) (lf 7969840207837843128358) (lf 3293463) (lf 3293463))) (node (node (lf 5436219409) (lf 981901273039798300) (lf 5436219409) (lf 5436219409)) (node (lf 12617924772) (lf 119853210615886) (lf 12617924772) (lf 12617924772)) (node (lf 8523620439) (lf 7969786150348663422988) (lf 8523620439) (lf 8523620439)) (lf 3162463)) (node (node (lf 120409073868947) (lf 8043744273325080887326) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 1022420478901846028) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 7969930266636251168782) (lf 892971) (lf 892971)) (lf 9060712476)) (node (node (lf 125905692598437) (lf 94566456721452) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980235) (lf 1022420480512458788) (lf 13758980235) (lf 13758980235)) (node (lf 2023635) (lf 6936723451720333836310) (lf 2023635) (lf 2023635)) (lf 102263507648570)))) (node (node (node (node (lf 286731) (lf 9060483150) (lf 286731) (lf 286731)) (node (lf 7046766631) (lf 95663954706478) (lf 7046766631) (lf 7046766631)) (node (lf 8117504253868195217548) (lf 124806381371440) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577781975) (lf 7969930271034297679894) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624254603) (lf 94565516541980) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 102261024473146) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311441649815) (lf 5460875833932270125068) (lf 119311441649815) (lf 119311441649815)) (node (lf 3506477) (lf 990906279042613296) (lf 3506477) (lf 3506477))) (node (node (lf 14161240211) (lf 8456503324) (lf 14161240211) (lf 14161240211)) (node (lf 94905178115550791936065562) (lf 981902372954128470) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 990900779068473356) (lf 827491) (lf 827491)) (lf 3359091)) (node (node (lf 253979) (lf 7895990184446622285868) (lf 253979) (lf 253979)) (node (lf 7822338331541218279556) (lf 124809334865934) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9224444023323630321834) (lf 6493992585651732906004) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 1026915282100977708))) (node (node (node (lf 1089541) (lf 117656670568534) (lf 1089541) (lf 1089541)) (node (lf 3959791659) (lf 1026916381008625710) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192777) (lf 124807857881144) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162371) (lf 8560136011600552755226) (lf 3162371) (lf 3162371))) (node (node (lf 112711552835723) (lf 5234933788) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 1035930175722487866) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12691792317210304249880) (lf 7969660049559096819724) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3309881) (lf 990896384243122236) (lf 3309881) (lf 3309881))) (node (node (lf 711652314142883974) (lf 783713204902936606) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1423171021246398492) (lf 119855224062042) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1062975421309026468) (lf 675618013189423118) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3383707)) (node (node (lf 87421510402190) (lf 837764096207568940) (lf 87421510402190) (lf 87421510402190)) (node (lf 1646665) (lf 1022408384944848918) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 846758097833099284) (lf 7584211047) (lf 7584211047)) (lf 1026916381612605486))) (node (node (node (lf 1368199) (lf 9060728928) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 125351037091894) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 1022425979815510078) (lf 14295916691) (lf 14295916691)) (node (lf 3162383) (lf 7969930278730879074340) (lf 3162383) (lf 3162383))) (node (node (lf 783713206245908614) (lf 963882476215304220) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3959873587) (lf 112157703012428) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 990876589812301836) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3342663) (lf 7969930296323065118788) (lf 3342663) (lf 3342663))) (node (node (lf 14563877013) (lf 918821193858514974) (lf 14563877013) (lf 14563877013)) (node (lf 11732696719070832541726) (lf 8456732784) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 62129454243913) (lf 7969741115451901263886) (lf 62129454243913) (lf 62129454243913)) (lf 117656804573212)) (node (node (lf 11208532131) (lf 981879284283686956) (lf 11208532131) (lf 11208532131)) (node (lf 14564270277) (lf 1022420479841370138) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510795824) (lf 990899680093700116) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 8926494774))) (node (node (node (lf 1253521) (lf 783713199668314140) (lf 1253521) (lf 1253521)) (node (lf 130303739076749) (lf 7516979254) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 1130517868967493702) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178785) (lf 7969930279830390702118) (lf 3178785) (lf 3178785))) (node (node (lf 11879456909) (lf 981902372551442460) (lf 11879456909) (lf 11879456909)) (node (lf 12617810068) (lf 7516979278) (lf 12617810068) (lf 12617810068)) (node (lf 8523620383) (lf 936825693676175372) (lf 8523620383) (lf 8523620383)) (lf 3424613)) (node (node (lf 981886983952621714) (lf 981871587702292510) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 13624729795) (lf 1022431474018287628) (lf 13624729795) (lf 13624729795)) (node (lf 614443) (lf 6124994653782087483412) (lf 614443) (lf 614443)) (lf 86870478929950)) (node (node (lf 1368103) (lf 95663954509870) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 1022431475628900388) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 990883187553255446) (lf 2056371) (lf 2056371)) (lf 102262903357445)))) (node (node (node (node (lf 1138821) (lf 8926511182) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 8043744282121173909550) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898083468) (lf 1022424879364341808) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16510681304) (lf 7969741122048971030554) (lf 16510681304) (lf 16510681304))) (node (node (lf 11476885643) (lf 837765192095219740) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510351) (lf 102263037739066) (lf 97318524510351) (lf 97318524510351)) (node (lf 1108004270019068102) (lf 7674485122781442850828) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3178801) (lf 972880879511109688) (lf 3178801) (lf 3178801))) (node (node (lf 10182981044251920580612) (lf 8322416668) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015911276699) (lf 1035945568885276758) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859779) (lf 990910674673270796) (lf 1859779) (lf 1859779)) (lf 3252619)) (node (node (lf 4228112399) (lf 783720901484331052) (lf 4228112399) (lf 4228112399)) (node (lf 8412670172896167501956) (lf 1022408384810631188) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584194637) (lf 7674584206371291693076) (lf 7584194637) (lf 7584194637)) (lf 94566926385196))) (node (node (node (lf 565253) (lf 119855693693018) (lf 565253) (lf 565253)) (node (lf 12550774955) (lf 95665968250926) (lf 12550774955) (lf 12550774955)) (node (lf 114912656949392) (lf 15235514424) (lf 114912656949392) (lf 114912656949392)) (node (lf 3383707) (lf 990900780007997466) (lf 3383707) (lf 3383707))) (node (node (lf 918828891447050372) (lf 125351036895260) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695672337) (lf 1026922978078392378) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564384921) (lf 6936651388628737638412) (lf 14564384921) (lf 14564384921)) (node (lf 3440955) (lf 7969930291925018607676) (lf 3440955) (lf 3440955))) (node (node (lf 963857191810515078) (lf 86867861487646) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548461) (lf 126451354222688) (lf 1548461) (lf 1548461)) (node (lf 108203214782563297027211302) (lf 7305586271203111387150) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3539327)) (node (node (lf 855771350710796430) (lf 1026915279751987244) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047028807) (lf 1022424877619511318) (lf 7047028807) (lf 7047028807)) (node (lf 8523735143) (lf 120956211626004) (lf 8523735143) (lf 8523735143)) (lf 95666438127662))) (node (node (node (lf 335889) (lf 125353252077668) (lf 335889) (lf 335889)) (node (lf 90673421238057828838834188) (lf 981901273039798326) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569923) (lf 1130522266477199422) (lf 14698569923) (lf 14698569923)) (node (lf 3195157) (lf 7674638259462424887334) (lf 3195157) (lf 3195157))) (node (node (lf 139279) (lf 112158642372636) (lf 139279) (lf 139279)) (node (lf 1466531) (lf 112158642667596) (lf 1466531) (lf 1466531)) (node (lf 14832845004) (lf 6494001588452941152268) (lf 14832845004) (lf 14832845004)) (node (lf 3457359) (lf 990910679236673616) (lf 3457359) (lf 3457359))) (node (node (lf 50031738724379) (lf 86867861684254) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911243935) (lf 1022398488668962828) (lf 105015911243935) (lf 105015911243935)) (node (lf 15638257865) (lf 936826793187803150) (lf 15638257865) (lf 15638257865)) (lf 125351036682245)) (node (node (lf 1351717) (lf 94566322274348) (lf 1351717) (lf 1351717)) (node (lf 15638143177) (lf 1130517866014703642) (lf 15638143177) (lf 15638143177)) (node (lf 958547) (lf 1044956069761974292) (lf 958547) (lf 958547)) (lf 8456159239))) (node (node (node (lf 1646745) (lf 86867861291036) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 125352782102582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 990910679573217428) (lf 1022435876628267088) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3178789) (lf 891809487940681776) (lf 3178789) (lf 3178789))) (node (node (lf 1204243) (lf 117655261069340) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 126452293746766) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523571279) (lf 7010609501709550452748) (lf 8523571279) (lf 8523571279)) (lf 3457383)) (node (node (lf 1946378261) (lf 86869740879902) (lf 1946378261) (lf 1946378261)) (node (lf 55531042054213) (lf 1044959917515800588) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056429) (lf 7674521155976508391444) (lf 2056429) (lf 2056429)) (lf 86868935032837)) (node (node (lf 96218610196643) (lf 837765193437495342) (lf 96218610196643) (lf 96218610196643)) (node (lf 12249124496039062568972) (lf 1022413883576811558) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1126035161941164210) (lf 990888685111476246) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 102263037575175)))) (node (node (node (node (lf 1204359) (lf 1026937272199315540) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 8412697177994545545262) (lf 11879653543) (lf 11879653543)) (node (lf 5302181903) (lf 1022435874480783408) (lf 5302181903) (lf 5302181903)) (node (lf 2056411) (lf 990888685379911706) (lf 2056411) (lf 2056411))) (node (node (lf 24740957921293) (lf 963865983540641820) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403519221903) (lf 8043744288718243676218) (lf 131403519221903) (lf 131403519221903)) (node (lf 1108004270018969750) (lf 6051198665889813790732) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3309873) (lf 936856480001851448) (lf 3309873) (lf 3309873))) (node (node (lf 14295441557) (lf 774706003769131038) (lf 14295441557) (lf 14295441557)) (node (lf 9224227824150619963546) (lf 117656200806486) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076773038304280612) (lf 6936642382528994508814) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375485)) (node (node (lf 34636696870935) (lf 94564442882092) (lf 34636696870935) (lf 34636696870935)) (node (lf 98531217821732469624815622) (lf 1022425976996937748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501005) (lf 7010510426915794632724) (lf 8389501005) (lf 8389501005)) (lf 94566926499884))) (node (node (node (lf 1613957) (lf 126450683084805) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 102261024309302) (lf 12550758563) (lf 12550758563)) (node (lf 114912656949392) (lf 1022424880169648188) (lf 114912656949392) (lf 114912656949392)) (node (lf 3260681) (lf 747687701855387684) (lf 3260681) (lf 3260681))) (node (node (lf 81605370723237347941498886) (lf 102259816349724) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702701) (lf 102263038115898) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 990874390789013516) (lf 1794139) (lf 1794139)) (node (lf 3162431) (lf 1044956072446328892) (lf 3162431) (lf 3162431))) (node (node (lf 5972893719) (lf 837756397344473118) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705591) (lf 8456634464) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266394310) (lf 8559964868217642598414) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 95666437472284)) (node (node (lf 6509797393) (lf 954857685445673004) (lf 6509797393) (lf 6509797393)) (node (lf 5973352521) (lf 1022435872735952918) (lf 5973352521) (lf 5973352521)) (node (lf 8523735087) (lf 990895282047123476) (lf 8523735087) (lf 8523735087)) (lf 102258474139655))) (node (node (node (lf 1187975) (lf 126452293746693) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 117654187327542) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544182333624451366932) (lf 1022425980218163268) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162391) (lf 120957419585574) (lf 3162391) (lf 3162391))) (node (node (lf 3288473613) (lf 125351037091868) (lf 3288473613) (lf 3288473613)) (node (lf 12685041829) (lf 117654187327566) (lf 12685041829) (lf 12685041829)) (node (lf 6510305359) (lf 6936768482219049484300) (lf 6510305359) (lf 6510305359)) (lf 3227993)) (node (node (lf 120407194820755) (lf 8043735266125826129950) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564849) (lf 1022407284762116108) (lf 1564849) (lf 1564849)) (node (lf 1049465172316979368) (lf 990895281644470286) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 126452897726492)) (node (node (lf 11611185315) (lf 1026915281496997932) (lf 11611185315) (lf 11611185315)) (node (lf 6107521091) (lf 1044959918455324698) (lf 6107521091) (lf 6107521091)) (node (lf 811059) (lf 6936669408524805292054) (lf 811059) (lf 811059)) (lf 102259816349701))) (node (node (node (lf 1006739467) (lf 94561624227868) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994347) (lf 8456732726) (lf 34637904994347) (lf 34637904994347)) (node (lf 1761367) (lf 138003474939984) (lf 1761367) (lf 1761367)) (node (lf 3162407) (lf 7010609521500759752752) (lf 3162407) (lf 3162407))) (node (node (lf 10134659219) (lf 1026940568519524380) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423445192728) (lf 963886874932985940) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 5839118367) (lf 8560136003903971360780) (lf 5839118367) (lf 5839118367)) (lf 3457387)) (node (node (lf 1946329101) (lf 1035914784170360862) (lf 1946329101) (lf 1946329101)) (node (lf 97926681115941660810297348) (lf 1022408384407977998) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2056431) (lf 6493947549655459119124) (lf 2056431) (lf 2056431)) (lf 94561624227845)) (node (node (lf 8486285992611741450374) (lf 8412553062806469427246) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510062301381) (lf 1022421580158320678) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800679) (lf 120956345843734) (lf 8523800679) (lf 8523800679)) (lf 112158508154885))))) (node (node (node (node (node (lf 286727) (lf 117656804573262) (lf 286727) (lf 286727)) (node (lf 2751782949) (lf 918829989951537198) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 1022435873809694758) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986667575) (lf 7674701301061115166742) (lf 7986667575) (lf 7986667575))) (node (node (lf 9597722763) (lf 981879282806915100) (lf 9597722763) (lf 9597722763)) (node (lf 61027123601455) (lf 918836587021303866) (lf 61027123601455) (lf 61027123601455)) (node (lf 119311441748167) (lf 1044959922616074328) (lf 119311441748167) (lf 119311441748167)) (node (lf 3375405) (lf 7674728336952530599984) (lf 3375405) (lf 3375405))) (node (node (lf 12013723795) (lf 126450683084828) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 116556554829908) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794713) (lf 7674728317161321299980) (lf 794713) (lf 794713)) (lf 3457393)) (node (node (lf 2080595991) (lf 6862972516317008347180) (lf 2080595991) (lf 2080595991)) (node (lf 125907840344261) (lf 1022425976594284558) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056395) (lf 7969687075554907602964) (lf 2056395) (lf 2056395)) (lf 94566926106668))) (node (node (node (lf 1597587) (lf 117656670437462) (lf 1597587) (lf 1597587)) (node (lf 1044931881915957412) (lf 95665833902126) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62127843434569) (lf 138001326243896) (lf 62127843434569) (lf 62127843434569)) (node (lf 1711436586065690684) (lf 7674692296060883664922) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 81000834017453136398098436) (lf 95665967710236) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8781505959783715651750) (lf 981886980865081402) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691792317210438565912) (lf 7010429357724455305228) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3211577) (lf 127558113624120) (lf 3211577) (lf 3211577))) (node (node (lf 84023517546404981246148614) (lf 783713201815928862) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860077) (lf 8486529214475047567450) (lf 68723570860077) (lf 68723570860077)) (node (lf 1062977070778040516) (lf 5682272792713718054926) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3506557)) (node (node (lf 105014032031887) (lf 7896044227642150830124) (lf 105014032031887) (lf 105014032031887)) (node (lf 8486466154191170060422) (lf 1044959918052671508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906480301) (lf 7231916391796985692180) (lf 15906480301) (lf 15906480301)) (lf 837765197262700590))) (node (node (node (lf 581639) (lf 9060712544) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 112158642372662) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 138003474776124) (lf 14430150867) (lf 14430150867)) (node (lf 3244301) (lf 7674728330355460833316) (lf 3244301) (lf 3244301))) (node (node (lf 6420178585566483398790) (lf 102262903357468) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11879686289) (lf 963882478765523020) (lf 11879686289) (lf 11879686289)) (node (lf 1126020867820241098) (lf 7010456379322219577356) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260741) (lf 990910678028714046) (lf 3260741) (lf 3260741))) (node (node (lf 5973155865) (lf 7896125284738862252062) (lf 5973155865) (lf 5973155865)) (node (lf 69823216672815) (lf 125352782299236) (lf 69823216672815) (lf 69823216672815)) (node (lf 62129454243941) (lf 7010456380421731205134) (lf 62129454243941) (lf 62129454243941)) (lf 102263507337244)) (node (node (lf 1297089471254298640) (lf 963864886579478572) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 14564270279) (lf 1022408385213284378) (lf 14564270279) (lf 14564270279)) (node (lf 62129454063665) (lf 990896381558767636) (lf 62129454063665) (lf 62129454063665)) (lf 126450682740743))) (node (node (node (lf 1253509) (lf 8926511216) (lf 1253509) (lf 1253509)) (node (lf 103915728511117) (lf 119855089664054) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307530389) (lf 138003474841668) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326231) (lf 990895283255083046) (lf 3326231) (lf 3326231))) (node (node (lf 9731956877) (lf 116554675683356) (lf 9731956877) (lf 9731956877)) (node (lf 12617924756) (lf 119854284357710) (lf 12617924756) (lf 12617924756)) (node (lf 6510272543) (lf 990888684440387596) (lf 6510272543) (lf 6510272543)) (lf 3318163)) (node (node (lf 120409073868939) (lf 963857188119035934) (lf 120409073868939) (lf 120409073868939)) (node (lf 5033730115) (lf 1022421578413490188) (lf 5033730115) (lf 5033730115)) (node (lf 909411) (lf 990906276760911886) (lf 909411) (lf 909411)) (lf 8926511132)) (node (node (lf 15369314469) (lf 837765192095285294) (lf 15369314469) (lf 15369314469)) (node (lf 14698504387) (lf 1022421580024102948) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 7305658333195195957270) (lf 2023603) (lf 2023603)) (lf 102263641866298)))) (node (node (node (node (lf 548875) (lf 126450682937349) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 95665967972398) (lf 3288670245) (lf 3288670245)) (node (lf 8707800064226900869260) (lf 1022420481317765168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023657) (lf 990906277297782806) (lf 2023657) (lf 2023657))) (node (node (lf 10403045515) (lf 94566321848348) (lf 10403045515) (lf 10403045515)) (node (lf 91277957880799342247591950) (lf 1035930175722340410) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 135804250415255) (lf 5534662810227242549260) (lf 135804250415255) (lf 135804250415255)) (node (lf 3522861) (lf 8560226095687728234544) (lf 3522861) (lf 3522861))) (node (node (lf 1220629) (lf 125351842578460) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 981902374027870294) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 7969930265536739541004) (lf 843875) (lf 843875)) (lf 3391859)) (node (node (lf 2080563215) (lf 8043564137036567134252) (lf 2080563215) (lf 2080563215)) (node (lf 8412634141899923931268) (lf 1044959917650018318) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941613) (lf 738671706507608084) (lf 1941613) (lf 1941613)) (lf 1035922479140667397))) (node (node (node (lf 106501) (lf 117656066375685) (lf 106501) (lf 106501)) (node (lf 3959808043) (lf 1035923580129165358) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192721) (lf 124808529051704) (lf 62128917192721) (lf 62128917192721)) (node (lf 3195139) (lf 7674701303260138422298) (lf 3195139) (lf 3195139))) (node (node (lf 112711552868493) (lf 117653515976732) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 102262098362426) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564384981) (lf 990873291277369356) (lf 14564384981) (lf 14564384981)) (node (lf 3326265) (lf 7674728343549600366652) (lf 3326265) (lf 3326265))) (node (node (lf 7895918115861830975622) (lf 783713205037154334) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1548475) (lf 125351842578528) (lf 1548475) (lf 1548475)) (node (lf 57731273252903) (lf 6936651389728249266190) (lf 57731273252903) (lf 57731273252903)) (lf 3408255)) (node (node (lf 104464276209814) (lf 837764097012875308) (lf 104464276209814) (lf 104464276209814)) (node (lf 4899528773) (lf 124804636540950) (lf 4899528773) (lf 4899528773)) (node (lf 8523751535) (lf 855765297222058004) (lf 8523751535) (lf 8523751535)) (lf 1035923578652311557))) (node (node (node (lf 1630343) (lf 1035953265466703877) (lf 1630343) (lf 1630343)) (node (lf 90671650296583557193433100) (lf 7516831798) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14698602707) (lf 1022431477373730878) (lf 14698602707) (lf 14698602707)) (node (lf 3211535) (lf 990906278237306916) (lf 3211535) (lf 3211535))) (node (node (lf 783713206178758790) (lf 112156629106716) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3959840803) (lf 112158508318796) (lf 3959840803) (lf 3959840803)) (node (lf 1126020317460381850) (lf 8559982881516640485388) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375437) (lf 990906280384790596) (lf 3375437) (lf 3375437))) (node (node (lf 118757524684948) (lf 954849988058923038) (lf 118757524684948) (lf 118757524684948)) (node (lf 12819325103) (lf 124805710831654) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227529) (lf 7010555459613533536270) (lf 62129454227529) (lf 62129454227529)) (lf 119855827861532)) (node (node (lf 11476967587) (lf 981879285088993324) (lf 11476967587) (lf 11476967587)) (node (lf 15638012101) (lf 1022421579353014298) (lf 15638012101) (lf 15638012101)) (node (lf 13577312604388730732592) (lf 990900779605344276) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 8321941511))) (node (node (node (lf 1384593) (lf 86865042718748) (lf 1384593) (lf 1384593)) (node (lf 130304812884109) (lf 8322285622) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311307415701) (lf 1022435875957178438) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211553) (lf 990906278371524646) (lf 3211553) (lf 3211553))) (node (node (lf 14026940557) (lf 117654187327516) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 8322285646) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107619407) (lf 972854491232010252) (lf 6107619407) (lf 6107619407)) (lf 3457381)) (node (node (lf 981886983952621706) (lf 981871588641816606) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 8338874188302428700867) (lf 1022435872064864268) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 109412288176133264657432618) (lf 675621311724306452) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 963857190736281630)) (node (node (lf 56628540203047) (lf 95665833558062) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688531386436) (lf 1022435873675477028) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859795) (lf 792716001547780118) (lf 1859795) (lf 1859795)) (lf 102263507877946)))) (node (node (node (node (lf 1204357) (lf 9060728910) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 963865984212058158) (lf 7046832169) (lf 7046832169)) (node (lf 5436465223) (lf 1022425978875985968) (lf 5436465223) (lf 5436465223)) (node (lf 1024123) (lf 990883187821690906) (lf 1024123) (lf 1024123))) (node (node (lf 13624369291) (lf 918829986595848220) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155303) (lf 8043735281518988918842) (lf 105015240155303) (lf 105015240155303)) (node (lf 972895731106496662) (lf 7969633027961332547596) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211569) (lf 1044938474622779448) (lf 3211569) (lf 3211569))) (node (node (lf 10182981046451145187332) (lf 8456634396) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105015911211163) (lf 117655261151318) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859747) (lf 1044956069225103372) (lf 1859747) (lf 1859747)) (lf 3449251)) (node (node (lf 253967) (lf 783720901618548780) (lf 253967) (lf 253967)) (node (lf 1630279) (lf 792714904921833492) (lf 1630279) (lf 1630279)) (node (lf 7584194605) (lf 990882087907393556) (lf 7584194605) (lf 7584194605)) (lf 94566321848325))) (node (node (node (lf 1155205) (lf 1035947767908483077) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 95665968349230) (lf 11611234443) (lf 11611234443)) (node (lf 114912656949392) (lf 16846127160) (lf 114912656949392) (lf 114912656949392)) (node (lf 3178761) (lf 990906277566218266) (lf 3178761) (lf 3178761))) (node (node (lf 918828891648401540) (lf 8321941532) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11215841098488869093392) (lf 1035930177333149754) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564368585) (lf 7010438364923710062604) (lf 14564368585) (lf 14564368585)) (node (lf 3473723) (lf 990906279847919676) (lf 3473723) (lf 3473723))) (node (node (lf 1677910037) (lf 86868935229470) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 126452159529056) (lf 1564735) (lf 1564735)) (node (lf 131407277777095) (lf 7674521152677973508110) (lf 131407277777095) (lf 131407277777095)) (lf 8926265351)) (node (node (lf 6509813789) (lf 94566322126892) (lf 6509813789) (lf 6509813789)) (node (lf 5436416069) (lf 1022425977131155478) (lf 5436416069) (lf 5436416069)) (node (lf 7449927759) (lf 1044916484390191124) (lf 7449927759) (lf 7449927759)) (lf 95665967710215))) (node (node (node (lf 598033) (lf 125353386295396) (lf 598033) (lf 598033)) (node (lf 90673421238059478307602444) (lf 116554675683382) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698569875) (lf 124809335259198) (lf 14698569875) (lf 14698569875)) (node (lf 3277077) (lf 8560081975002093977638) (lf 3277077) (lf 3277077))) (node (node (lf 3288473615) (lf 117653516173340) (lf 3288473615) (lf 3288473615)) (node (lf 1466515) (lf 116554675683406) (lf 1466515) (lf 1466515)) (node (lf 121510666338508) (lf 6936723446222775697420) (lf 121510666338508) (lf 121510666338508)) (node (lf 3244369) (lf 8560262142076933308496) (lf 3244369) (lf 3244369))) (node (node (lf 50031738707979) (lf 86868935426078) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015844126878) (lf 1130484879725854732) (lf 105015844126878) (lf 105015844126878)) (node (lf 15638257833) (lf 7010609502809062080526) (lf 15638257833) (lf 15638257833)) (lf 125351036682247)) (node (node (lf 10773096719422698307588) (lf 94566456492076) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1663051) (lf 1022435873004388378) (lf 1663051) (lf 1663051)) (node (lf 958515) (lf 6125012669280108625942) (lf 958515) (lf 958515)) (lf 9060728886))) (node (node (node (lf 1646761) (lf 86869740339228) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 126452293746742) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 972894631594852500) (lf 1130522267685158992) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195173) (lf 936845484885475376) (lf 3195173) (lf 3195173))) (node (node (lf 1543675923) (lf 117656066375708) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 8322416718) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107553823) (lf 7674692288364302270476) (lf 6107553823) (lf 6107553823)) (lf 3539303)) (node (node (lf 1946378253) (lf 86869875097630) (lf 1946378253) (lf 1946378253)) (node (lf 55531042086981) (lf 1022399588314824718) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941707) (lf 990874391325884436) (lf 1941707) (lf 1941707)) (lf 86870479208478)) (node (node (lf 127005338443943) (lf 7822257252446690033710) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249124497688531337228) (lf 124805710282790) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389566565) (lf 846759197344727062) (lf 8389566565) (lf 8389566565)) (lf 112155421147141)))) (node (node (node (node (lf 1204363) (lf 1035944469373550597) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 981880383795314734) (lf 15637749927) (lf 15637749927)) (node (lf 100949364581849158054887438) (lf 124809335144496) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056379) (lf 846761396367982618) (lf 2056379) (lf 2056379))) (node (node (lf 42334217805837) (lf 981880382318559260) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105904783) (lf 963872581281824826) (lf 105015105904783) (lf 105015105904783)) (node (lf 1108003719927611542) (lf 6124985642184786214924) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3408183) (lf 1044942872669356088) (lf 3408183) (lf 3408183))) (node (node (lf 954846693886673028) (lf 8412490003615593103390) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224218816401005428890) (lf 117656200904790) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076771388835266596) (lf 7010429358823966933006) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391869)) (node (node (lf 2080595991) (lf 1026915279751790636) (lf 2080595991) (lf 2080595991)) (node (lf 118210990497987) (lf 1022431474555158548) (lf 118210990497987) (lf 118210990497987)) (node (lf 8389500973) (lf 7674593213570546450452) (lf 8389500973) (lf 8389500973)) (lf 95666437537838))) (node (node (node (lf 1105927) (lf 7516979205) (lf 1105927) (lf 1105927)) (node (lf 12550758539) (lf 102262098051126) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 1130511271226540092) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 7010555471708161441828) (lf 3293449) (lf 3293449))) (node (node (lf 81605370723245044590043142) (lf 963872580610506780) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 97318524526737) (lf 112158508171340) (lf 97318524526737) (lf 97318524526737)) (node (lf 6107521051) (lf 6125012663782550487052) (lf 6107521051) (lf 6107521051)) (node (lf 3350935) (lf 990900782423916606) (lf 3350935) (lf 3350935))) (node (node (lf 204821) (lf 837756398552432670) (lf 204821) (lf 204821)) (node (lf 34638576082975) (lf 8456732768) (lf 34638576082975) (lf 34638576082975)) (node (lf 9076870068535266394278) (lf 6125012664882062114830) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 95666571690012)) (node (node (lf 1297053187236364304) (lf 8412670155297269645356) (lf 1297053187236364304) (lf 1297053187236364304)) (node (lf 7047094345) (lf 124809334931478) (lf 7047094345) (lf 7047094345)) (node (lf 7449731119) (lf 8560136008302017871892) (lf 7449731119) (lf 7449731119)) (lf 112159112134710))) (node (node (node (lf 1253511) (lf 126452897923174) (lf 1253511) (lf 1253511)) (node (lf 103915460059277) (lf 117656066375734) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544308436063486623764) (lf 1022431477776384068) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3211543) (lf 1044926379994841126) (lf 3211543) (lf 3211543))) (node (node (lf 5435957261) (lf 7516831772) (lf 5435957261) (lf 5435957261)) (node (lf 12685041813) (lf 1026938369496236110) (lf 12685041813) (lf 12685041813)) (node (lf 8523620443) (lf 7010555458514021908492) (lf 8523620443) (lf 8523620443)) (lf 3277145)) (node (node (lf 102815008776331) (lf 954849988864278558) (lf 102815008776331) (lf 102815008776331)) (node (lf 1548465) (lf 1022408384273760268) (lf 1548465) (lf 1548465)) (node (lf 909421) (lf 7674701296663068655630) (lf 909421) (lf 909421)) (lf 9060614172)) (node (node (lf 125905692565667) (lf 1035922480751755308) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107521035) (lf 1022408385884373028) (lf 6107521035) (lf 6107521035)) (node (lf 111830139851395718072385586) (lf 7010456384819777716246) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 102263507501114))) (node (node (node (lf 1812045835) (lf 918828887084204060) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349391) (lf 918836583800078394) (lf 26941189349391) (lf 26941189349391)) (node (lf 5973401671) (lf 1044959922079203408) (lf 5973401671) (lf 5973401671)) (node (lf 3211559) (lf 7674692308155511570480) (lf 3211559) (lf 3211559))) (node (node (lf 10403094675) (lf 119854284357660) (lf 10403094675) (lf 10403094675)) (node (lf 171527639466008) (lf 981901275321548884) (lf 171527639466008) (lf 171527639466008)) (node (lf 8523538463) (lf 7305766414088694906892) (lf 8523538463) (lf 8523538463)) (lf 3285391)) (node (node (lf 4093878293) (lf 86869741010974) (lf 4093878293) (lf 4093878293)) (node (lf 117111747289283) (lf 1022413881966198798) (lf 117111747289283) (lf 117111747289283)) (node (lf 1958091) (lf 693635710233821204) (lf 1958091) (lf 1958091)) (lf 94566925910060)) (node (node (lf 1035920284480454790) (lf 837765195719196718) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 1022424878693253158) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800663) (lf 7010609507207108591638) (lf 8523800663) (lf 8523800663)) (lf 112159112544332))))) (node (node (node (node (node (lf 548871) (lf 119855693643854) (lf 548871) (lf 548871)) (node (lf 3288670247) (lf 963865983540903982) (lf 3288670247) (lf 3288670247)) (node (lf 130306960629901) (lf 124809335062566) (lf 130306960629901) (lf 130306960629901)) (node (lf 2023655) (lf 990896381692985366) (lf 2023655) (lf 2023655))) (node (node (lf 10403029131) (lf 94564442800156) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 963872580610670650) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311441748119) (lf 127558584336488) (lf 119311441748119) (lf 119311441748119)) (node (lf 3440941) (lf 8560172052492199690288) (lf 3440941) (lf 3440941))) (node (node (lf 14161207443) (lf 7516979228) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 116556689047636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794705) (lf 8560172032700990390284) (lf 794705) (lf 794705)) (lf 3482023)) (node (node (lf 2080595983) (lf 7527055302971760164908) (lf 2080595983) (lf 2080595983)) (node (lf 125908377215173) (lf 1022431474152505358) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056363) (lf 990876590349172756) (lf 2056363) (lf 2056363)) (lf 94564442800133))) (node (node (node (lf 1597603) (lf 117656804655190) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 95665968119854) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 124807320944696) (lf 62128917192783) (lf 62128917192783)) (node (lf 14020088513050675347516) (lf 7969840201240773361690) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 95117487743115) (lf 102258474139676) (lf 95117487743115) (lf 95117487743115)) (node (lf 8781442908838841073806) (lf 981886981804605498) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12691760790363645214744) (lf 7231790286609372577804) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3227961) (lf 7674701321951836094524) (lf 3227961) (lf 3227961))) (node (node (lf 118208171548823) (lf 783713203023888414) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723570860061) (lf 1026940569324912730) (lf 68723570860061) (lf 68723570860061)) (node (lf 1062977070778040484) (lf 6124994650483552600078) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3539325)) (node (node (lf 105014031999119) (lf 837764095133827116) (lf 105014031999119) (lf 105014031999119)) (node (lf 1035945575462789254) (lf 1022401787874983958) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 130307430383788) (lf 7674638249566820237332) (lf 130307430383788) (lf 130307430383788)) (lf 918829990421299246))) (node (node (node (lf 1171591) (lf 8926511200) (lf 1171591) (lf 1171591)) (node (lf 24741897609229) (lf 119852807864374) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698586323) (lf 1044959920737026108) (lf 14698586323) (lf 14698586323)) (node (lf 3260685) (lf 7969876235535350530084) (lf 3260685) (lf 3260685))) (node (node (lf 711647915559436422) (lf 102263037575196) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 797232803100295312) (lf 963882478899740748) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1126020867820241050) (lf 7674539165976971395084) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3293509) (lf 7674737355146901635140) (lf 3293509) (lf 3293509))) (node (node (lf 10268893333) (lf 918821191845249054) (lf 10268893333) (lf 10268893333)) (node (lf 69823216672799) (lf 126452293828710) (lf 69823216672799) (lf 69823216672799)) (node (lf 57731273498697) (lf 7969687072256372719630) (lf 57731273498697) (lf 57731273498697)) (lf 112155286536199)) (node (node (lf 1297089471120080912) (lf 963864886713696300) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 15638012103) (lf 1022413882771505178) (lf 15638012103) (lf 15638012103)) (node (lf 13577312605488510992464) (lf 8560145015501272629268) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 8926396470))) (node (node (node (lf 1384581) (lf 9060728944) (lf 1384581) (lf 1384581)) (node (lf 130304007577741) (lf 119855223881782) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510330785941) (lf 1044959921273897028) (lf 121510330785941) (lf 121510330785941)) (node (lf 3162395) (lf 7674701309857208188966) (lf 3162395) (lf 3162395))) (node (node (lf 11879456911) (lf 116555749425180) (lf 11879456911) (lf 11879456911)) (node (lf 11946721428) (lf 119855089664078) (lf 11946721428) (lf 11946721428)) (node (lf 8523620431) (lf 846753699786588172) (lf 8523620431) (lf 8523620431)) (lf 3514795)) (node (node (lf 837756402512576650) (lf 963857190132301854) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13356277955) (lf 1022424876948422668) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 8560226076996030562318) (lf 909355) (lf 909355)) (lf 9060728860)) (node (node (lf 15369347237) (lf 918829986595913774) (lf 15369347237) (lf 15369347237)) (node (lf 14698504331) (lf 1022424878559035428) (lf 14698504331) (lf 14698504331)) (node (lf 2056419) (lf 7674593214670058078230) (lf 2056419) (lf 2056419)) (lf 1026922978548154426)))) (node (node (node (node (lf 286739) (lf 8926396494) (lf 286739) (lf 286739)) (node (lf 3825541157) (lf 8043735274921919152174) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132620) (lf 1022421580829409328) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023641) (lf 8560226081394077073430) (lf 2023641) (lf 2023641))) (node (node (lf 11476787339) (lf 94566456066076) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 102262098214970) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 6493893502061884063756) (lf 118211661586583) (lf 118211661586583)) (node (lf 3457327) (lf 855787287454646328) (lf 3457327) (lf 3457327))) (node (node (lf 10182728842672787832836) (lf 125352782102556) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 105016045559963) (lf 981902374967394390) (lf 105016045559963) (lf 105016045559963)) (node (lf 1876195) (lf 990906276626694156) (lf 1876195) (lf 1876195)) (lf 3424627)) (node (node (lf 4228112407) (lf 783720899605282860) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 1022401787740766228) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584194661) (lf 7010501419716539875348) (lf 7584194661) (lf 7584194661)) (lf 1035922481221517356))) (node (node (node (lf 172037) (lf 117656670683222) (lf 172037) (lf 172037)) (node (lf 11745468587) (lf 1035923580263383086) (lf 11745468587) (lf 11745468587)) (node (lf 101553901350691461164236816) (lf 138002668585016) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3416479) (lf 990896381961420826) (lf 3416479) (lf 3416479))) (node (node (lf 774698310208405636) (lf 119852807667740) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1450033) (lf 102262903668794) (lf 1450033) (lf 1450033)) (node (lf 119311441764505) (lf 8559955859918876213260) (lf 119311441764505) (lf 119311441764505)) (node (lf 3359035) (lf 7969876248729490063420) (lf 3359035) (lf 3359035))) (node (node (lf 963853893275631750) (lf 837756396002263070) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107373) (lf 125352647884896) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798918) (lf 7010438366023221690382) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3441023)) (node (node (lf 104464276209806) (lf 837764097147093036) (lf 104464276209806) (lf 104464276209806)) (node (lf 5436416071) (lf 1022420479572934678) (lf 5436416071) (lf 5436416071)) (node (lf 7584211023) (lf 936830091722686484) (lf 7584211023) (lf 7584211023)) (lf 95666438012974))) (node (node (node (lf 139271) (lf 1035953267547095140) (lf 139271) (lf 139271)) (node (lf 90673421238059478307651620) (lf 8322138166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134467) (lf 1130517868430622782) (lf 14430134467) (lf 14430134467)) (node (lf 3244303) (lf 1044956070835716132) (lf 3244303) (lf 3244303))) (node (node (lf 1187857) (lf 112157702848540) (lf 1187857) (lf 1187857)) (node (lf 3959840787) (lf 112158642536524) (lf 3959840787) (lf 3959840787)) (node (lf 121510733455565) (lf 7674584201973245181964) (lf 121510733455565) (lf 121510733455565)) (node (lf 3457357) (lf 8560226106682844512324) (lf 3457357) (lf 3457357))) (node (node (lf 1269787) (lf 963857187447881758) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 1022395190134030348) (lf 12819325087) (lf 12819325087)) (node (lf 13282128667113555558440) (lf 7674638246268285353998) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 6442680327)) (node (node (lf 12013854883) (lf 1026915279752134700) (lf 12013854883) (lf 12013854883)) (node (lf 14564335817) (lf 1022424877887946778) (lf 14564335817) (lf 14564335817)) (node (lf 974965) (lf 7969930269934786052116) (lf 974965) (lf 974965)) (lf 8456159237))) (node (node (node (lf 1646737) (lf 837756396002066460) (lf 1646737) (lf 1646737)) (node (lf 6936768500368374268044) (lf 8456503350) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510330671253) (lf 124809335324742) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244321) (lf 846773490995888176) (lf 3244321) (lf 3244321))) (node (node (lf 14027202705) (lf 1026938369496236060) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930775) (lf 8456503374) (lf 34638441930775) (lf 34638441930775)) (node (lf 8523571287) (lf 120955674755084) (lf 8523571287) (lf 8523571287)) (lf 3408231)) (node (node (lf 981886983751221386) (lf 1026907583170740254) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1613893) (lf 124809334849548) (lf 1613893) (lf 1613893)) (node (lf 1958125) (lf 6936651393026784149524) (lf 1958125) (lf 1958125)) (lf 86870479077406)) (node (node (lf 88858040197222780681601030) (lf 95665967775790) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12248998395249496195084) (lf 124809335046180) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859763) (lf 6936768487716607623190) (lf 1859763) (lf 1859763)) (lf 102263037575173)))) (node (node (node (node (lf 1335429) (lf 116557158809684) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 963865986225324078) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 1022431476434206768) (lf 44535523106831) (lf 44535523106831)) (node (lf 1040507) (lf 6936768489915630878746) (lf 1040507) (lf 1040507))) (node (node (lf 7453250302387237781643) (lf 95662746484764) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 954865382027067450) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108004270019068054) (lf 990869992742436876) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3244337) (lf 936853181466918968) (lf 3244337) (lf 3244337))) (node (node (lf 10268876947) (lf 8456732700) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150620029098) (lf 117656066457686) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 57731139018789) (lf 5534689832924518449166) (lf 57731139018789) (lf 57731139018789)) (lf 3187075)) (node (node (lf 516127) (lf 837764092583657516) (lf 516127) (lf 516127)) (node (lf 56630687948871) (lf 1022420479438716948) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501029) (lf 747678905762365460) (lf 8389501029) (lf 8389501029)) (lf 94566926483500))) (node (node (node (lf 1220741) (lf 119855089664005) (lf 1220741) (lf 1220741)) (node (lf 11745452195) (lf 102259816349750) (lf 11745452195) (lf 11745452195)) (node (lf 14027423888) (lf 127558583386168) (lf 14027423888) (lf 14027423888)) (node (lf 3211529) (lf 990910675612794906) (lf 3211529) (lf 3211529))) (node (node (lf 81604190059559036492267526) (lf 8456159260) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11216124826914795094032) (lf 102262903799866) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564368537) (lf 7674521151578461880332) (lf 14564368537) (lf 14564368537)) (node (lf 3522875) (lf 990910677894496316) (lf 3522875) (lf 3522875))) (node (node (lf 204823) (lf 86869740535838) (lf 204823) (lf 204823)) (node (lf 34638576148527) (lf 126452293746784) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407277777063) (lf 7969669057857863204878) (lf 131407277777063) (lf 131407277777063)) (lf 86870344319004)) (node (node (lf 6509813777) (lf 94566456344620) (lf 6509813777) (lf 6509813777)) (node (lf 5973286981) (lf 1022431474689376278) (lf 5973286981) (lf 5973286981)) (node (lf 7449927727) (lf 7010609506107596963860) (lf 7449927727) (lf 7449927727)) (lf 95666572345390))) (node (node (node (lf 598041) (lf 126451354222597) (lf 598041) (lf 598041)) (node (lf 97318390292645) (lf 116555749425206) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 138003474792510) (lf 1744981) (lf 1744981)) (node (lf 3293461) (lf 846767993437749286) (lf 3293461) (lf 3293461))) (node (node (lf 5435957263) (lf 119852807864348) (lf 5435957263) (lf 5435957263)) (node (lf 12550824099) (lf 116556688949326) (lf 12550824099) (lf 12550824099)) (node (lf 14832795852) (lf 7969741114352389636108) (lf 14832795852) (lf 14832795852)) (node (lf 3424597) (lf 1044956073788506192) (lf 3424597) (lf 3424597))) (node (node (lf 85232590831888008332066826) (lf 86869740732446) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819341489) (lf 1022399588180606988) (lf 12819341489) (lf 12819341489)) (node (lf 15638241481) (lf 7674692289463813898254) (lf 15638241481) (lf 15638241481)) (lf 125353386082332)) (node (node (lf 10773348921001831055364) (lf 1026915280557473836) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302231115) (lf 124809334964250) (lf 5302231115) (lf 5302231115)) (node (lf 974947) (lf 6493947550754970746902) (lf 974947) (lf 974947)) (lf 918836583665713157))) (node (node (node (lf 7379454317793767374980) (lf 86869874556956) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 8322416694) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990909030104334484) (lf 120960238510160) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3227941) (lf 120958090674224) (lf 3227941) (lf 3227941))) (node (node (lf 1812111379) (lf 117656200593436) (lf 1812111379) (lf 1812111379)) (node (lf 1405154423445192728) (lf 8456634446) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8523571231) (lf 7969840193544191967244) (lf 8523571231) (lf 8523571231)) (lf 3309929)) (node (node (lf 4093878299) (lf 8486529181489698734110) (lf 4093878299) (lf 4093878299)) (node (lf 97926090784102505085681668) (lf 1022401787338113038) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941675) (lf 6051225691885624573972) (lf 1941675) (lf 1941675)) (lf 86870479323166)) (node (node (lf 127005338427555) (lf 8043618181331607306286) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724082829) (lf 1022420480646676518) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389566549) (lf 936831191234314262) (lf 8389566549) (lf 8389566549)) (lf 1035940071326973957)))) (node (node (node (node (lf 1335435) (lf 116557158940756) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 981880384734838830) (lf 11879653541) (lf 11879653541)) (node (lf 1712209) (lf 138003474677808) (lf 1712209) (lf 1712209)) (node (lf 1711436586065756268) (lf 855768595756941338) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 80999653353768227677749252) (lf 95663954444316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015105872015) (lf 963872582355566650) (lf 105015105872015) (lf 105015105872015)) (node (lf 53332287348821) (lf 6493920523659648335884) (lf 53332287348821) (lf 53332287348821)) (node (lf 3424567) (lf 972891874627551288) (lf 3424567) (lf 3424567))) (node (node (lf 1237015) (lf 774706005648179230) (lf 1237015) (lf 1237015)) (node (lf 9224227823600260169882) (lf 119854284406874) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132933) (lf 7674512145478718750734) (lf 130307766132933) (lf 130307766132933)) (lf 3416479)) (node (node (lf 4228112407) (lf 94566321930284) (lf 4228112407) (lf 4228112407)) (node (lf 127008023044291) (lf 1130517865612050452) (lf 127008023044291) (lf 127008023044291)) (node (lf 7315497005) (lf 792714902036152340) (lf 7315497005) (lf 7315497005)) (lf 95661135872007))) (node (node (node (lf 122887) (lf 8926396512) (lf 122887) (lf 122887)) (node (lf 6862972516324592599178) (lf 102262903357494) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839167571) (lf 1130517868296405052) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 990888686051000356) (lf 3326217) (lf 3326217))) (node (node (lf 87420906365067) (lf 981886979388424220) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879702697) (lf 112158642389068) (lf 11879702697) (lf 11879702697)) (node (lf 121510733439179) (lf 6493947545257412608012) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 7969930293024530235454) (lf 3547567) (lf 3547567))) (node (node (lf 3825410069) (lf 837756400431480862) (lf 3825410069) (lf 3825410069)) (node (lf 69823216705583) (lf 1035953266943115364) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076843046387410583718) (lf 6493947546356924235790) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3624108037)) (node (node (lf 10625756948515482959888) (lf 954857686519414828) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 7047159881) (lf 138003474464790) (lf 7047159881) (lf 7047159881)) (node (lf 16040911023) (lf 7305766418486741418004) (lf 16040911023) (lf 16040911023)) (lf 8926117942))) (node (node (node (lf 1384583) (lf 8322416645) (lf 1384583) (lf 1384583)) (node (lf 103915728511141) (lf 117656200593462) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308434414017740820) (lf 1130517868833275972) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227927) (lf 7010609516003201613862) (lf 3227927) (lf 3227927))) (node (node (lf 401425) (lf 8322138140) (lf 401425) (lf 401425)) (node (lf 12013838485) (lf 117656066375758) (lf 12013838485) (lf 12013838485)) (node (lf 6510305311) (lf 7231916387398939181068) (lf 6510305311) (lf 6510305311)) (lf 3293529)) (node (node (lf 120407194820747) (lf 954849989938020382) (lf 120407194820747) (lf 120407194820747)) (node (lf 12752224432) (lf 1022413881831981068) (lf 12752224432) (lf 12752224432)) (node (lf 893027) (lf 990896381156114446) (lf 893027) (lf 893027)) (lf 8321728517)) (node (node (lf 15369281699) (lf 94566322405420) (lf 15369281699) (lf 15369281699)) (node (lf 13758980291) (lf 1022413883442593828) (lf 13758980291) (lf 13758980291)) (node (lf 2056439) (lf 990876590483390486) (lf 2056439) (lf 2056439)) (lf 954865384510095418))) (node (node (node (lf 2885787659) (lf 94563234840604) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994343) (lf 7896125300132025040954) (lf 34637904994343) (lf 34637904994343)) (node (lf 5973401623) (lf 1130531063778312272) (lf 5973401623) (lf 5973401623)) (node (lf 3227943) (lf 7969840213335401267248) (lf 3227943) (lf 3227943))) (node (node (lf 12013707411) (lf 119855089664028) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 981901275455766612) (lf 1531963) (lf 1531963)) (node (lf 8523472927) (lf 7674701295563557027852) (lf 8523472927) (lf 8523472927)) (lf 3375473)) (node (node (lf 4093878285) (lf 86869875228702) (lf 4093878285) (lf 4093878285)) (node (lf 125907840311491) (lf 124804099670030) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958059) (lf 6936669407425293664276) (lf 1958059) (lf 1958059)) (lf 837764092583575557)) (node (node (lf 1035923583082487942) (lf 837765196524503086) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960662733) (lf 1022425978204897318) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523800631) (lf 7674692293861860409366) (lf 8523800631) (lf 8523800631)) (lf 112159246762060))))))
set_option maxRecDepth 524288 in
private def p23983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3e1a7b4c0471ed13c8e10c8f229e4b012c79240af81d602ba37cc50f0df13c760268f1c9eaf01247ab4f438c363d0a78dc61b1e353c6630e8f189e2b086478a4f0b843a3c2a7e2c0871e0907e602581f883fb012c0fe4201809608021d2c04d07490ea602683a8874701341d143a1809a0e821d3c04d074d07fe02581fe83d300e40f444c98c361322263c61b098d0c7e30e831e899b186c26644c58c361312265c61b099502ce01a80b2816300d405841d18a2a07421b6c51306d9047601b811c8193011c06440cd808e03322a0c5110a8104b6024812c825f01240974133809204ca098c0490261032e02380ca818b011c06240c7808e031a05ac035016904ae024812a8a4f143c29345298a1e14a229fc5110a7d14f6288853c8a77144429d438d80760e321c5c03b07150e4601d8390871f00ec1c7439380760e4a18bc61d062d0c6630e83188637187418d431d8c3a0c72295c50f0a553eee0238fba9dbb186c76e4f678c363d9a0fdc04b03f518ae31580109f87031404780910b153f062c1823d047617cc228c44f08a200a27dfc5830b02025c7a24fbb81d23eea7dec36b07453eee04880c69f73011c02582a695bf3ee427384e315bd3ee657684f9162d2b9e7dc84e709ba2b9a7dccaed09e62c826e2cd0102f637127dbc3c507960db27dac17302f6332a7d9c4b309313ec622385f28c4f18543134faf867e0cdc3e84fad8efa1de419b87809f4f14342db86031f591e3e3c7877d0ef21e0428685b70c0607b41168fa69f5b07b429846298c2a18a2793c5f50b2e188630a86208d131c1c3444dc7806e00e477846238c2a188a314c6211e4e18a2369c7070da5340e6e3817b1a051abe0b9817b1985189e31386ae9f5700dc01c82e69f531864116833706093e9e2988f7906093e9634786b49f4708146044f939f2601627d0c29305320c7a7cfc0591f2602927cec4ad09251bb638386ec9f3716cc29746398e2618e402c46d58daa01627ccc5f50b2e142c17382e503a60c8428d86211f2f1bac38a87209f2b122c0d84f7d838a3df4254465b8e2e196a386c71f0e1a17727bdcf7b0cbd194e38c86529f27190c31b4f918cde071a7c7c0f502453e267c48f8d9f1a136426d84dd15c13e367c68aef09da2c627c6c4ef09e62b6a7c4c61b1f122c8c7c5cae309f22c2a7c4c61b15b22ba658784e115d12b6627184e715b13e1e0a4812a9f0b2cf47c1cb2109de2c5a7c0c34513fd3dc651f8f7114f51a7e38a869e8e1f1c5438785dc8db71c4c36d4f7f8cd6192e38b864a9efb1b6c7bdc7130cdd3de637986b49eef0cdc53d46438e32190a7bac2f11e413dce19d8f71867e27b256ec4ef09e62b7234ec6b10d392156255863b80b218ec36e46d58c721c4c36a46778e2619da429c85310aa01da0b6c0e900ed05ae0b6801d02d53dbe115832506113db607780768d6f1afc35b46f38e0e1bca798c61906763cc2394c61905960ce418246298e521abc2ecc6170c5217641824f6b9df21c6a7b4c0e7018d3d9e2c085ed09953d961cb852e9ec7167c04e8ef69ec30ca47554f5f879a01da76ec3e1088e133c2654edb8c3a3b6c18e8edd05ae0b647a646678e2e199a7aec6711eb718ec02c4edb8c3a162411d823d1db53d2e33786a78e261a9a36fc6df0d571b9435546fb82ea09422b6c6fb0ad91c7630e85f105ae0b647a584cc8c5f18bc38e4f598712102277ac61d02ca0f9c77a861d047a059418e4f1f80b23c7c17e4f57820604ca7aac449089600a224dc61d02c23d0a24ac49b0bc612527a9c5bb0c2e17fc1a286288c3f185c30f86911ea3185c2fd85b30c5114ce28685328df3087410c852683f7144428a81fa8c6718cc37c856c9e9f15b438d872b0df11b4636886e70d153d361f38f4b87ca00a27a4c3e307be00a27a3c02502d11bc6378872e9e8b144c28a80289e8711342664f418e461b3e38386ce9e7f165421183d7013a0fc279ec5c91e771c7438f87009e733b7c37f4f378b5a3cd630b86288d233c9c39446318c621a42378c7150de13cce11482b105153cc616583049e5f08b4165830c9e5b1644795c6150c3d3ca620f85c69e4f1cac38d468f8e0e1a3a792c1f90b7e07f2791c04b03f216fc7804f2185f6016478fc6a90c771bf431d4f1d86ce0e8a14ac04b04360a540fc40af806a09940574f1b889a131a080c0d9037903fe08080ff0be53c6616883169e2f17942f884929e1714e41e38f0a9e2b072c0f44f11809a3c42789c5a10ab53c461b583a09e17012c7854f0f84260bda786c22f0b4a0f842c54f0b83fa009c1d24f09878610e2783c04d078e01da782c2691e050c3e18781669e0700d405746758e3219d2780c2190096072c0fe46278c661c6c3134eff87a201da359c6b30c4e1c6c31986af0e160c142b485dc8d67157c2b185dd060a1c3c38a86b29de705841a78ef29dfb01ac25c4efb82b6057c0144ef98e561aba578caf1168d10de30b82cb0bfe0c347718628886310c403784369def10841eb83f09deb17c42664ed99db21332779c61d04660cbc18d4ef185a20ba2777c1ad053206aa292c50f0a493bb630d83e109953bae30b834102a20c8c11583089dd30dfc0144ee783ce3b9628783890a553b8e39686b18e3e1ac2578c4e715e13b86165830a9dbf1cac3944edd899617c418e4edb89963b6622984550051) (q (ReplayFast.packedGroup 6 0x3ffc26e898705a2427418a87ab13223f2c4c647ab8b4a079c0f087ab14363f6403b82c3015a09ca84ec31d046642727ffcfff13223f2c26e898c94070c8484f8895140613744354a038b5a280c3988f350bfe2242501c2d105c60b9439e8dc70c3a16442d686e514063fe445050a18bc6184a501c1190a1e0e247cf85a103be150c3068f490b8e17cc20f84670811261e50181e7130d427e2c88b330c4a3cac2fa8a1105a222644c4c32106523f3c4c4486b85a20cd41908319113a058443583471121426684c8892940f138c44d489389c6139c503487991260c9443c509d930e3b744c6509b871211da80fc5a3203d3f0630e8fc0a133164459984ad0c12189479585f51422143c84c84dd141d426630d844d0be60b4444c832713e92cce2fb8f2a95e32bc459946a19f4e07b437a86a105e9425e2aa8fdd0a81425606981870379424e0979091820e04142f9508f846e07dc2df82a4a11b059c80980c4822703d4089508b8ade15f42064413882615d42055089880e0fe42c5508785ae08ec18e5085821e0bdc841c6ab0cad19661d68363022219641bb41f18a5a07c20dfc0e10cde06fc0c185daa10314d41d1507f81b200b402080f50c6a194c82fc17b02211e8e07b817302211b2e1e3905e8ccb1b2c332479f8f6a1e8c19d879ea0fb03bc21d507b880210ea83cc0ed087140c6090800f03dd3ec61f08fb08d7b169481846598d7a196283bc07520eb01b421c507382063e1a838c46b20df03fc08e504f8b22413a836c3b30c7141ae1078031008204e47ad506981da0ff42195067821217ca832c0f50221418e10c81f8a0c311b408e505f8a720e8a82ec0fd0239416e04380b08c9b190c326505980d610e282bc10f0cba048a05dc07b01754156235811ca0a7249c49284e71259176e04280e5018d176676f8ef90bb1175e2eb85db20a33cd4771cee30609413e79e8f2a9ebf00ec7af4b55805e00b45aa4a1389ba284a759c5071d6541362ae8f348e0b3e5c28c46f18bf63d443788704a09717942f884969dc30f04770504983920752823c26103d1187e2fa861ea08b0ca4821c59d0c491a46348862488bb10fc22e465d8ca61972820c08702d140fe194903d8bee3f32323c6470ca940ee7ad86dd094d40e62cd862495072a3c2108a829fff0cbc7ff50378bee188a81ac563061540ce11782a8a06308bc2c549b18b3626c2817c5970b3a275a7e0c2d11f823c62816c3110be540ae34b90298d4e0bf2813cfc10639409630585f29597166c5655023810a00a2809c34d202540860a3812aa03f079c29349b18b3a26c280ec6f11f4d406e28686030e1d406611e831aa02f100c2c5501583ce14aa809c2391fd118f631e871a9ebb3d740de50118b1209ca807c2cb060d40360a48130a0170df4238500980d610ea803c151060d400e16882e4926b24d48018a6aa00b079c2d1852aa00713a452650018b420e3a184c22b06113ffe11983169ffb0b442f94ffb8b2e3fe62fa8f2a9fef023c0664ff584663fa27f9c0891e053fc60ed82708a7f181c29f4fe9865a3c627eac34d1fa914fe2a8853e8df31cb43178f2a8a7f14ec29f856f0b7e1be47f481f89fdf111c2384fed8d2218827f5c5bf0a753fa60e585269fcf0d9c1d04fe58c423f8e7b583069fc311142384fdf843a07e27eec1cf03f13f6e2fb8fa080b30ddc35e80589fb3111c1c184cf08e10e162d083850a493f5e04680c48d371a6c31b4fd584720c5a7e9c08d01993f4606f86370d360ada7e7c1e705c53f362ce86209f97111c267838908e13f2632d862c9eb316847ac4fc7811a3da27e1c10302cd3ece16082bf00ed3ec62678fad888e13127d0c59b1e553e7e2d083890a493e6e07480ca9f33084c7904f8f8446156a161c2c5058601da7b7c10302553d9622684c49e6708b41864f2f81ce032a770c36707493b660a08f208f1f3eb43c7472b805a3e7a38fc6151f311ace30a86b28e33011c7e147178c363b6238ac6011ec910de19d84368e27186c7d847118c3a3e82385c17d0d5d1c1e0208f8e8e0b14347cd46fd8c123eca37bc6191edd1bae2d88f328dd30cdc797430f810e0c3a184c619061114662858518821f00bc087452f8a1a14ba0ebc03103ad075601881d486f300cc1bc437780660dda1bdc03306f5028e01680a2813f00b404f40a1805a0282052c02d01490496020812482470104091412180820482089c02f022502de01f80b6817700fc05d40b9807e02e205ec03f017907c602181f083df010c0f74115805e0452088c02f02211b9e30c8ee0873701141cd4399808a0e62298c50d0a611b1638f86e88c7b1cac31e46c38dfa1b12340c6fd0d0119e637e86788c8f1bf432346998dfa1a6235fc7130d8519fe389867e8cbf1c4c32f46a18d7e1a82346c6bf0d1919a637386688adb1c1c2b646e58e0e1c1236bc7150dad1b2638a86ea8d7b1af436446e18d7a1b82365c6bd0d951b8e37286f68d371b9434d46838dca1a0a008c71900211b0638c86c08d731c6435c462b8e2e18aa35dc7170dc519ee38b86ba8c7f1c5c33d45dd8e22177231ec70b0bb9016631f80588c6f18f402c46358c6e0162316c63500b100463168010860b1864182430d8c320c32183c619060d0c2e30c830a8c4b1854312451b8a16146a28ec50b0a393ef60268fbc9f6f144c7db4f878092) (ReplayFast.packedGroup 6 0xf5c1f651739e76172a8b8c5130a2217b42f0849305570f0c1d142a3855615fc151516f845e0aec8558272a2db1cb4358900ea2d70b4419682e4a2b7456c2045169864a23028b3d001081d102e205840f0b42124228ec7230dda14728b2c5130a1e0e3a8b1c5e505c945860438f02a2bf08b421b515d95be2cf28adc5a51e06104a873c0f521cd419609a9064a2b3198c09050678216419a8abc07b22ad3b962d08ee4a2af034405051558b42149a12dc25b0b15454e0e481eea2a3006c00a814b079e01da8a7c3c500ed4476041911ca25304dc89450eb81da43aa8a6c0e9018d09de08786570d560bf2137c26f0aee09da8a5c665073514e629c81fc9ef743347bd81c4a2930f341c75147878e0e928a2c3cb0971450e06e83eb0141450603e80a0a27f04e410b913d8242443617d86638d56198a873c135221a439a89dc3c50741071e33681c6a273040c0975137810a0394058513581f6069c096513384423c1a898c0fb025d44be22384c6a25b03f482a506d808a41b2895c015003601da894c041030a3d72893c04506c60162892c3d10875448e0c890cc8f4704f43d140898112022c2c54111805e071c336866f0ca618e40018110a24312ac36fc6df05f9447e290838ca23b105c05c50f7805e43da830c0fd20c1446e0728f02a2330f3c21d429385260a6c2c551178902048a12ac0f7021d028e12480a2849b09342b182549f7b0f1c29c8fbca22b010c7905113841e0bbc17b50558296415277ec06f1df9444610281c903ad443e22284ad08e9443632e8110a14f037c8534fe7811e0a4c0644eff87823f9a64cc0ef1dfd1c2e3858c9902ee328a87ad0f502fe05dc5ac510b89022f02362c51b0d8a1bba884cb6b0a122db2883c14105f131466288509189942ce476890511b20e5c8595105811a3d1285fd0bf1205440e5ea850917a14406623817717b542ce4858903120a42fc3784f75a1c642ca5d8cc5916ca309c5fd8bb1042e00b406c81411ee943fe0698b86a1fb11ac87640a587d6037405250e9826a439e07a812098fb439c63383b518f93e8e8748fa317e143ee00781d4a1f3050c09e8ba0a1ef3d6c32a8110a1eb2f2c0ba8b62a1e7160c2f78273216a0b92878c0d921df01f404f50ed828e03ec08e50eb880202c2874c21104162f72873c3bd077231725cbcb9702fa05dc5c74b97972e05cc5e550e581b203845b550dfa1be2d8c0bd8b96a1bf05f486f50e38032016c05850e1810a032286fc17f16a5437686e8c21040e302286ec21504162fca86dc5070a0a31ca86ccba10a122e7286bc173179d435663c90d38b8a3072868c64b016d433e6168c2907d62d82866c1370245432e0228041176943262f085ed0a22144c1d18498a18f31e42848c80a18b143c2898469071d430e1fd83c9071942d601b90b4a0d30f2483450c196de05ec5d150bf920a1514483507b81da41ea853c639214d10ce0768432a17b13e44a950bb82be056c7a250b989fe2b6a85bc5e10bda0124026849d104e13e4405507f827a082c83f4f8b9f1a3e2a85ac0fd2167021c7a250358e461c6c3728ef9206a171a858c3d1215f03bc21c50ad89de137454e4a9b9536138c551463b8c76128a855c56f0aee0aa2854c5a30a4912461b3838e891f123c24885f2a14f19bc0e250a581f6051c09750a381d63c0a11dc2d704760c5a84fc5a106fe14aa84ec5a504e942660b29018a02b03ac077840c8367012402381b29fff058438e81611ff20c7a38ec5f10e393fe62c4823b047a1c5a7ecc5ff1e693e461f084c49dcf11d420284729b8f11142f947158a1a1c5244bc8971149286e39186e50b8d1c7626683e70e3928462268492940f076c43c489f8c723e4244bc897113d280e24d81610b120c7a4fdc16106311cce35b87331e6927de1f08f4293eb036c15a809f0d2b190c34a498d85aa03fc174498b9e6a159c18249898c1614ea494c5510c2522862d685930852171a44ec543055e172244bc4e7112d22661388275058a02c218ac5a51dcd07662c88ff9062a07643d2832713f122562f282e28f4b164431243158b220c543d2487985a20b8a3d2c1d90b221894194898f05a21e92435c1e70b4609c23d2c2e303ce288239dc6c50e010e1e76f8f3483b3164459981d91f4218942fa8387142222645998989130e0b444fa438783b23e842e784dd0b22189419085f50852426439d8987065221ac3d087a513f626140f385a305d60e1c295486b86520c8416882e310d6286c4c88ef309d624a2435c2d10652143c0f3898d0e261824271898a8e771cec2c885ad10d63cd439886e50b8e150c3098609140d1cee190873b114221e40f385a30a5611bc175473b86421cf439d889d114221e422385a303ce405423983878a4e0e041c3811b023215647af82e305860b4c4f880a7005107662c881d9062b0c8431241d9862a164459981d913ea261c44c47098d1a1c223d5c5a10812104429280ed0ab2155c03b41d9862a42642c884dd112a07644c38f2b13ee17d47e589fa83b31cf439d889d0f563f6426784471dba3c9c238847310f20df407e85a502360b0c4f880ad015601dc01481d905a60b8a4f8c27704e6076c11a8028912b27c444a8987864e189218ac591062a18923d5c8a11f96227218ad09f213216441908a0306523cac2fa8dc705a20b94171811b130e))) (q (ReplayFast.packedGroup 6 0x8bc138524d86a20a92798c5b915e9098e115826288830b2c19d855d0c423cc422042638b5a1cca12bc25704c6162a925c1ab035a0d448704fcfa2ee3f3a8afc5bb22bd49262c382a8a47713e4547460b889a186c30590252476124a91bc06b246d491e26b84c4888315747f6438788820e1a798c71b0ace3be479850258a2240924c4c5bf1311491621188d89e5718bc7fd472985960c32386c1050265159631383048abf0c9439443878e1a157c2b283871e55449e2d69126a48701ac16352418a1618f47fd4f61868a3d8291fc2bb245148f627988d8a4770b4c7a6839f1df540962269024a23f0c8c88f523984561cca91bc127242948d60118166a467108c545523189f22a2a0e1c4ff151507060e08051038548be0e98252a45b4244099519d889a13349168f1a846f08dc8ce4f798d263de47d3522d87c2135a915c5ad0df140f6116903ca44f489c3495229845e21aa826d1db1f4d280e839849c8e3b058438e8a028e1b1854386870f0e5a1c848265227829e1332828c33f0b7608b48285225830e3d726aac1951aa940f62de83d70c651bde19286f72079488e2bf8272a09b4134795522186fe0db28c2d135230a131290fc71b1dbe3be44c5521d8b6614ca90dc4ef12c948661938622a42f0c9481e52138b1e15b2905c0c1054547c62878f1505c52b365668aed08462ce2059c0b3233e022c265519782c23c6a85ec8cd06ea240a394c22b0e511bde7b586f6a1730b6c2f94d4d889a186c24b81a324163d0a339c039006e0ba2315c147232d0b3e6f8818d1a990b3616782cd0c5619cc0ea4b0b89fa2c2a2b4c6170ad12b8e57184fd21792b8e85c89648bbb16ec9094387870e1c6a2ebcffb120515a62b485dd0e1e1adc397898a8ad315a42eb44f5a3e213d427f84f715c513d659184f515dd48560d881ad011a0322909c5b9141547c64ba896909e6254a7e4d17923e1048e7e48122a42345e48f0439387960e4a907c03b007214aa906c3e1081d482e7a692098b0217ca359c2cb0bee1aca7a6c2d31e99481e8bb85f2a40b407c48746b3887e1aca8cec1f72339480e2d0840ca403145c1bc431b82c20c6a324c6ab0c9147fe4ed854513b914ee303853aa3fb179430951fb87ae15b2359c6050d6547e60e9824ea3ef012c02685408d0307bc3408660a3eb0b441988fce88bf00bc019845ea3e7108c1f651f1a0ce059a8f7c3e707ca45dc01491ed83b60b8a8f5c0c101e116d628685b50ad947a622685f2a3cf053c18551df8b5e477a8f2c08702dd478e1f58dd0a3c3419c0b751df8846171a8eec11f0939476e2a1901e83a30b4c0e8438b87960e2a0e8c23103a1102e20983c10815476601c803504dd37ce010802502cd2b462c9858f15a105c601281709aa335440c68df28b3f02742cf8250a3af0f5c1f951d59b7605ec67c51d38322065469651d183c20baa8e7c191032a34aa8e6c23305a20cc418e51cb832a34a28e4c23906353fe67fc871d0639471e3048496a38b38840ba8ceea38705f40bf8caea383022405851bf82fa05fc650473b8e7617228dec0eb016946ee1e5838ea37316c42e451b78c0e14f28dacd5b031a380a774c5a10a4a3ba42934f4780423d1a8d9c3531e3146c666d81751c2d14fe2a8853f235f149c29483c106ce16841c551ad9b5205cc70d51ab809a0e7c01451a981da45828d3c5451691469602480470361468e78b8f87093946867fc871d063d3ba60ef8ee8a33f021c0594ff184623fc28cec5bf054a227429e519b8a86172278cc2391e314666047831ca32f03ec09651958262051c17251938b2e17d428d4f4d8be20b547a684cc898f131c2648455230b0f9c014513588a60f9426241d183b60742394c6211ed61ca2843d135210d44f61e383a0a26b007c01181689133007c11888988d8b163c2a286c522691a3634687269fdb3fb479a51358a8a3e9a088c13d022144860a29120a04f187481346f98b221be2893c5912325444e1d69126a1e704e489e50ad8ae243ca842c13f2109425e2f290968e6717fc3995095826e444a54dd0ad153540860a090948d4303ec81046038c061a822ebc5650bad447e16591949fb316b47ec439987620e6288ec3bf2309095609f8254a22f035c88e40a381b6028a09dc13b222d3dd601a8f74a0bf04f482f41f1841607c2252c149094943c60a39134a0c3052c83050d1879a447a29cc21d0a7141261029048a10305d48785047878e420238ac5b50e2902ee06880baa05f087c82349b18b2226c2383c591205d1ba609a87068d27186437442b781aa0adc8688692a237021488d4fe781ce3f9a248c3c10921438607290e0a18b0f2c8624f2383963c8a78ec3c11e393c5601c8f148e670cec3998f30a32b08ac19d83048df31be47ec517785aa45da8c9cfed1fb146460bd8daaa31f079c80284052139455619388e48abb15742b19050946329dc55b833714611296246812e89430e2c8aa838e80af128402b84a4a31b03b405a518b87860e9a1ccc47d082a0e628c4c52503d1461e0a28638a257047400e912b03c23c0a8c2c14509551afe01986bf0c72001c1bb518381d645828c0c0e71fad45fe076840120b545f62b7857f04e145ee304849c9933088c64c5179812a024c2c5517785a600a28bac02703d1418e0e590628d3b0b2c17a869d06093ff630e8ffc87db) (q (ReplayFast.packedGroup 6 0x2a345a48317061a0e5c1ac831d122242b431849dd975e0bc45fb46318a2227741948c0d260a2d1a1cbc5831fd10c5e2c185ef06b60d7418b430d8a222d2405c8a8d0b063fa4288850f168217bc1ac924f0523074c17140b9a5662d1411682cb05fe144428a8279040216dc0f686031f4e30245fa8bfb0dde1bd41ad835906aa1ac43188bf317ee060c186829101be03e481080830cd6192c32d80b9219a0e5c81e8bfea5670b2c288850f16822d2495b92b324d14ade288832712213d2e2f782e2968b08b416582790a1e14445a28f4b03da2d042cb85f5256e4b7a7a5c2ff0a2214541008bf517f6085c1ad835906aa2fcc5fb818301be050419382fd1e9606f2985c33726132a340f68a00a60f4bcc4474b45968a2d2a982c2b122094c0e2878511145e28cc2a28a2aa60330845e38b5f02ea4b7a97fcb310a8a2cea97ec3b307623212861c50f0a26430a28ec5970bea14747fd52fb87720efc63052f98a22144c1d147d58faa21740f687b6a5bf4b7c48a4b458a1e14445a252f782b205747a252f5a5e6278c4478327135d4bce9798abb0652231a979c3250646245a5c7c17b02ea2e3a978c50f0a2a417a977c62f1e4d4bb6773838c96ef2e9c0c68b76a5d72f0c5e3824916b14ba66058be104922d825efc20f04262f7a973c36f08e930ae5fa852d18550ff61fe838ca5cb1444289848b0749469e23690d4968b469c5a252e3856228d2794c6e51e514b862d885ab145d4b7e2878511122215144875101864205f48808ba5225a321a96ec33303d12bce2d585af15e54b6e5ab8bb707d62eca869d0d3190d4b6610e81faa5af143c28891ff80de01b42ad503d8a22144c81e51058a1e14448ff50d5879645927dfc0fb1f7d097e287851504be417e10f81e88cf74354643434b84e607a217dcbef0a2e318a146c00920bd0a260819104836f050479082fb036e034c06f86a305120a3433d822d06953f061e784388ce719cc7e0416d879e05b296ac5a30aa2149a969c44d1f2145ee226917a898f44d477d84c6a26700e489949fb85a227ea949d29309c613bc58f5293962a468e26e8b0c91332d2c59c84e715e907762d181dd113106ce0d991a2a43b0124026849ca347468c90e897109ce255290ed1a309d613fc57551a392fe2cec41fc4e915ed1cbe2f291a283671cbc0c181b3069e4a4a0d9c72f02c248740d98fff101e139c41f521d869e1cba547cf5314d51cbe55c869f955a139c54742f58bf607b47a983450e621cbc379869f05ea4872968c4ad09ad281e7a2861b0be6114c5038028a5272ae44bf886710ca3ffa8a7c04d229d159e16892928ac3068c83943098b3a1582147c32306110a26147856705110a2e2db828aa59f0c94115833f259b16ec2ea52cb8b3a0ca431052c986761aca963c17b19e54b160628fd720314b0e1e183a49ed73dac90c52078c3616041f39206a413186c90484cc8ad310fc2fe8568a427142c9094f4f8a16165c7a78f269dc71c6c3124561845618a437343f581da44921f7c3f50ac20fba314c6b70e4e18922eac6292586175477152c39e6a173c31452c186763f624c5c5910c4115062ff898a86d7150429e836b22793e9634487230c490a2e19b8fa903da3e9414552bf844207a2674c17519d14af61f2836ca577021c014461f8b2e187a8f4c61b23d13afe75f8620a57306b404681b095d33e345744ebf9ed60c2a33bc5071d7d001610682b50d2e19dc31c800503a94ade1938564a56b3cec9384f2b9e561c02959cf6b1e4d4ac60e9924ea07b0f1c1d1423f8c3240f20e6c1cd047d3e5e2cb8f970a314abe0a98914a55b13844704a8789ce138c543492b867e24aa544c4e709ba2a22955c349068a21b24cfc323133d4aa62d28408924b2494809893a88bb127c22e52a784561b9a952c32508814776075905a85eb0bd41ca91dc8c4f0c9c19d862693f70cb44fd4f418b1e0dd47a08fdaa547142c19292590e463c9a950c5450e293d067a091f2a4df1514937529f8bfe110294ec34524552cce2c88b32a5370f842665299881a135a94bc045008648724fdc34f13f54a5687682eaa5270cb418c52918b5e16c4506528f811a3f0a946c3c5074947e60468166956b18243094aab9dca1a248fc4a8d95562ad42738a8ca063111425684968cff007c011816e8cbf197c33f9030a51701ec05b426584ca460a944c5f320ce13040b75287826204ac3049090a50b03ac209524fa3263e5e7cb8ffaa3e317bc8f852198bee4862900c3b9240140860bb9020a47f0ccc91f50258c36409290ec5fb24392b462c88ad0a22b00c488a500f8576493a313c627201d49ee90a80e7036116662cc927aa5070ce449652818666388a93fc22105d5157e2ce855e9f9f0ccc7e7504d8de6413293ec09d136d49ee1ba927988420fb293bc6e524e149d6372927111c149ce7b58fa8a00f0b2c19c9006a4e316bc21385c6a4df16ac2e3526d89b62382935c63105213ea61658fa8a0af03d482b5269845a0c12933c3670719499621385caa4c710a42c985caa4c316b42e346958d2a0ad292fc351018d3c3630d85110b7e3c3292ec33b2455496e15d835106bd227680f889d10d5494e23884730706494a8fdc59b23f5496630c822b0b2a15b27e7d18f03ce08d484f8fcea4af05fc6805255887a1332929c11b00ed49461b78476a49f) (ReplayFast.packedGroup 6 0x2f9c1868c1304262f2433746ef8cde1a9c370c13f041e0bf2364c065034204aa356c1a51fa50a4662e850f0a2a038c06b80dd18262e0c5b3902f05222f9c12090488c0311ec288851308fe120c630928d18b5157e021820b0c69151e2f7830d05cd14c61d592fb076612f69728c5a861b17bc12f82e4856f07240f7863f0d460bda148c08521450a1604280ae84f7034c06f8b7c836f06140c38b748173144428a8531040206dc05c83350b06143c7f48291056e0bbc1768bab097a2fcc13d8a2f0f6228ac3da8a35050a14c428885150402160c05c83351fd206dc15b82ed05de2eac1488049097a09ec42e8bf6850b084c2f782e117261c7c09f85470a8a3f4213dcbf3169a06dc05c83350bc217b42f7850f066e0d0c13d828505062aec559894116f606845e2920906be2a9c190830c897b074c0db80b90a1e144497884bd066e2aec5468ab3157217d436242b78a6214442c180b9066a3fa40db851504022fd498582b726060c5a15bc5110a6214541008bf50b0602e419a8fe9036e4c2c148850f257e0ccc39d8c228523160c05c83351fd2144428a8531040217bc7d581b70a1e0b8c17383330abe150c148860117ea4c2c10282f326121f545158995146a2eb419c859721da03ec0a3812f1e8a01e42568a2718620d7479582b725c214242e342b798164ba415b911b16fd180605c81b70abe150c14885ef05ce144428a853104020bbc176820f175643b407d8147025e11ec22b84ad180a051417e86ad0dc2015c2538509076e301c60090c317f9157e2f782e70b0602e419a8fe90a2214542988201036e17842af82ef05da2eac87680fb028e04bc25686128abf02e40db85110a2a080418b85e117ea4c2c1798a2f175a30ac07d8147025e122c309453181720cd42bc85830bde144428a82790a623ee415282a903fa3c044ee820305c60b9c1998c39223606dc05c85e12602157c96f86130d92180497546c9a20a2782300c17516c22dbc17790fd16ad157e1488bdb16e601f4124817513e914c605c833505760d742bc85830bde47c417192f105490c5e61b82ed18110a465f08bf105da27745ee41b794f206dc1ae851114ea0c5c4f785b70a1e29cc53d8597055e17bc2a285c90e061b241489192862f06dc2f782bb25e20d7417141b794f229ec0db851114ea1f3c3e9850f14e617842a28c371842084c29883170abe180452f8613095a037c76c91a714b20dcc6334531836e308405c83350af2160c1528c0904fe27ba18bc51114ea16ac2878a730a8a07ac78085311e961bbc19092ee836f29ec2a183170a1e29cc2fa85970af202e419a858313ba0a944f7854306423c9c39186ed0d1e1b948c985190a2229d42db89dd0a861f3c3e980b914f217242e3820d04fe0ed453781b717e9157e2878a730bde1c7a05cc511017229d42878a730bc229e42a2855f0c2631641ac8c47220222da2afc511017229d453c85ab0a1e29cc2a28a6f14f618442af8317862e3d2a2afc59706420d647938c511e521c8a18bc50f256229ca05cc31706ba02e20a8c5110a2a086c0fe40b9975e02e42bc85830a221454289815106a22d1461382a9181e2f2c0fe8f0100ea2f941d1803118960ecc0a080df000a090488d8bcc82a3160c2bc8baf062e2fec5d783171682404c19981510b0615e45d78fb90bde143c88d82e70d421edc5a488c7121e21dc44785f50abd2d260a883170642143c5c7894112f2248416585970bea2d225c7c18502ea2d5a5a0c5790b0614447808359054905465d7831720260ccc55d891713c6303488d8b41179a26040a892eb16b20b845c74bcd8a220d445a28c0f16ca3c041248be496830c5c5d78c0d175e160c2bc8fb90bde144461c8b4105cd1ede61c8bcd053e1eda61cc0370a2a144c04680fd005130362bc858317f70d641544b419e022d041524bcb8af2160c15289dd18b12ebe18b83330172265451a850f1456165c2fa831706420cb45008b8185962d26115856496830d6418b49dd8a221454318c21d03f90c5e05c863118722d042f78583063a308c4ee85111f560b8c17292f71e020c5a5a0cc2313ba17842bc85ed0b0617bc2888b41175e3eac17182e51e021a8407d81830346069c7a28bcb24122e045a480790282034c15380b71402287c32581530cd606f25e4c13f20512d262f7850f0a2a3eac17182e5205e3efa5a0cc230bde14441788bf71e020b8a4eec04900962772318c0b90bde0b8c318885d90ba2d045a483270646278a5a4cb49132a0ca451a4b498bde3f5497989ae968317bc5a088c71faa22925a3cbab178214b45da4b458af2160c9264b4190ba245c192888e90bb14442f782e31e02074c2bc85830ae212f413990ad063a1cec15382a5010a039492f47b7978a2e9c1788bc88e7728d45008327114912f62878511055e0aec5158a3514664c0c2cb92e1097918c62888f010af2160c287851500be011c3db81e905760a9a25ec73b23250c5e35089dc861b12f47a740b98172144428a82790402143c18681ed17f60d6c1ac831715662aec7a585f503a61b1455c431797ee2fcc2c185ef069e0c7418b863116ba092c0bf888e8c6317bc1728397a16a016c8b043178bde160c18e8bf70ae209cc18b817d17261a8485a8bab008e1ddc0c68b7a862f17bc2c1831d20061d9c85a430d817214442c185ef10ba)))) (q (q (ReplayFast.packedGroup 6 0x180428c8c1b16be2e2406c89dd180a0a049458183031a1f525afc39100060f242f6916508e6143c289838d07d2017c5b680d90dba190c336830d17aa2d7c589810096bf060c0c287d58d422eea300c5ed00060e441e4916508e6143c289838d07d2017c5b680d90dba190c251802d190a18045a28c051626157a36ec0a122ae01f45c4830d17a918061c8805f16da128c6428c6d01b200b4287851300060f241c683e90bda4594239803b00961b745c480e9061a2f5403e80a10c8a180492946dd81b200b4288851522ae19140fe860184062c4c83644a38c02000a1c8cc8118f20384001850f0a2615c402f8581081e0e341e083ab0722115c86381430faa128c36e8b5f16de31bc016804514563d6a5afc0030a1e144c2b88581081e0e341e68c868fab31e4001850f0a2615c402f8581081e0e341e083cd075601cc1c884570f6e321c3ea8a2b842e30ca3eac47b1456431c3ea802d22422d82515d13121951f560a180e1218e215202fc00307fa017c36cc0e118f1140e5eb8173174509de5eb8177188506fe024827680bf28bc00185111e3a31bc640850f0a26000c1e6914908ae140c1fe90c70a2206fc2ad83b1008a050c02f82030442088c85a8bc7178600c4853863b030611ec240862b174d06fe64083b1008a050c287851300060f348a484570a060ff486381bf02ee310c1708bef006212ac1018f5b0c7619c423d87d5038a060c31544ab8a1e28aa0dfc3b1008a050c2878003079a0ff428881bf0ab6080c1108b5f17d506fe287851300060f348a48457076201140a1850f0a22156c101822109561b6436e86db0c963d6c0df8b4d00622de25afc031113d2d360c391169693037c06c8b5e968b4bf463683bf18e12d06022804317fd2c4e0a1814118612b66018802d16b52ace07090fe94eb00bc0188b9094b332148858c70945f17843094a2b8a22156a4e0c4e709e9228e78e8c6890bb0ec48c347d5990212045de47cf864a18823dbc5ed0a1e144c1c8838d079611ca3dac2ef227d0ff6287851307920ff23d8c33f01711cee56c8f8a8e3f17d47cb47038e0611f423f8bb48e0731b42418bba8c9b012408186c88c030f0497c45198a1e14447c745038bda143c28983cd25da452220cc419083631a204fc64d013d12f62f085ed0092013424c44a9808e408a1d2c3331e050c3e23584d68523100426b427781f63d1213ad2d701c70f4421c400f88024632001cc6300062e640078275225a038a13ac5ef0bc217b490480031732035c00780e38a0a3182007c00f01c631841488003173217842f685ef04ea4824186827717050c360238c38852311ec23e81d518b509de288851322e22b6c1d4841b18b509d6071800f22e2318428781d518b611f44768b11162e134c2008277138209d40e9851c84eb143c58885970bea144458985830ae209d419086210e461bb428c8545162909de2878b110b2e17d42f092cb0e461bb428c85430c2507562888513258504964e0809d1585038e0018b990bc217b42f780e2801f003c62e8003173217842f685ef0a063184071d12d2412035e23584d0801f000c5cc800f026e050c5d990fd18c1003e62e800f179e062c070800317320714335866f0cb61b6c06b8c6120aa000c5cc80f301f62ecc30090cc81af31741dd84a90a22144c23d847d0752316a007c0e100062e648968c610286035c0e2866f0d4e003c61440d780062e6401b8191032a2ecc5c180490511003e0a185110a2a0bf4101820903fa2ff2001cc29027e003c00180d71826038c5b3803521ae037c0438c6322fe317428381251892065c05c81c5216e19bc7a286a702060bdc1778bb2824b003c001817d1876035c60980df1852435c0718b67027e049418780f302062ecc0c886011ef5049606b8c1301be30a4007800321ae04fc0c181a3038a2ecc33580f50c02196c89140e3801e05ec00140d7801e000c06b817b16cd035e007800321ae05f41328c3a801f30a40868213041e304c1868be68007000c62e8c29027e003c5d980f5021e1954071867901ad038e07a804118ba30a409f802f0a22144c32886550cb63d6c1d58c7d075e316c1d2847b024a0bc44ee8bfc801f000c62e8c29027e0434017804904ee038c32a80e105222e0c01f86350cea12f45f38255021e2f3c079800f03aa1b245b382490a8e304a364c5150a2600d495d44bd80063174070802f04ee30a409f8291170600fc31a864301c61954024810d0af2160c28785150a2600e41868c13021e03cc00480f700522f3c0438b67013e090495f8f1518ce2ff415385c50502228a148c0e30caa0124614813f04aa043c5e780f30d920a22071c00318ba19e425e80d781c6035c1488c1317062ff40fdc21b052e07ea25ec02f0006317413b8c29027e3d6c0218bfd021a17bc2888f0105cd09de1d583bb075e12f4630400380062f3c07b8c290e0604fc13b4003985204fc00180d901a62d9c5c18035008e0a245d986010322415a001cc2900061c0e28785110406085c63383d10ab5000e614813f0e0606f40cb8c4903061c7c3228003021a14c62f782e680070434614813f005e17bc287851505ca1cec17b90850d5203cc001800901ea3d6c1878bb30a622d9c633809f04824afa39dc50f0a2214547808bfd05e22ecc081812b00e24b7238fcbc918511c0e614810d0dde) (q (ReplayFast.packedGroup 6 0x3cc00185810bda14445d38ba917562ed45a390eb03920d8c0f88a8d0996004433e40af8a22144c15540518006055428b808500be3da402380351e8a07ec2f085ed0bde143c28881bf025248240ea80b9015e01445c9810f173501460428f690172000c28b8183008e00d47a280f303f60142087cadd0a5a2c92057c0af172d014602880530a1e043c32886550cce19e488881d7178a002c56e815682ab017c04280cf01920a6413c8111008e00d47a280f303f6045428a850f205e01440298bc118122f6c5f88c59037e2e940b9810f0ca218fc18b91528023000c019850f0a22072428b801102aa2c9208ac3d10a31044602f8085008e00d47a285150a1e40bc07990eb00be07ec0288053019e2fbc6038bd70392061406482790532315417980a38d02048202fc0df01c209ec5a48c17010a43ac60e40038006028c02f83b11691017e1c8813d0006017c86291a7022a044486081bd0006017c86290d508ae469c3db83e9072204445b7864117ae00ec0c88bbd00920a240ca8b8a8223000c1fe81110006017c86281c0822b0444001805f218a469c336811521820ff40e0c50718f10456001805f21aa115c1c886530f4643148d387b707d207048328115038e19345de41c78006017c8628bd6822b000c02f90c516dd0446001805f234e431408883fd2182028c5a48391027a071c001805f234e43148608391027a435422b8653022907063218653051a0282088c2650946028c0e08111071b085c10a8c0a83830ef431d4111871a0704001805f0722435422b8110871b09940e085710006017c86291a70f6e16042078391027a00bc05183e9071a31e432683bd183a434c5de8215085e010436a44a38006017c8628c8684cb184402f41c18146038406f8c1681470704001805f218a469c3db83e921aa115c1c88b6f01b2128c637826501462f5a132c00300be43140e08b6f01b20f2c8d387b70a32321c1c8813d005e09941f483b30c8e2e2c8ab8645145641b2323c00300be43141e581c10a32321c5b7839121aa115c01d804703f60a24603907f1779190606c80a38f46191c051463b800618ec02f41c18382141c3204657875e3d6a320c00300be0ff431dd0c518f115261d98f5a87630ff402f90c50db10706001805f21aa115c1c88265027a0454329866d0cae1aac07583fd0762014c0708ab3185a02140fd81c105ee30040c182ed018a0a6462643b18006017c86a84570722099409e81150ca6071a1c8c00300be469c8628ba284cb000c02f90c5234e43041c682651746000c02f90c502fa310a1c6c00300be43148d3850280bf000c51783cd0a22143c7c785490006017c861850f0a2628bc1e6838d080a43948a483e908de150c28883b118e62e845b68c31180a306c017817b0426010c2af8391075e3c74636455f92061c7c48443b18006017c8618a2f079a15242878513071a1014872914908de43e422b83b10abe18041dd84ab040608842518a7516822152300cb6b02f62e722afc50921b205ec5b543b18006017c8618a2f0a86143c2af871f12060ec4300455f8006017c86189090abe18062848c168763000c02f90c30a1e144c51783cd071a101487283e9229214443aa89030ea60ec22afc00300be430c2878513145e0f341c6840521ca0fa48a485110ec21d7c48483b18a1230b45b5821307220ec4451454993ba28ba25ec50f0a2a43748178fa28723000c02f90c308ae11bc87c90d90c6a05ec32180a1001243da0dcc6350c86028e0ba914080fb05cc07b90f680bf017c5b780a300fa12f40dc81bb0bda000c1c883c922ca11cc01681751902321c6198bd7077e085c1868b8b007e3c7a25ec07d0bda000c1c883c922ca11cc22b84bd005a03640ba8c8117ae050c1868b8b186600fc0518c87077e085c42a40a380fa17b4001839107924594239817517ae0c345c5807b02fe310c61980d90a1e144c1c683e90a3227741708c1d180e2f7c5f7828104921a5405144bd80be2dba03ec39100060f2403e850f0a2241dc2ad4201876218ea03ec39100be144428a807d00da03bc0fe84bc80fb18040a1850f0a26000c1c883c9071a0fa42f6916508e6017c288851500fa2d242a481fd04062dbc60e820121923b845a290cb0e560c3436e420180be0e44287851300060f241c686010a922dbc2888f0115b214540fe820300e2080403e8b4902860fa42f6916508e600ec07d81bf025601e406180a10faa19022a4c07d00be12f65b790dd00be2d2430081430a1e144c001839107920e341f485ed22ca11cc01d8511005a157c8648ee1168a2d0431a86430142455c03c84bd02323d1225ec047171501f6300805f0a1e14440a88b5f0092013425e875b0eae1d2c5a38a590902152403e8b6896bf000c1c883c922ca143c289838d00be00ec5af8b6f00fb054430081430a1e144c001839107920e341f485ed22ca11cc288802d01b2157c8648ee1168a2d0431a86430142455c03e8b8b061a2f5a2afc0d9005a050c001803b037e01e40508643190e301c1df855e8c8319047c94b5f8bda080c929472b805a143c3958639048209243228f1522822f0a3eac511008a00fc78e8b848dbb00b428786390e561914120824922ae3c545bc46418006144478e8b448c03143c289800307220f241c683e90bda4594239805f16da036436e86410c96) (ReplayFast.packedGroup 6 0x4014429402b813e1e243be82cb007200ec2948543002a0a6430a8005005615443c7409f813e0aac14c8325060216c4158831702560194031806700d2075c429430185320c9415587c70c523ea2155c00502561eca04fc299007200ec2c6852b013d0a660958868851b1624206428b82f605cc65f4289845a0a2a12cc005045a08ac3bc42479b4605ec66e412b82560c0442141d7807200ec90785290b1a466a0e3c4c302dd04ae00a81d7038e09640958005048e1e8492e879c848f005412342598bee17d41fe881a838f00540eb812b000a091c3d387a90f423f6c38d8edf038d091e0eb812b048e1f7c3dc85f72539091e0958591067e067419381d70e9204ac2d685f70df21d02121c5f72455067619f819c838f4b043ce412b8256207c01b803b221e0a620cec22d2599055e19285d482571f1c00287af1ea61cb43178fdb1ff6090a015c03700720c841754015806e00e41968ef0800b00140e38258802716b41a386f8800b128c15585f704b204ac796871b1df200dc01c800507c23eac80982eb05920c8419980130efa0a343dc822b0511004e01c803705d60ccc80984a3055617dc12c812b1e5a1c6c76f859125821f8c2738014800b0aac22b84d700c601a4095843b09460aac2fb82591e5a1c6c76f87230dca16442d6801304f200d401580390076404c0ab8ecd1c9a3a8468785cb24c204fc12480db077200120abc15725820d5a0abc7c308521ef2095c7c7007200dc17583330642404c15584a30bee09642ff812b08821e02095c2ab094617dc12c842f0721004e15584a30bee09640ce8157002610bc3e34013848e06742518157064a08ac15582590b5a485c38d812b1df2004c95183d51f560b24144d1e71e85091e0ce84a302ae0c9412c82470b5a48e414642478946167415585f704b20e6c3e3415782ae091a128c44d248d091e0ce82ab094617dc12c87931e5a1c6c76f92c10ef9090e42883fd0ff1067612c90130fc6139c3ee412b8556115c031806907d2135c21d8288802712a40098037006a0d740958243048e327a095c25909460aac2fb832113161c8c372868900260d7409585ad0b3a185c01b8035007615b40ce8ca704a232841b2820d02820bf435286c106f248041da9260833b096425182ab0bee0c844c587230dca1bcc1ae859d006e00ac01d82491b4a367c1d88365041e050406c83b924021b1c36086e30c6a4a5c2a7412b806e00d45a882491729005615584a30bee09643c287dd07361efa009c4cb04b200dc00a8013007213f409587410e6e059c1a3834d1b1d04ae01c803700ca005427e812b1ad2132c6bb819d0e6d132e01b8015002600e480984cb1aee059c27ec4a9006e00e40318069030600ec6c8835d1b1a362c0a0821309fa10e46c944fd8056141c1da8735214d132e01b8039006a05d464d44a3a0261fb43e58861094612a601b803905d5128e19082590b5a055c91c879682af0ccc0ab442f8bfe4a921fec0390076168429543b18b5a17221cdc33b064a2e021c8d0130fd10d5e3ec84290fc50c5e380862f0c490c06273881085570964155881709ce2002155c25903af00ec01b910f03ad0a6641584f9101d0a363e084e30f850a2601b8035007632b48f18dca850b0aa479282a284f711d422384d284cb10e4209425984b200ec01b8847221e20bc270881284bf17c423a4259904600dc01c87d120260bac3f8832106661d94434879b207e08ac391871b0d9e3be4373814f02a620e440988651e7e1ff44fb884709c220ba0fdcca302ea35fa0f8c1411b61027e2cb859d0f1101ee03d80d1013e4a2a0ebc1d71006138c40441d789ce13e441241c7838e20cc273880683ab0e8c24e41c789ba13cc4044157857647620aac1550eda13e43b5415589fa13fc40241518782499a08ac2810569044623285f280bf017c45d410f84b23fca02fc8c109ce231a02ac4d725361342029c5e10bda17bc90484d080a300d428a85130951004602a80cf00060364069805f002243945a7811503f62dcc5ae80af16d20d8c296805116ae014c5ac80f9030a043c1cd86652199043e0578b6909023f045b64053800602bc5b48363061a2d4c0c8848322961ba2028c0d90022017c872811516e6034c5a781fb16ba02bc5b4852d00a6011c144805080a7000c28785110072043c42740518022036402f80d3169e07ec5ae90e5022a2dcc0578b690a5a011c00185e10bda160c2f7850f0a222d640288037028e014c5b1831d151a0c045b281a721e2124c0b6818b043e25dc087c51716b5014e0288037037e004406c805f01a62d3c0fd8b5d21ca04545b980af16d214b4001825f16b6145c1ab8b590b0617bc287851116ca0c7c0c48a8d12ee030c3d88a2880a3151c02f40118022017c5598285009f1454287902f1e950046008805f022a28ba008c0d3002202bc5c2800300be04545c685150a1e40bc5bc85170a22013c5ba815116f614b45bf82f114e1013e1e7800301a600440578b8506c6017c08a8b8d0a2a143c8178b790a2e00d40678049029201dc10d8b7b0a5a013c363920107d210ca027c05500a61b8c2a740118022017c04280cf01920aec8c14011808e00d40428f4500be07ec08a85150a1e40bc02780cf0bde144408880c904f20a643888155015e00440288bdd17862fa45f2852d151a0c041ae8be28023))) (q (ReplayFast.packedGroup 6 0xcec57747498e9229ba3a9c75309d6139426f8b0e8ea71d4c4b684d912cd1d4e27184dd12c51d2619c8ab08cd326141a289968b7716ec334473f8e7e2ac45378337144d1cfe39f89f9068a28ea39fc33f067627aa39dc33d14820d2449747399402248c1a389e48e4b0cec941433d867e0cdc19e89388e0f13a42728ae08da31b344ac897509c2259a366cae309d6139c271894e8d0f3e34343439388d20e4a34ec9c109ba13ac4a8468b80ea01c425c46878e762ba4591429d853a3eec2c5466993420cdc4ca45bb867e0cec4c14013939e276c00984eb1239004e2dd89a9069e004a2ddc9d91112276c0098669123a26741a88991045a16ec19387328cd3276c27589ce8c67194c1af44a3a58e36da009c9d9139e275c3198013137a1c1c4eb888913b61e2c27189c30c1212b4309854324c21c043178625130e0c8425189a8802717dc4ed899d0f16273c4eb84dd09c6004c4e4922b1386247419d86e31351198e16981e881970334065801f00da07e232fc3e50e6d18ce21389b2863317cc238836f00050b668b692c082b30b640ac83188c5b18b45678427157d18b6214842315dd175653c8a45085229ba2e8c90b122a10a446945cd8ffe219c214884a8b7b05fc65245a38b2610a42e645338d3a120c299456b80e640222b1c22105cd1476124908089970f341b4838e893f3f74171445f8a1e17ca1f9c32d0945028e2d18526801700bc09e80df0c590026103865f0c9e02dc004800b01450f560a5846d22890c0e10f82e284a70ac48dc423f870204640144227805a00c4019802f1b2a326c2028d90837f1cfc194877a8303183c255402b865a089c11f8333064214340168031006600bc0df88410ebe1fac3ca86190456217c2d5859504a61a1c342868b0dae18cc33483d50302053c0a988371dba3d0c410882d093e00aa0dfc1bf0e721dfc3cc83030b661ccc3bd4303805a00bc2b186250e361c9476f86690f323d441818180837f06fc11587e10fde139c3ed41bf8b3a00b401881be847f0c84199802d0062117c1f988410fd6217c3ca822b0b2608fc368825287e700b401880330b36189439186cf0d120fcc2b582530f0e08fc3c8445f805a00c43fd87830fae26c4265423f805a00cc11f43ef810e059a1b2c0eb058d089e1138858847f10a41f74227901a089c41a84f310b5089e113878d0b3a1d64194802d047e188439187250cd21c8436b86cf101a00bc3a481810fee053c1f08edd103a495422f423f844e1e343ac83290b3a00b4018823f09962a3211fc5f7103a203401980030c3a0b441b2882909f2216a113c227006200cc28e923f1099089e406802d006200cc3d682270fee166c41d851d1dee213436686cf0e463e842e8823f23ea2a32113c85b10ae16442d28753101a1eb42de8033000613cc2e088350c360f84779858b151a089c19f86630ba91d4e3b8883b09d6216a3a4c02d0066475a331c3270eb1132e11581bf9f4a094a0cdc19b02720bbc26586631e1d001600281be82db00140b64745800a4bda3a0c005140d1cde00292068e6b00148a7472f800a4682263c005098d1cae00292528c170014305471d800a3ffa38bc0051ff11c460028fce8df3001477d46ef800a4612371c0050e391b760028d4c8db300148f746d5800a46aa363c0051dd11a6e0028f4c8d2b00148bb4681800a326233ec005217519e600289f08ccf00143d54657800a409a228c00508a1194e0028fb2858700141614649800a3b6a323c0051e9119160028f548c8300147a2463b800a1c5a2e9c0051e0d00a6002802880ef001403b458d8c3a186c0b54589934626d4193887e8acb09cc11a823302cd153e32482fc8a5b17b492880028a33049c0d845178bda178c2f4922c89fb00141e78f6c899704e409042cd80620b321bdc04506f5045606a81148957052c83744a9808a2172251c2d10ce5118630a8f4e88b717c4397439b8bea0e6a034c5e900d111061e884aa885f16743e7436b8afa0daa01dc2d1007508161029152882f16b49484357888a0d5a1fec20d22290e6e30a9240870f17dc1c340a18c2a47ea00ac033222500362c991f280030fac35f8645014200040068014872309848c1437b81c2195a1b2c6091b8d0c06180877706ca0c044258815084e219a1bcc2070d3604521b2c047009238340c68d6486030c041b284e706010d96275876a86c70134024844d062d0c06180880a86af013402484ad062f182424c430189fe1dba155c04d009245ea14cc14b08d60a6430484b88533052c8384259938213d426d896c8223052c088906e837300b40dc4101827e05ec3778100849b0d8c1d6837a83af00b406e863681a300b4068862c825711143048f9c813f3af46af84171d8102761e7907c81370ed41de8ec880d3052c232906e80cf0aec81982a31e4645f2032c59504520ac4127406381360acc1264059804200940b7403b86620b8a01cc08d1f6205ba01bc97512660cec49e4035885248ca015c4610ba6116a00bc2ef21d1005601983eb076a0162002c0150532005c2fa85970256001401b80391f560bac1648321066609643d98faf0ac9005600a812b0fe1005e00a800500c600d400b80390076019c01587a10fce0ff4294900503f21ee43ec8781058e1fa415885510e8a2a3404e81ed19a500ae095806500c600ec03380690056) (q (ReplayFast.packedGroup 6 0x2bca407cec31d460bbc707426b9bea3a3c1798e5684b709ac12d480d805219141b6480987720ecc7634807827a0504068427d827a05046d7407b848a09f403d4803829244e2400c197032a3572017c02f006600b46534655808a19523ffc7cb128d1ff610181ff0f391f763f38cde8f9f037c3e74171804205c204dc3af013508463ee82108ff71fe474b8e0505e2399a3fcc7f91bee0bb46f347f985de0bcc72c47f785de0bcc72d47f1805e00cc6e447df80821f7a3f6c1951a491f8602087e08fd7171468f47c381be1f0a3e3c13d0f8d1fa6046914c8fcf341c2e28d048faf1f5c3f1c3b5077a3a1a068cd9f0b8a36d205dc0d10c9602ea3f0c045008637923efc043007e349a108ce4104223a923eec20f042e393a3edc42b1eb50dde10b837683e3050c0f84753808e1d4a3ecc0cf01a6011c03b47d79d1a0ee474247d58e4a27ba3e8c21f05d51f3e06c80e119c11f2e21484271285034e06c80e101a6324a3e3c141026e35b23e1c0d301c2353a3e0c21f05cd1efe06c80d3191d1ef61e6836702a215441d147b985a60b5434a87b78daa0db23d1c5730b0a103a382cf270bea1c123c3cd73031a347a361c21302820ad232cc5bf23ed0ad681582b4878301341e080768ca3012c3284655807e34ca328c6950052072c1744549808a15221bbc3bf1e3d0a5683d9069079e11d20cdc613096e12b409740f781f2066a00bc61b0f7a04f428285070f7231d426884d308ae11a41f48c5f002e2f4c0b980f70f4619643288c6b0cb601f43c38bb9091623ac26e88f680fb138c26c8900802f141c3dc850518ea186c268846918be134c2c28573081a0fa422b87bd0c3a05ac043818302de008c0798103177230bc3db807d02fa30fc1ac8017189d01f6020813d005e196483290e718d6195414a82f11eb6300c1dc853918fd001e09e87a300fa195400386c306ed0e8602c83a08f7b186c28285070f7231d406b8b9e8f73141c63d47b7842e184463f47b38bd2177c1e987b1878e124a3d7c2ef21e51eb612c89588f5715c42c0840c8f530b7408847a785be17ca3d0c7a11cee083472047a1841e084c71f479d8f3a1e8410a82071cb91e863ce8e51041639e23cec209042e084c72a40b7837a3dfc05b4295819e02c417882ef01a6038406f8401052a399c7418d5d052e086e10d81f8852b033c058840105e2034c07080df0f421e746a782951a911e8660c829518051e7606780b107f2100478185a505e2038406f80110f3a394c14f90e08f3b0a4c8704121841e0bbc84a86a30d4a196c33a90fb0241005e09a82ef221a005a385d019005107ee0fd817f0e151abe11d834f210d07ee35781fa80130a04004447d88fa105456d4001876a00023bfc4dd11d5174616885d111811d861be80288ba30b4429488c6801b0b44006805e8b47049c0a6452989ce22ea24cc64708190ce62c892b51e5904361c08528801b1e7419d810d0666223c48b859d0642242c19b88a50ece0ce419a82d306ba24542d1800d0a86174448784991e4d17462ab85510ab218c49058076801b04343ce833b066a0cdc452891706ba0b6c3b38339001a17dc2fa88e9121e14a429383812156030c34a400d8b461e7419d8335021a0c84199888f122e167448a822b05b6242c19c82d505a20b244c58ebf0e46053c36786e50ba22384936800d0ec227dc46945d1825e06b22d1c79d0676242c2f285d10c2612cc2d145d1821a1e7419d82dd12160ce4308814d024e168e95688f6893349d439143d9825e06a2086c3350f3a0cec19b88a512160b442f2891706be0abc16082bf05762454447859104564bcc086877f0ba2189439186890dca093c2d185cb03a6150c2d582eb0c2624440a587351fd504363ce833b05a20cdc452833506be0aec44792f30456245c48a8591057e0abc19c890b0ece0b4c16a85f10bde179416485eb0c8e1e840a783d911d218942fb87230e421a2436b824f03a60bac08684ab023a43b422e861300e606a447b80c30526126436a8f1287b30b4415d888f25e6245c48a8591055e3b743b086250e461a2412781d31dca243c1ec88e08f4308ac75f830b0bee17d435a88e91556243a006c5af0b2a108c1eb800d0b8e4a8c1b785430a52243a3cec8b71162139c45543398f3a1e841a08339116d1e8643b833b10d91e76168886f114e0d1c463479b82de4af401441578456055a2a0cef91dbe0b2c19d854087b30f642d784608f3316b43c947979e4e18942c88b2c8f2b1674967479384560c943994791a03a3d4a3c7c0fd20811e361e4907c827f085c017813f20d91e2e23384d08ccb14848ba90d08903101482d439989020e6433291228f1303bc892478781ea448a24fd063043a127a3c2c07124851e0e69f818d1bad19a66c0817b198916ee2dd86688f03073c0fe477f9152234c19d88b88efb0cdc45b44ef91da13bc47c477b942a13bc50c4779866e0cfc52246698cd226ba3bbcaa109b22a9a3a9c0e700ed16f695c816e89e31d4c2de8975163213c45914771845a1cca3b7c04b043a01da394c22b0e5116f62de8b0b12d116f627b921a8947128c0be85bc8edb10a421088dc8ecb241c92288cc8a3717e428d4749868a225a01bc03706821d223b0c901117e0cec457407580de01d4163475f8c1240c23acc03515062ab201ac0351502109c53e47559492) (ReplayFast.packedGroup 6 0x24e227ac2c90ba200341834485890a06d44ab84e71301121643a84eb122d118e00584ad09a20da40af8609089a487430d90670506135c1fd91e902020d647ca83e385a61e6a1b4c00b095a09668ce84d081bb040c820402584b213d434e895880170094308867b004a002c1ac8611095a182425880dd0c361134255848507c50376005841a8003037400041f188c60da209ec13d03e11c162cb87048e0f13ac38346ef866e1c920e3c095038d094e2ca8252826b16449384115840e0452089c13502251aee19991d08ccb0884332455987be4882034c5e300d1028e2ac80a286f3010c1bc41b981b206e21f1c44d0c361aec1e28eed0e6e0f8a35dcec1032e140643b887109ce21ca1f1c61b12da0f8c37744858f6a1cdc3b2441b8caa13d40da86ba804b12c42568025086241e420d40258a020092167c2cf0326063c69441e386920d0439c4025886212c483c8101004904fe0c881951a71009625684b10016184409f80250b1a078a09fc00b096612b430484ab250e002c1ac81e30f8e1844304816b0caa0a0c419848504b204fa39bc5f320ce25da377d0670506059a35dc69d0f590976044825c8a034b4c21843118d761402005c31100160d641998487a23606ba188c4ad00160c441ac90ed0359113e0228846804b052c08e82e1004a128443481810ae61614208441ba1aa21a21d9d1bb0922113c24e431180163c6c0f1c84b0ca9073e8f5876f054905b615885ba820303a47e0400b8016068402384b10c22183c080861b02b611347b291350cfa1bbc2f9849d074615f40e7853c820306940d0808d0306040433d816d065a05ba0b6c0f303c50406259804720ee05b2005c00b095a216205ecdc119fe3a5c0808e428017002c7b29135089a183c1558736801712b41ac800b091a06c2005c00b0f86060c2588611096606c40248103090e0c4405e816f010e03c43da8077078a080c63d87b504fa06f433786a70cf617cc00682fd1d2d0c4645c828323ca0f8c3d191e08507187481640bd8c3a0c443a285f2817702ec27384dd141102ee50f84db1419002e3088fc1019e0f3c83c818306b23e5432a8dc510da228c40b877f042a00fc14183b3083602f4325800b195a36cc0a080ba8cab19544eb88e111af137446b49d789b6139c48046559216236427988f88c9f0bbc1768dea827f1954451886d0f7e371410a877f102e0ecc14180bd0176193c677813f1959078e0f1906684bb097478149cf8bd617bc3d4482f93aa0ac4513427d900e09f23bfc82f1b990dee0e2866f0ce218e41bd803f1acd0dee31c837b007e3582277c2691e0a01b40f443b19e6e3ce41d842bd8ade15dc15242b9857a0ae403b407d89de242c03e88f689df13bc03e877e939327244e781771b0d273e0be89c99b7605cc7144865828204dc6fd482190ce21942e28820938731140bb8bd89383270475a81771c6927064e081771d76171474049c19c36171471c4943843e198a3dac86d114617144a141e3977e322462b87b51869028e0f180a28027163c2ca8012937b03a47eb49b581fa05ba4d9c4d309ae26c622384cc9353330c0c28cb283cb158c0f28224933b071433786710d4e0dec17e8e728f7f037c3df49919dfa3f024c5d1d302fe05f40ca8c8a930b06448e54833832220ca421c84302ea05cc650486f930a21bc6c1498590de05d465449838f0e05ec4c142e98d2a0ba24c1ccb7031a324a16bc2d7005125de043831102cd09762d2825d0b1525b67768413241a114c1e590008fff0ccc3ff41b7836e2dda4b4c5a504e5237674588dd01aa3592004c0d50011258e01980311c89254e87182c32379237646e8e8a92a338e40ba8d1484db02c413680888f071e0c0c381851a51253e2aa8076928f063c0c98d2c928737440bd8d0e924733fc0bd8dc090cb219474048c99192327c0bf8da0923b06540c88d3a91d744d47a348dd9c1a3a847368d6510b704e442d48c982f605f466d428d8aee0a3245fd0d5202d22e686a840887c7104c01083e322cd0aa615490ab0519025e1f18096906b20d467c81751c5120d60bb883491533c043c082e69147374c0bd8d14908f010470448399072228c6c4428b908e0a2c0ba8c9e914705ec6664889832237ba437c17302f6331a40bc8171a4121b6672817b1b5110262b88581081121a62b885810821198e33182e48ec3191c3b0880c8e1708ec0ac870a8cc7198c17548679d6a05fc687486582fe3392430c69505c9217e40181b090bb018402e84b88fff0b9417585ef04b5108e3e587ff0846254a42dc2f1001121660a5905c8cab010432a485785a60b9a3f0c79d0fc218e23eec033005a1f72429c4c109a10da61e58369094121466d7817b19d5213e670817b1b4d20264048ed6909b0ee474d484b9f6a361c0ba8cac908f0a2c6bd4843998205ec6be4841a38633ec0bd8dbc907705f40bf8ca8907305cc0ba8cae906f088c3a9483582fe332a419ccbb02f635d22afd0bf0abd20be0bd8d0a905b0bbc790482384de2094411482b82823c7a414cd9302f6333a412c5710b0609ca411c2df0221208668a817f1d75207e6dc81731c4920762ba9010903715bc911476da3aa05fc0be8cac8ecb46b43b285c5103638d23b2ce3902e6374a1e2c7650eda109c46443a7878a0e9a40dc1731ba1205e0bd8c96902744e40d848118b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x494343896d225e25dc4e4883521da492a4bbc99d121520ce34d82e4824b0494343477ba5262cea23ec77b144d099604389b4824b159489a8977098e262449582d308fa0b94876905d05c601cc03581df024a45841c78264824b467c75b8cf91c0611fc09288ec88fb159449584471f5a3ec47f780b31dfe20cc75b847d0f31267647684f911b111f623e8866931325dc263897d85a647b223ec47d1d6125de2b2896d8d9a2c644ba84fb15dd24ae495896792ce0ca419389a692cf274c1918aae929317d4915493793aa266c19d89a68f33242448588871182241c3cc88b0925724248b48886806f00dc558892b127910de21b89d292570d1c51d443784562abc59e8b3914da16b421b48c3864e067245ccaa91442457c53448a396722cd43618545165d226e13089429117050409b8df890ef0034172487598f61424641487194620c9c51e89fd068a2ae22b2c5650d0d1dde54d877690c70b9493f91fc90a3230c4898325111520a603990588acb1e8c2b2883309910f0e44b92ab07851f8e2c4832306522a422b2c7a30aca20a23bcd2571d5515962b291a90ef20d3c1a887e310c621443f14863a60e138c47a88bd11361e54441485182fe211e2828d1290670f8421845658f461594414c35f08620f8426290b1214115962b287a2902f18342f945658aca0d6c21884c70b4a3fc22b2c43106b616941b58455214215943eac3d120f10dae7c884308103181c1b5407f810201fc2b6473999da32e41788cd687931f5439c4377828a0dda03ac07520f90f0e43b8343116d07361e483c306d902262c580890399202676285091d810d061a0893f069227fa1a0c3411255201e2bb82a6900317f42ff8a5a8c93058432447ed8c5a2cea3f3d1fd05c51f8e2828eb68f5b3adc2848eb48f4714142838ed28f2f087c8c4477f846200a23bcc7070d9a259c27089588ad317e416585688edf2a6c55841eb889a07aa3b2c28b0426210a1a9c3530dc51d1651a8f7715751cde0e1908b24211c965ec870582ea2dc2377c0ab0ec11bae502877915091b5652484f314c11b0e5368b350f22289234fcdd9031a3502338c59d0ce11a76557870515511a3e59e8705166119c61158ebe8327064c0c7818d1abd064e70381931a711886310818f030a38ba310cddf0312381a2cdc0df01b2339204dc09b1011166600183b9075a31c2091c003006600445de80410245157e0f08076824704e407c81228a930b2c535431189d60c4225dc4e915c912165578a2522be29b2210c01f24690da6196836886f71374531436986f61084256800b06420ccc24285f709760da434f448591ce26fc2428a9889772ab41d9d29f14d50dee21084ad00160c845848549206e1c6c77c832d122a0c8455c837b0666278411583b288430d640058b4b1672157c21084ba8abf002c2af8b4b156e0c8419989df247229da2afcf3116951526256800b06422d2c5848ad30bee166c31087230d9e245456984ad16122cec57b8f6324f216644f0836f200a2d0a27ac4dd11f9108659c88630dc6108225dc4eb12f912162ce89870e36150452b442589ba2a92210cb2909b62bd21d9c6e714f10dee0a98b2b029e27da1b4c5f7253e0d862738a4c862313744b542cf929210844aa42bd954a0cec53142a9a23606a2141c591033903462c88f3d0f4902be2c891730f49002e1ae80d10bc2002c0578369050614442f6851309620752141d0c50c9a1eac96840af801603441b482830bc217b4057849c85331bbc1a28738850714542898049095a134437c907284fb02ec50541eb8f7240920e1c5730b0a10320b6c18b03221fb2068c61100160d6425884ad09a2186c14c860923d2113426b81c306420ccc0688369029e0a0c83387371be6059c85c808d20e6116c8d784a10746004c84582a90a7a07ac0b6891d059e1714400416d890a109431287230d1e05b482985070e7e1bac48d416d909e248c2dd82b120a50346199800b06b212c425684d10c360a6426b83e10c1247a422683e903860c840c189f702c2057c0a79067234a1b1c85c82d30d2a004c113836104fa446c0d087cf084a1f1c24e83b30daa103415e87fd02da03443f185070e7e07146f88e711c7a41ac338416d909e248c0b68310857b1f1c3e78279057a22a4101831101a21f8c28381c50cde1a9c31c82fd008237b2068c7c70f9e171428381c50cde1a9c17e80d102f633c2188c7c70f9e213c41488510d860bf412486a50fce3444360920084fb12b426b822709a246944fb815f0d8e004c169814f02c2060c22684bb096612c423d87c31f2a1e6c1b7840501e201dc101837b084a0c44427892302da09f2212c4f5001a1adc05e87270c4a242421388de86f71f0c23d82791312157c13e83118622201c283899c86231f0c2e288070a0e07141bd866b084a0c4213ec7c3109e20a413e8851056a0bf412486a91a121524688455f89ea00342af86b7017a109c393862511bd121649b8981127e098c48f4463856226ba0e1c00b095a135c1b484d10c360ffc304844d0506118c7e490670b5237cc0a791e9059212c41fd8525083e0c84199801308b60e8c2df84850e7e1a743cb87230e361b9477c85cb060e20bc0e1893c8d3b2bb44b984ff1679121600984850c4a1c8c38d86e51dbe3be42e584f5036a1a7482982b11ea6248234ec93109ce) (q (ReplayFast.packedGroup 6 0x181c2508613165e1a6c2a180810b1e0b8c58281d30a3508460a9833503962ce458b85fd1e6e1cb43588351144a3ea453641cb864e054c1a8821082a7054c0e5826d15620c9c59e426d92ce09b458b8b39155e29b459a92c10e621bcc141923f15da4a8459742839146476c361426d864e27f20e5d15d02a609b40e58b19156229bc59b8605059614341668b07090a0a0c7d88b22859b18542fb843f0c7a4862141caef16762cdc2d5850d159e1fb418383d7015e1c8c92c82af0de6275438a8333245227720e5c15304da072c5568a6b15e24a7c2d985f524722cb491f89d08397281c0e58a5b09f22922136c73f04222c645588b3b144e29bc59b8605059608b42d8926903da1ad43798532842320041088aad071e288a108c5dd10021cfc3488f348397150438d87a482a7054c0e58967057608420e5c09b0942072c59d8b39155a29ac59685f5253d072e04d84a104da072c58b8b3d155e29b45828b2f067615a20e5c09b09420a0c0e58b1915622c1c5378b31087e1814165839a850717dc2fa8b0084db026c25081530c0e184c2a182cd04da0a0c58c42cd967a2abc5368b2f0b5a150491c858f1f061bfc4e98f0d159a4982141c09b0c0e184c2a985430942054c32c85110c2a09b4558868f14de2cc4165836f0c0a142c2fa8f270e421c3c21e844308ea2c8c389811b05ba18ca136c591039617d45548a690a823b8a0e5c5ad100216443aa8fec82a71cfc303809b0942054c309854303962cf459c8b2f1002163c1d882af0421072e1938aad12922ac20a9c15313b6072c59e8aaf144a29b42ee877082a7026c25082cd029e181c309854301021dec23e815304da004c141876e8103181c28889b10e2615f40408fbd212d0b3639f8107059a2ac459d8b3114de16442fa82cb1d7e08b451342cd9002177445c859708c90a0e0ce8f8482a71dec23e876f059a09b40a98282859b08b42d882410986212459e8b31164616442fa8461249e413c75f83db07ba0b32261c33f250112863038928859b0834166448589da2bba232c5f51fd9113e0bb817d1b1110de7d48a6e881f0d3c2b343e38c0a0b2c38743cb955e29b491c89d283971cfc0e5438f8a9241421c5c5e521250c7e39f81f0856b084c15a43078c92189214dc32d0d5d08961c4866684230c841af41f38d6e1c9c3d241f18cd205d40b98ca4820b17b42f089fe8137026c1ad86110209072e3d2871b1dbe072c58c8ab114de1acc58341cb9e6e3f642fe8a5a820f121459e41058136072c08281490296041c925835903f625da083c1cb020a052c08341cb886226447d88686820b026c1a78351020a072c0d5924b008e0cd4307835903e21e6434381fb0c361a6c90485ed022107c613788251036418c29e89eb203e42cc0fd882100d211ac02a41cb81360d3c1ac81cb12561e6434381f122c2467c7d88efc83e3053c0f8912d104227aa0f8c2e50592113c4f541cb81360d6430781a5069e041c82e912d01fa12d40e5816f0032021c13780f10abd072e232861b1f623eb441190e30cbd041e04d835905ca0b2404d814f069e0cd4083897722ba0c9c5034107a2ba27ac5038fe30f49041604d8561025e041c082860f24121a1a05ec813035d026e04d80bd079e42ba05ec09b234a02f40d681af029204bc85280e71fce00740838105063e032415d80e522361e6402a884a81cb12dc25a8652817b1a1c307809b06ba200c0d880e724f60aec8b0829b1fce4ae48d2861b0e3a056c33e8799125602f425b814b0eda135c26188bf07c502f615d892b0f32183c1ae91610ca60f2c25a905d07c6135c3b6409b8c22026c77e806b0c1e02f40e58686817b026c03580bd01d2204a05ec14f01363bf4035860f06be0c848d281830d0e186c38e8fb1088e19f43d485f321260b2485c81b101ca030439f80bd0eb22b3418386490c51026e7e0868706be183c04d84b70396056c30d91a5088e27fc38e84b500ee066c85c9215044a07d40f983a713c9072e8d2844713fe186c84981ac81371a1c30789f10136200c90a409b8c1e27c442f91a50e3a0d7c30789f10cfa057c0ad88590342084403981f109ae44d489d838b0136072a0f8c9eb029e186c19083e306de3bfc7f581f10be642e416484a10ab20ccc21b8aa9151a151434e41f187c2130422981f1071e3f14291840e87c70f844f5814f0c36456c94484c105920f8c1d38f0d089f281c21bc4370f4a1c6c77c8307061608ac49b42118342469438e867d02be056c34580770e6a0eac1e58a0903971f1c0c184d7226e131c227802f0f9e071433787e10c72072c1084a098c360f848ad928909820f8a503ca9d24622ac24f8d1a50c3606b40a489f0940b3ec482d80b1011626c24ffc5ef0cfa482242dc0d510b50a0e1418b208eab1d544fed23115391d563aa929f09f2296a4f8d093025e14542c0801d0c7527ae59d8b1509f22baa4f2c15f02b6131c234879a929328ec4a48aa893bb4bfc59b49db96762c5459c8b0314d64b2455646918b221a42136cb2302a62ac212ec25d04da02d212ec40704b927662f692e700051eae001836f0f55275e41287a704dd0c662f785ed063126fe1b390d08f97472496242cf8f960b3a0b8d00302e2218239dc3430e7519262c88aca8acb061c0c28d2c824b1a1c2b281250c9225b24dac34d13130aec1af41258aca) (ReplayFast.packedGroup 6 0x90485a804b02960f3c00185ef0a22144c94684b908ae184432e82e30b3212f435f801507221a5c5c28bff022a3052126c46b052107560918105029607041e783690972046409780030a22144c0918369251a04140a581c1079e12e423581d518de0eb4170836f0b0215c4208845700660044865865d0c220274643838d04d218d4360824c84d3000c1b782fa83ab048c082814b03820f3c1b484b901da07541cb905b06623ec413241d5820a048c0a581c1079e0da425c846b1ece1a1a082c1c1020a437c5cb917f188605f45d14105820a070486080ed0bde140c7e282e6820b048c1b4868702460da40e081d5020a016c42e84cf2231075609183690e05070609181d5038212b41b4885904ee048c0e0836903aa12b442c90f5029612c4330800306de17bc2b8851505c644ac0369189015a135a0e0c12303aa09a4001836f0b0215c4206830f0e06070404042698bde17b42f0812303aa09a4904814b00060dbc06b840907b244dc89881aa87b3048c0ea82690bde17b42f0920901ae000c1b784090c56176c0b6847e84d3000c1b780fd225a0f620eac1230bde07541b482e483ab075404082690a0e1802134c5ef0a1e1454134808705ca13bc17343d988123dd2134c1d50bde143c28a8b9705ce09a4277911b03d2007403883d883ab048c2f085ed0a22144c38183690962437c5cb864d03a91c0e36680b88cc31844091447f859e31e21b8c269257d048e1b88123145e09d4001836f0bc216042f6857121b6103481e8493010218ac38189651586064496d412386e217842f685e7024642d43268061009a487438587030136209c83d90da82470dc42f38a2f08fe11041fa8221013643b4091447f8bc217b486d847f0cc2020223fc5e10bda11fc3158661a07a124a23fd0db0bc217b42888513092e451c38185db02da2592091c011000614442898c8117ae2fbc6198bbd076e083c83580f9030a1984091813b08f6451c63742cd9ee20b347c043f588020fd21b8c9d9000617842f6875506e24304640864d092e2e8c5de84590a0a11fc57d43718bc20dc41d486128833138c2738804875317bc2b1844086e30dc44ec839980060dbc2c0857125310dc63aa89d90bc217b428885130522193486d849701020ea42f685e10c9a125c86d89d90006143c38185db1622209c57d8adb06e21b2420c80f3170e2e145ba839917111d564ec85e10bda17bc90484d10a051cd65ef8c0a8d871b0c715408984b6022238ec50902fe1ce238ac26123791c3e08183ee8e17006c02e811c8ddb0c8c194893e8d8705fc666465d826e05045d64423a0c6215c0fc42cf859e108a089c65d02251ace019803112c61424723469f808600fc6a485091a950f661ac83d882e737040b98e2c8d3b0a046a3469b82ea3362239c64508e51a462f289ce86330c648d8468f99d2387a33ec69f030e06146954669848e171468146679bb606346a146598cb205dc0be8d7a8cb336840b98e168287050c4454423884625c2327c0fd07dd0f061e0817f02ee3322324c58704e518f6385815d005117ee88787bd025517761dd847c88cb18242fd437988ca0de2135c5dd04d637f41788e5e8c7336e40bd8cf48c670e2423a446388c62802314cd35022a379a2fec06b140917ee3af8853092d14f6075853c8bbb09ac17782ed1bc517560bf8177196116ce01980311c9114f608791c084fb1fdc3278dfa817709f405d853c8b2f0d6441a4307a37e0c1a2b4cd6f1b32346c42d8da085e735b46cb82f31b5911960be8464877b0ef44264561841a084c1038e3a8abf01341b386f88aaf33540bd8d988aab05d4680455382ea344a29eca1909e6289a242c4850a7a3b541dc8eca8aa3154465581751b0915460bd8173199115262a48c9d02ea35e22a4c17b02e632f229dc43d103d12161dd85488783121471341dd877614ea0a8c6eb0e7e17542148ab9066e28ca051c36702a2438c05181dd0782029c0144549876a0ef4768453d876e0efc76744c3898639fa29dc3b71d5914ce25984b100ed14962a885248a5f388c0b98db68a47154c4a7451b87760ed4757450d81d23c22221ce911bfe39f42218d5689db35bc0bd8cb289873a4c7008d5910b6398a242c17519ed11f60a18f7c88cb05dc6be446181d206a2221c85b1cc110f60bb817d1b0510de2828eb2850f399475582871ab510566d8817b19d90de670e81731b55035606a8378821f03ac087908887bb49dc35a43db856202ba1cdc1f31f510e162ab8384871f386c0ba8ce4863305dc0bf8cbe860f464467342e98b7e14ea166cf730e8907d60fa8555236d0a2639186e50de617ec297841524c109b619d85ff04d90a0e0f392d484db0b2c11fc3270461076619385911e6e0674396862f03b108c62a0855d1dc508462d2825b0819020604089768397112480540818d0e27ec0404153869e3fd204dc5e10631020604d815301022cf4558832704222cdc1a88b3b167a289c0e58b3114de289c7d482890d6a4134417421186a22cf45588327144e072c2508b3083973c9c38d8ef9086d02060a9833501022ab454e87e5155e16b42c885fd1e6a1cc439686e50c5e1e947968ffb0642259c2fb8aa9113a40140f38a97046208d41c0823f05d102060a983350136072c58b8845167217f479b87310dda0844190896706a20a0c0838f83029e))) (q (ReplayFast.packedGroup 6 0x412d430f80024842186c00121710a76000829c830300040c042578002095a034c00100d10446000811085f700042554293800247a2148c001251109de000917884eb00047fe426980020a4a133c00120cd0956000906e849b0004247421d8002371a10cc00121210836000898c8417000435e420780021c620fac0010e2503fe00080fe83cb00042c541d5800217ca0e8c59124c10706093811b029906f635085fa826305ec67e40c78b5a034200ec1330262007403580c68373008401383e50c7506de0cf84ec831f065c25141578652055a0c4c23b0c79055e1938918827719440e8412d832a064469b4123811a4232090c35b06b2232442085c5107618e2082c1fb10de20e41ae8104822f128c491835d0cd104562e28658820b171414540d3831606446ed40b98e2e0d6439740b7831606446ee40a794361e92052c21d1151026e79d91de810705f43c34079832e062c0ca8d4480a7099c8de4011826e0042028c70d2329013e0c1873a80970cbc4da403f8b7e07d201ec2d10e8100562f887b88023063c09040078f820792002c59d02ad000e02d80610871000601f801500021844002804b00a601342cc803d009200442a38047000644b404d4003800600cc008865d000d001601f85ef000a0b8c9788001009e052c10f84fd0a1e145481780510c22005403c905d096a0b0a03cc00306de31f42c085710822321c6198c7916de2f5c0a0821707d61d1c0dc40518002013c01f800500a1014e029821704162fd2029cc3704123022028c46b029617bc287851505c640bc10f84fd073100fe01f800306de014c204886901da000400285ef05ca052c1e782e303a60054308808300ee080c895811900a212b436480790a22144c94681150b3200cc0088f5d214a1972041c0150af2160c28785111f721d5c3b187430eb61cf42fa86c50eb9014e00280010bde014c23582e480a700042f7800505ca44b4029403f800218442888513007e12b49468599096e12d4041852d000a17bc00882e3023202948f890dd1682026e00180330135029641281e121c601dc0538640807f001400085ef007e0b8c1e785830a1e15c428a9119086601b41a5409b905630ca01fc0010c22020c00a803e8107000426b846b009f00140274079830604b40db4005800a1444289800106d24a3400a8003006631bc0088045075a18446198c87042e05047ae8183201a06445de403f8cf6000c28788e7121a0dd4467400580020da40028001029611ac08e801d1dfa1a2c8a8830f074a1eaa002c001000a0da400a853100fa01e421884cf0d1500161ae803f0a6215e4002800106d2000c1b78c7d0b060d6403c806d04323f141528803242a14442898001251a2d0400a900d07862ec203cc50f0a2a4b7201fc00106d200542c085ed099a01f2002c611000300140008a2f002a000c1b785810bce15c401f809b20ba1c2c03890b508821034126403f945e09d40028001061a03f4517854316260054001836f0b02143c2b88291081a034c26b90db08ae02e4466803f00f1013e2f782e4800b001451783a921b500162f782e5145e150c00a835d13b22c4c00180330a1e02e4481874f11ca074c1b981230022227a000ca2f04ea00042f3809b002a000c1b782768003000400285ef145e110411082e2800b17bc0008a2f002a143c28a8005016e013c04182412212004405286430cda440c58981bd03120d6c628404f800a000402740b7816e001205cc903249e242205bca2f055e150c00a850f0a22240c48289070b1e16ac2e48f2b121100162c185ef000228bc28785710a2a00141398082800b00042f78a2f0a1e14540028083a57e0b8a003c1b71eb9001605c80010022001c5898a2f002a160c2b88271044200140829103022e0464028820d030e020c05b81bd04f240f433592d90c962ffc5a68c00822f088428885150a2643b438584d704aa02ac05680f9030a00a40de81170cd63c042e9865b027504161048207181500160088b13145e005408280030066440c8948255000a051c04280a70ba6083408a92248173000400a850f0a22240c482835f12120cd430f80b8800328bc13a835d000100fe10790ce8003001c1708b13002a000c1b785810ae20044091803f081a135c22b811900f244240008beb185a2f4460b854f0a3901e600a874f0ea2075403c8640807f001c19982e1024600445898015223607041068105000600cc01f92252205070600382e10246004458980150e9e04140e04255976e14245dd40078bde0b945178007088228bc2f78562800f2764001836f0b0215c494c89d9145e143c28a84d707d20d741b88011020a048c17d8123020a005400190d9220609a400384591862095484186e085f72c4c00a800300661d3c44f4291a16a436c3a8427788120936863824c84d32fb42848bea814b000c87780a517a10936001850f217a2392106cb870a122e2209dcbff027630120eac105002a000c019863510aa190c639914316d907060018033113d048e39a8bdf041a2f8208ac045007e2e12082c003076a0edc63940158246000c1b785e10b0217b42f785e70ae214540e083cf020a075400a90f5225a1044308809d05c6275c83a9188802b075408281c10246093413b90b5002a0d5c42c4015820a075409181c1049a09dc18680ed20b60fa43268011072e) (q (ReplayFast.packedGroup 6 0x18c404d8fdb09f21c8c37285cb042a01fc0f7834f09ed01fe1eb86cf07e2185c1f4843109ae31dc8cb856d00fe139c4608245045a27d2318c6310379107614d81bd0e5a18bc7ed863087b713cc47f429b80f606f4273829a83a306f428084ff037a1404274890a80f706f403d84ad03a2139c27c88ec83a3242c27088f680f70fa421881bd00f6242c32a84e909c2005c28088f705f218242a3800d00b901ee0de84f9037a01ec27388ec80f718d430a81bd07ae16bc1e285930c12111432a861b0526139c27f812b072a22c431b86cf0da61b941f8841d03a2172c2a1807b07b6484c48146378e624b042e84635837a245c318c4e7121109ee13d84788137164c04d8fda8c5723ec8548884837b237c47088d9037a138c46a41bd87d218ac26984d70862236400b8593095a0be43af81bd115623842d689fb11764b0419d87930e6248ac43f86e50bea0ccc1c088da8c570fa421888d9002e2384271865509d6235478d9135089a1404304862382be14421e2c3e9078913de0c1858109ee123a0f7c8f711e616b445e81ef11ea220c3c988ac831305640c441ef915a07bc4778283203e48fc47885430f22225a0f7c6231fea0d3c0f788ec8c4723d445e88ad0bea49721c0d00503ce22741c088950a07161c28144f7915a07bc960807d13f622f20f7c4eb0a01075e0f7868303ad0c4627b8311163d13de26e84f70095187e2cf8a8c8c1727e450084e713e51806055843a8be7099c1f745ef8ad61e8a2aed2931656136458d4251889a16f4128454195fe2bf41e184d111c6150454a8a530aba13ac4ad455d869e404c7fa832d141e3d844dc4541864e294c2ff833b059615042ae871b130d081e2bf857701d2081a182c2cb06090b5e155820a8007000c16b451180061442281c0030a050fce00183f2847f000c11f43ad80060eb21c5c00307150a8600182a08373000c0dc4189800606222f6c003106502e600180b888e7000c23945238006148a299c0030a65039600180e4844b000c1124171800605c21a9c00306a5179e00186ee83d7000c0f541258006049215cc0030571178600188608b9f000c40645cd80061d8200ac00300291726001879a89fb000c27e403d800600f22dec0030cbd131e00184c68b57000c395459f8006182a2ccc0030e2d163e00187108b17000c37c458180061b8a2a3c0030db913ee00186d88933000c363449580061a52228c0030d0110ee0018678886b000c7af44198006195a1b1c0030ce50d5e00184508603000c32942c380060b0a155c0030c8d055600186448163000c31d4029800600a203bc00300ed01862838e8880bb141433b405b800611bc08c8498809b0b2c0f9404989a607d426b404789a6135c0fa844705ba11d2001c003009a15c4001804d083220c4270881480370cb41af4019884e1fea001c3570e1645ac2a383570e16000c026801b0032011c3ba804b0602059c268836300161dac213853a808f006c00c804700920aac0b781aa809b0134024805b092a055202dc05b01623ec402e8061055612e20aac18302a902c60c1801b0032011c024816902d9016e030805b086a012402380190a8e02c40c1801b087641544c185810b9905560aa881509f620c22c1c11105c9106620c85708b0313ac27f880a8af337540c68d3c8ae30204025454f8b1e49ba2a3c7670ea21374271874d05561d2a29ec59d033a225a298c5af24c90b5e08482d702cd14b60ca81911a6114762de81ac8a2b167c38492628a2749cc31145118d2a0752287c32724e6261a0f9c22b064a07cc1824503846a0eb407f886089df0ca41d244ab9a02339413f8cd8842f084c10b85c883c7078c027439b811a474a127c06b06e1043e087848d2019012e4b8887312e6012c49e8327049e249c1cd8932849f21cc4b9804b127a0c9c4b8824f123625d42d692391265093e4b9923f12de17d4439804b127a0c9c25589708097093c277804b124d13be4b98975049e24cc7a9872d0c5e3fec277424f92ea246c809892712e20ac4114897310e60ca425e81d300ca093c34285cf12663b7c1a28f3689df47d44b744bd865a21e2255c933006e449c4ba448f810221ca21dc05b00c210ec180447f8776051431b445f86d20f5222cc2dd03a911061b4868a8813099c8f243eb8a0e141474f4209841240ea1ccc369156908663188612821f08647c340538732043c029411382261ba2127c59d1f9a1a3412741bd837a47f21edd1fd08bd0f660d1875e87872c1c14dc3d9152e0f0c4ae83db02c20574040881905360e2a1edc3c312ba0f642078a9687b32c0c52a8b070b5a2c1496087930e5a26ec31783d9247e2c048aa8f2687b32c1c5818a55160a0cec2ff81d911c90f263048292878713fc56a423f889a197c7a140cd958e2b0c27584dd128a2b044fd823f14fd02467fb8091019908fe52185ff06760b2c562823f11950be6304821c827304e48ac82f8875b08d43bf433d867a22943be88c6867b1d24453833f1121013e1e4833d009e250205bc197016d0ea685282e4874b16c41ed438b8c12114413a409181220792150cdf303710a767cd82a1053906de0db84a2800300041c5410f8002043a1ccc0010a790976000825c84230004108439780021e9a1c6c001102d0dd6000873686e700043d44089800202221b8c00123810d2e000909284b7) (ReplayFast.packedGroup 6 0xf5e28383d687d3404c07d43e384c2087c1b243db84c21e5a1ebc5051ac508c6269823109a10ebe1bf829a875308d4440438f832232c2125c1fb080214ea06dc0db04960ad21c3c609047d0e062bd924886e706e44d883e700510d0600083a8865729cc52584e714d106366ba818d1a4109c613884e314250a660be82988297052c09242f780f6234a179c5df05f2049216cc27505421442166c6130c0e22a215bd27d157d0a7e2b7880683b7181c7804169846625a413782ff04823fd48b581db069e1a8414f814302d21834304879d024a135c22b846f0862121415b82cd05b210dc1f582fd0d4a1ae40da832a85b312143e7814305b23d6c42a86a905fa06446fc42d98fba20f2166c043008237846f4850522410ade24287cf0f3a050c280804b086e0fac17e86a9056e3d6c02180410ed21c746f342b78fba1dca004c143098605fc39c8ce3197232540048cd682d3473407e82d10c3a09d40248169024a012c2f78386853f0b4430e860f0b05076e809906282d3076c0b4808d027d076e22381da853306540c88d1683b716640b18ef509ae44d40ed802884fb08ec210422f898e1472093c44d0c1216f47b2861b03aa1744169800d047e057c164815b029e08bc0ce827d099e049c24b885909660da4258861105d61264144835f06a2225c79986b70e4e3fec487915f11650a26161905e824f113430485bd1eca067430d81d5001a09f4267823f02be12540d190ed024e0a2450886130b3e0f1c1b38299213e47fc21c805c85330f1c1109133061a3c4c80a835e85130da4258848b05d60d7c2ac82c3128509f6304823f04a210c43af84ad03460172117c9fb118a245c45a833b0bfe244c79b872d0d6208bc0a7827d04021ca444b832124b62232117c9f7045d09f648b88c522be22d2139c30106bd09c650f84d9142d09ae7cf83890b423d643ea8410846b3ec432a4231899e19520e5c33b059617fc1184155839616947f88155046a0eb408c847282ab16947f8827104e6078405580ad02aa16aa112c3e1044a12dc7e5424d89c60672117c8d100f6244a116c20113a907b67308e7d0502355a0ccc2cb045a16dc0f68fa71ef2180c37a819924d5083e229836c840f0b343a240fb81f203ea102c61907c5080619d82d8837b06f4297402d805a214201ec3310079078e0c181e2838312bc0e041d78b0e081a0e4c1a1251d00062f58000838b0dcc41141a78b720a2209bc4b5096e01da07dc8a7116a0c9443d40f981f20c9c4cf40f9932e0ca451f40f7a0c609aa06cc2f301b2366c1788d7081b30bbc1768d6a819709f4102404f809e078c1a08299064e24ba022c6ed123d00b601683270646277a016c9ab06522ada008c01122360ccc008802d223626248704031892a14448f68356805b00442ed81a724950046018884b002220d4710814105c238441078ccb01b2060c01682f70d4e19bc0e2835917b214140d68e3701f612941b9402d906a00c44258e2105c2384410782dd19960364016804506b238ba022c14117b20bbc6ef90ed214a093407c845708f638cc71b80450a0a0802008c03110961a846ef8ccb106a0b847088e2101ee04dc1c78249002238bc14f80ca826f0a5c79740f78062212c41a8e2105c238446658bd90d4238540eb8e3706e607246ef82f1041e036409b8041020238d407b83af076a38cc71884891dfd075e6ef8e1505e2083c66580d9026e01040eb8e351f3609e415b41d78392083c1dd80f783ae0ff413c8f2f1c3500c62cb803080af1b7c02b4031909620d407b82dd0e0a00c407cd0ed045e4292018c17501ee212c38286a1030620d417083db0062471407c838105ba43b422b8553108e0d740a0859b038a19bc36d84a9223a342c4a8824d1e150e061c091c481ef20d41eb855506ba0e3c07b91c48703083c17083da840b39a413e8e0705e23a6207cc69b238a03e4176855481f30e0434d884b106a0b841ed91c5041e0b7438280f907ae43b41f4822f0aa6051417b86a30d4a18fc33a820520920d741c7824909550fa6852884a81f3060c07c90f28703212c41a91c505c20f6c10786a10c420f5c1c0855487b705d466843d782ea32ea1e2c2ef02710e1e2f1844504a90e0607c87ae857344dc88d85a507ee09a4870429b8556480a122c2d505c508de834907b08e108be246821c842b088c21a409981321de20e8c60904aa0be416e835e837b05dc0be8d80812f0a3404b419d9162067444b8907121616b40de88c112121e4c44381d1247e240a0e8c907121606f446092c10e5a18bc7fd8908833b067448584ff11b106760de88c11212241c2c8890b033a24ac190833f0b5a123c45882cb258217fc8af86090e621cb40a7823f0dca18bc47c838707860e042eb41bd9216267448381d111f206f403d88cc83a348f448541bd87c2126c46c850109fe242a050c609088a09d204dc2b9045e16944b48271015a078403b407f80ca1c24129407b837a0f1403d81d100fe195447489170c2a0f5c2d7859307d23f6c7a0809b0e46243c2a186cf0dca0fb41f885cb06de42a444782b1048a225c2da83511222181c11b84d7098d01fe0de807f07b601ec03f83e909aa0a6c0de83d70b5e0f142c984f31e82026c7ed85430e461b3c37283ed07e2172c1b7862b048a02842188c7680ff107414d81d100f606f42d783c50b26)))) (q (q (ReplayFast.packedGroup 6 0x373a039c35d00e617ac2f2826700420b440b7809323ca17c43b682df0236427404f80ef20ee3f042d5409f86ba01cc3b6835b055e104c1c1846d0602026604a87ad0e7e026204ad25700df03e497a809509a900862f883e105a600842678edd02be162c1b380d301e500862f883e1099a17c41ad82d30b160b541f084c500de43b408e927b00d60d74414802080df17c41f084c506ba0b4c2c582d505d60e44037809f01a60082037c06f00d603bc1d78288813f17c41ae807306b60bac1c887d107c20b4c2c5809f0bca04cc0e481570a3201dc7db839d0925055e169858b0be20204401835d01a604ec21b413386b64852010c073026617c42f285eb004204bc15f82bb2146055c02c84d103f61734235811b0ba6184a0abc4cf00420aec85182bf055601cc1ad81570536198c87690550362125c14b8081086e03e428387fa82af133c15d82bf06b6100c1bf82690cc643b40d84133804204cc15d90a305c60ebc82f413380420324097835b026606c487682e482670d6c2678059035d04be1ad8f1902a60b4418182c681e74a148ad407380e608d407981ef00e606742568127156a134c3c487a281e701cc050807306b6062407984490c1e09d2079c09f0462049204fc35b0b020d6c04f407386b601cc268812703de027e0ac8ef3063605847f3823903521e14097407380e607bc801835b02b2047478c81530f0901ce0ce8133013e0d6c304818301e601cc304835b07e6017c85787ad10120cf415d83e906764c1a079d0ed04aa04745df8c57186a03cc1e24133813e168c1ad8877156a1144404409f86b612cc2588301001a087c27e8753035e3e540a7905d22d621dc04f84aa8247065c6aa4095840e0c942dd404f89223c4420640458922128478e400d85d6091408e807305c617ac44a82fb21da0d6c43c8095008a20d4006819d215e2022022c35b0c42048c0d48501009642bc1ad87ad1012011415d804e824717ac00882b9001a20240ce409585a643b41ad8095045e193a04ac5eb0be243b41ad809505a608ba04ac11d00d601cc17d90ed06b6059c09180950506049437e90af0816219c0c982ce81a707348574091875a25a2047c0550306134422a825906b204cc05b405b8bb6034c0fd80038d420c84001827d00b602dc048808f0ace0112048c0b70642039c3e5804505763cba02dc35b00060c8413e828d00b5023e2ed881d103626cc10585a50121016e00185db064209f4350805b13662074495804502ae062a02dc32104fa000c02d892b036a011202dc5db103a206c4be820b12d216940eb808f00b602c4268428d8bb6166416884d109a60c742378577053a0a3213ec32104fa3f1c1af427d8d5a0c8404680fd02ce0c4c7ea40038642176c41a88eb011a03f4001802902ce09f41908552818b466406245539faa1ab20b8c17122c60b6219fc3470686265219bc79f066e1eec19f87d2866f1e7c1a283370fe514ee1968ab0898710a42138abc874f16442ca833313c50c461888b2b098625fa01fc03f074d14be4f784e313d10ff61fe86d08a170084155820f09a2456a284c50515ce2cf226fc3250ce113664c0841d830e139c0254339884e061a17bc7a51ff641141938979124247d44a04187830e256216bc26d0a01061e28089571262061c1368924830f255c4aa8591030e24ec4618500830f255c4aa861d05a224c47a9872d0c5e2ccc4a682f90d9906160c381850af1061e6ea81871a4d095e2b28666849b095c12d816880631074304803083df09340f7428383e601ec48a41f38a0213ac0ce41998dfe3b7c96084dd115d01ee12681ef00be22dc16581f3112e0cf416b84df024e1404284807b0a86243c0cc828312210b5e17b891683e7017c45b82cb049a07bc0ce891705ae244419c888f03e6003426c4339a47e243c2a2833885af142c02f88b70596245c00682d705ef07cc44742d785aa0b4c2f585bf05ae0bda285c24d03de067426cc3c909b1142603d9204840b142c10244ff8b4a3fc4300802889f30ac429888de849b0934956819c89ef02b403b44e98a1e11ca04cce7b0132460c679436785aa0b4c24a83670b990cc60bd873880631874198803080f722dc26f861b0666245448b807b0672234c2a1854507c224443038f0d0c26225c2c185f10ba23fec38d8ef9244d0ce60ce8915122e17d419c88e089bf067426cd26d120113561a2860a868329f454284e71501052685282e5068205248fe44c389be2cea25fc55d0ef512be23580d70c360602179c9cd09ba278a15bc5e50c1e0bca0abc4e909d60ada022c157008912ae45588bb11c2457c44b44a982f632d21f8c2d30556134a0f2c4d109a6112c22485a5075a07921c7c4d11dce134a09dc17f07e1008e283886e803f007c011813a8317062c1c744a58a0a370a24dc9c90be61db21cdc61b04ce0e6c0b344998a123a9a247ca9309c22a82244cadf163904b68e783770259015e0a2821300ad11ce4cd89a109ce2662200c4e7080111c652f84d914cd0186282806087530ea443e424b8496272220ed1cd02ba0e2a018c027003e00c20f0cf8f0ab607848be440189c2271a1fec70712d90fde25f85bc837b06f48ee84a287e314140be8caa865f05241a54205887e17e41024225899e0892033c34d065e019a1abc02906ae1eda098c1311b7d0fb64c285c51239) (q (ReplayFast.packedGroup 6 0x654697403b807600f41a68fd2807b00ec01e833306bd00f615d918080770ccc30e806701ba058c0b2803b007a13ec30385c10499062e30781d482d3065469187eb1a3103767fa831306b60ccc012861d02d2037409f84d105f213c20c3cf6f0bfa03720bdc35104e5059e2fb84de816f02dc0d680248247009409191f90392176c07e81b682af05f40c64141a3a620a47b74079832a34740bd8c9080bf08842ad404d86b201e2002c02500be0d3c0028335167a29bc4ea804d156100161a78351066a16b449580810266001423989a70ee2263a002c5910b5a00143058a3b056217fc12183b10786150c023413392560f2a02fc025069e0d441ad833506b2017c03d92f50282118c02585910265050673780a10b22050423989af0a1e26520a0c5910c4a1c6c77c87230dca1a240dd81410c161fcc3f785b109de085c215882a828308ac37d828e8143278c51a8abb14f616547d486b50dca14c457c405f869e0d441ad83350142017c0ab8595028228fc7ec87310dca14c454841418b2a017c2d6822b02ce39bc39985d90282441c3e487cd116a1bfc35481bb0b96085c3ed41678b2a0c8c0f78897024e066427c415780be223423989ad132617fc165915f02ee414202fc5ad0b22017c2398fd90e621cb4372862f0a62498c59983a9130e268a02fc5ad000a017c1948507015d02862d6834f06a20cd405084730562061c30540a1869e0d4419a8fd90e5a1ac431780a10f4a055c0b382b1223e182a0b3c167135902861a78351066a02840ab818b135a0bcc4c9915f029e0e1c27189c483170ac4191860a82af225c158888c81433f64396862f02ae062c29480a1024e06ce26e888483174114273858883130bd454641579fb21cb431781ef064e41140ab41538642054c2d681790562182c1318187800a27b20bcc4730bfe3f6439686b102ae07640b3cfa91325055e27189a482a70c8423183a7009604ce3d2871b1df204cc274899482670ac4115830513dd012e97189e2804b00b436880250c1210744a082d10526106a012c025009613642c8841d1272054c4b080470a02150c09982f682a70f241648609089a16f426c841d0bee2ccc38d8ef91e86053c26f892102a61a4c49641538096136420e923f12f2054c4bd8f0d030e3d044a5415389b22ccc39186e50672153a099c7230dca04ca0a2c44d14062842099d271030d04be19f8472817b3fd400d8785025e039c05e412f865a04ba089c1bf0f9103e60c1811281ef0f9410740a1864a14f2018c45913ad00b6018802d09e613745754047895a2ad2018cb3b005a136c57b402d805a00c417f81b2806300b40d980470062028458d8b3b09ca25fa050c0f90062226413681ee808f02840188081008e03e444c81cb00622c6c2708af6808f00c402340a1806222640f78327008f2a7c91d8ab8805b2264050896b005a011c44c815302f100b60168aa5014225ac01880f9069e404c196916b097a429407b402d805a0bfc15e8b2a805b2cac07c82cb00622c34302921f0059028625d8b1e808f05145524031826600c402380a10a81051619388fc8267011c55280f911322cac13688fc808f03e4099812713f622640238b3b04da2ab2023c14513f607047d8844d0c3618240fa84ad02560e1c2de82d30a8e184c2af83c71eca17ec218804703a210dc02e830110e105164fd803111322c2454c826d024d04ce018813307862c24275895e826712b43af86a11f6218242fd861281f329e41b08a6a805b00c42a088991e4e40e4593802d159100c6018813309c6055c0a2889901f20c9c0d940f982ce03e40938157828a2264099818903160c9c0ab418b884a00c20c4c0f9006222640a984dd02f323f419489ca82cf00c409991a301f2051444c89fb153e0c9c479414582ce04cc44c8031206e1c6c76f814502f23d4c26e8a1c82f30dec01841458266404c0bc814514c505e60188899039610920b3c1331132059c0e581b282cf00c41b0813282b318241e4835f004209420abc4f50061051609984f3149904ce07c813302a62ae444c8915064e0ccc2fb8a790a26496c5194133913217dc4f08133163629e40a28ab9064a08ac217871b1df21b9c0a78387255e2caa0a2c133163603e41a782d1065a18241b1413381f200c423d8133157227ec2ae413393c2245444c85f7006210bc39086d708ba1c6c77c87230d1208ac192843f0b3a115c30a8a790596081480d86e716862bc40bc922f0a7d03e609980f9107e00c2099c03109d603e607c889912fe0b5c49a40f983660c42018c8990bee067407c8133009615c459d8031155a0c9c1d941338266067444c81b3064e29ac7b5900681f3067444c89d1207e1c6c77c80f9028a2cec77581b2828b03e4099c183062103e607c8a23113206744e8859d0bee012c2b88609167604cc58f84f315d504ce44c823f06a6053c5358627155903e644c819d13a240fc38d8edf151e2cea076cee503be3e7c11083890b4203e484d847908960f4c1558f59082203b4414807681f33b940ef8119055609aa016c02d044a12fa016c0a1088a0e24772802d0c120e5c887402d862a0e242d0802d0a4a3b94780847b1dca3e7c110838908ae12b4887838502360b8403b8c25187a31045fc80cf006605141db8043041103ce010835e81df15fc8c78613078e078204fc5070a0a) (ReplayFast.packedGroup 6 0x1f68b1851080db0144013803900fa10c441d905b233e44dc035806d04f6020c0ad80a3025602040be809e810720ec0128187010501b6028803900fa10c441d919f0482416c067806d226e02240488027088e12b423480b380a2200c01c883b010e009c30d916305b206c40c187f106a218443e384230f3a02cc72c8d531cea06b406a40b38fbe1fc417e86a90d323d6c3eb817d0c52347c42d8d9c813b3d6c2a5854d151a0c9c59f4091a3ba20ec3c6809d04f502260138447011101f6013844700fa02263b680b3004e014430d82b704ce13ec7d6407d883e009c22380510c3602241c6861104f604f403e835f06260bac93f89bf21a23c5c6f98081034a0d44213842d00c210a41f584230fea084c0c7407d86b606f403e82eb137e434478b8df30102023e21480cc8113009c028808906b606f403e82e5008e179408491fd0292039c09340898072014420f835f024244dc20f817d0a0e05a401283d90ae101464e4802700a2135c05c824a80a300e44e481fb004e111c14a843d1dba45ac17285e506f20bac028861304f604f4290866515a2226c120865901c20ad40ce8035118618b2028c1fb096a12dc3088953022a113a013c039004e27240fd84d109a61014125840705ca0b4c12f82eb0c22113c1ed8114804f02240c1916b05ca17ac2f2819709a60144002835b004d0146172916b021219fc044835f05ca17ac8b585e5032e134c26882eb0be214740cd861104be18cc1c182890b461a1a01cc051007202268b5808e80730b942f285eb05aa45ac0c18051032e13442698039000a0d6c35d84ff004e0df40fd825f015a04da01cc03900a20b948b582d50a3900e602882e50bd645ac2f2819709a613442f882d50336184493f838f08ea18cc0fd83fb0cc600e40d1835f22de0b1421b8215246e0202028c05105ca0b5417585e501220e1c04481a306be0564010910f025626fc0cd408980a202441c382e50bca17c42de8f6502ca0bac4fd861b01ea12743af80e7073e135c1a885c101110246028808105d60b94169809101ea048c1af8103098d048e010871482070b942f285f10b7a0b4c0c1800506b60d4435d81f9030613348bf81a50a0e110a07ac05105ca0b4c0c1876d03f613b418380e7000a0d6c0d283510d7607e42ab856905e203d409c40e785ca0d7c0d880210fa2039c26b8137029a04ba048c05101020b942f2861b065e00040a48125012207ec21b81a301e615aa048c3f5086d01460128091020607ec2ed805104ad040e0918091004a186c2608f5723a602342ed84ed033e040c2514123812200944e4876d1eae176c8e940918c12186c00e81230eda126c048876d0bb646d40124123803a1134304861b028a06cc0a084211be60b6409182e505aa024c046835506b6049c3098539208e0a9a0a0c025031a03741898049017218e44de81408367186c04382d881233dbc035803b22c1009e13380590812024200fc027003d065e4e484090ed903160cb80c4825b04b448e41ad877a3a8c1da8e9c833b130c56640cd819a138c2708abe8333224c5064195891a122c07b816483131f8c03d41658c361304311415d804a01ec0b88087011a262a01bc02d0c360074012807b083e00f42ed91f9021203f41c681170a0e00da081c35902e102e605c815d07f902e60ae801d0982040c05c801d02ca186c30482d881730074012807b0c360d540f1860905b2021c04680b908b201e2081c15d004a063400e84c1099e186c20f860905b205140468189238e0114081860914220f84150842107de103414d86130b4a1b2c95f829f06ba4a520c6c34d01b906260ae801d004a184425984b1005a41cc18083ec82bb057403d8183099e107c0168609031200142a384af0c2212cc25886bb09ee04820c4c3c9059246740af861b089a1824288802d031a053c4fd841f06be0c841b4833307320c3422c904b0b3e124c2a1909f027a089c2d181c923fe029440880130f86174c1518203031e0f0c083873f0bee413c7f2882f0c16062451d418f883e10ac1f5869f1e3d063601083c882db138c13189e882cf2b5c5498af902ce26da0aec507010104be4fd82e510c617b42f882d505a647f421a815f0ba61722044c4070111049e03d802523f241cc14c839a81bb006c093818306ba08ec8098fe91fea460411e838b01ba13c2093c183003901f619a901300fa049c8c0835e824f01f404683350476049a03ec335047601f4012815d024f404c19a838b017901f68098335030601f47b7835f1fea1e1203ed01300fa251c093812f065201ea093c183007503761ae9099214602e60c1807b007a1a840c7407d817228d41a18a7a80f700b403e81f300fa01ec01288f709ca067203ec07b03de27ec03e407b81ba18240b1807b01ba049c0ce84e711ad058e1a783f281bb0094304819d050618741689013065a45ac1f982f90792225c35784190d420d6c268838b007602346a882b10366223a062c1911c0902e61a4834713d9023e0b5801c80cf0ccc0f383150b1e0834006909f09fd016e0c88195191901361a680c4803b106c00e80b90099007600e84cd089a145a026c01d136200940b684cd089a132430d81ef011e016a00ec61b004a02e403381ef003a02dc0b6835900b50076033802500a20074026406783720f9c24a861b05f2467201ec1970322))) (q (q (ReplayFast.packedGroup 6 0x96402989c3106a21ac28f806704aa15fc127405f83060d7c00286090236111408c846f009a0554051849280730064304801f070e009c30982230072014c08d846f086a03ac41a4053a1da1244265831680730f34290803904b2003201cc11b08de03b44a98834802b0064304801f070e009c309806d025243b40a384451fc2134c00a803900a60be4171857b0b0e3c0402f835f07c603ac13082ad01863c0a02fc183000a40143d9805e80a7007c0018019070e009c8768fe109a6101c094811f0c12184c2a1847b030617ac16482df05a63b9410c91ff00e602ac80785e70b8203241ca8053035e0cd403a807d010602141938508810b2a3430186f11481020e3058327146a1bc4516407d817605dc70c869d1c2501d63e18437017607b428d847d1ab2398c1408e7e80e7060c02ac005090d00e60c1804d081a088c3d88f12802b060c291803906ae00544be805505f101b600c806d088a0964925883480db0064304801f070e009c24b40558042070a01cc0a9017e025a013c4ad01ae009a010c00521460d7a00cc1830006007c01085df0bc6181c30788951e02049400c803906be00144be805509a6134408c846f055613fc1b6918b0b82084202ac0030306007c01085df0bc6181c307889500720d7c002897d024a01b402a811906e501b60018183003e00842ef86070c1e225401c835f000a3c0400c8125214a020407e81c7034a170412d8505001101464148431099e047201ccf01003242941ad927a80330d441af82bb024a020485281b11dde03f40e3826900320ffc21840218102007c852800300420d441af82bb058200e4019861303620a5c0718019803210da01dc0b9011d006607d8019031100e609280e510b2009e4e181808043007c85281830042009c0a589c3024a20d407f81810b0618441ea84b505a600e401d835b05860aa201dc2ab096a0d7c00292a9015a10e201cc83512a610cc4e04033a0aa035c30d80fe804f007c01090a50356060c013835f000a25f40108081003e12bc309803305be012401c804d103a206c4b485e903ca114c2814039810a0fd41fc801701621e2c0ea4033803e009c1af90a503060014010924b04dd009e010801f214a0d6c05b4021803e42940139061024a184c2378033079a134426b861b007610140ea80210061009e00f81830006009c01c8033225a45fc30983d1215e01361af8005006215cc32440398306052c092905d00720d7c002804d12fa131a026c0fd04ca016421d8573038900e61e782c300ea13f40398302804f000c00f80270072052c092905d096a0e8400f814b20ba049403485bd1f5900e60138081003e4294019912d0286184c24f83c70072186c0ea839707d61acc01d8241009a0d7c03081a501be158415a818f07ae14141408e6a809b0084161811b09ad00ee0c1800503620d7c3c288368073009c001801f225a184c02c913c804f007c07e90a50306000c0138033038e0db40b2826509a60dd42d280050a39009e00f80fd01024294001814b024a41740348611096a009c16981f50cfd009e2e48087011a2084433841305860d6c10d84290196025414389e68007000c01c91b302c6009a01cc0030c3a007c01286a1031a00e416882f904aa01ac01d8fd704ea00cc09f403b800600e416884188073009406e80390626007201cc0030c3a007c0888125003a09d4019c46710a5000e00f85e50c12181c307860d1faa42940a1800300e201ac0ff8027004a0374019835b063a013402882331fe6095c3ef81850cfa1efc1e080390baa0efc17881131f3100ce30485e51faa009c012800300d6007c852803b1fae45848e9817f00b5000e2f28fd50c12000c013c34f0179000e00f806d20ba21e403e860d0c1e009c304812508de115c85285e51faa187401280dd06b61e740198003010500ce3ef852d0f7e00cc0964003804a000c4de88890b8a06446ff4083804a247400189bd1d2a10dc75c8485224101f61c8835f069e00ec3c78fb1233d01b6207801c80a300943c185db063100e6361817702ea26a2017ca3909c62902014ca7b09c62972013c61303b61f9a00fc02700a201b401484d70eda467c017801f098d00be01c806d0052135c028876d20b601ac89b80251ede055a014c0390106009c05c807d00520144260916b005d01f61ff8407107500be30d8df305ca05740b881090e1a043c8fe8277208e116a014c051004e020c1f0806d0c36056c0af802f0112007c014807d015a45fc202850b05ca1ffc2f291fd0a6a03ba03ec03900fa0204017813a8113060c00280f305c901f6017802700a2020c05c84c107c200e430484930a8e167c0b2807d1076034c1af407d87c2186c03e80ef0ffd01f68c1835e805f0144013815f0306020c260861b0072458c03e8089096600bc20281950122446c00281b0812302b48e88532805f0f842608fb70c3605840af8291030602e441d83fb005e06540f580f71f82040483b80d30f023e5406787df000a09bc0f3809b23fe1f1c18387fd0121022601383e100a2020c260861b02be01f47db80b900da00e425c8089105220ea048c84105fa0274354408980da009c02880830982057c1758efd0d1602e48bf84811e060e44120835f034a1f0c0594083804e01443b68087226a1782036c051004e186c223806d099e1db423b808706fa) (ReplayFast.packedGroup 6 0xcb419089e3135e0e9c4db8625059616bc2139034801b000c1908595001a006431287230e361b9477c813514a24a9c54940198b2a2aec53d8af907ba4a9a006c59500060c840068019147e08ac00f9271149d007e38086b106160b241e484dd14c9006613184e7152100362ca800300160c8431287230dca04d44509261083e003413183410f4602e4544400d946e189438d8ef90456137418582c90792291a004c003000e0cb4199814f064200240068a3b14de29b411590430e363be418582c907921b52006c0030642053c199801f065a00242ca80070732150c005800d0b5a08040999043151613cc0d3861f15450036190853b06122cf2004c473045a269a003c003003e0204010800d000e0d74401832d0666002419081b122360094014852f00320ac41d28471048e21b405c8150804b000c19980071006007c0d8911b01020084006832d06ba00240a78321004a182c3bb85b104520ac4123851510da081c1a286eb01720e92012c59504024a9c35b87270c4a012c050400d866600342394021800e1844001835d0c1e200c00f8081065a0ccc004814f064206c495c911b01821a1c0808f8902b61ed408b81c7052213040b282c905b60b4c7db8021004a02e426785a1109e00bc0138473080208044db4027805e009c40785c324724a9c0b386b709c21c9c3d28488805f2a1c247402780520cac2fa84df005d009626b810d0b4d008634380030a4e008426b8393026e00fc2e74021866602e4267840d0882013c1b782e903fa1fe4239802906561c7c2fa854509be2a3200cc4e313d21e5451c400d865a0ccc19085bb02f2278c4ca89af074e143a003c01f0102000c196833306ba00240a7800700ba12948d4824702a6003425481b10a1a03a4071907702620b34241802701f2297451c86f708e5001e00f808100060cb41998009029e0c84003800d0b76081c2ca86250e461c6c34486e51df200840e982e723fa150c129852f254e182a006c00306ba007c0d08333227201ac8b087bf00e2002409e8081065a09e485582a307020b34052860d094207dc29b81e9061e20a4263806107d600ec00c82b4800f007c0408003065a0ccc0048321029a06c488d800705ce0b5416991fd045e14742a1800d004e11cc01485950c4a1c8c3728253026a009429188110076171a012c0c1033100360528fdf0182148a003c003003e0cb419980250c26181c780801f00060ccc19680250c26181c16d81d30362446c004813d01020d74190879d004e11cc2ca80290c4a0034391802b000e1a24379832b00c600c4927854d1e4241dc1f5400d80060ccc004801f010206c488d802708e60cb401286130c0e42840e9814d029e0c842c886250e461c6c01586890de63be401080c10d0e204403b800d007602bc01882b3075604f47cc8505082900c63e292970fa5009e06c8505066100862dd80650041009600182db03a602040a783210a86183401385bb040e1654312871b1df20092013d2b90362020406080e31f120a443d140258b7601fc010c60b02da08ac37389ee803f009406e842100060d74004801f0e1e3dbc0e48fc300e2024c14281e300f1007e01280dd02d600f48fc810b006e1fa40624015856611ca004c003065a0024001833306ba0b7407e814f06420054304839905260d642a1826502de0164046801f21da051c10e812b07021ecc01087010062009c20f80f10a460e8a018c5950b220bcc4e940218c5e00843d28106804f105c2e340218c5e1e94103850518a5007e07e800305ba0054304829302d60d6428e4015800642941ac8015003e00f4012401f80060d6485281b1002b000c1ac90a5001203f48fc851d0102005422384c120ba20a43d14015800642941ac851d01020ccc88d835d05c2003402880610a0e005423980198a0a34341248e4a802b0fac02e82ef0a0a382a006c36b0f450026001836908be01a4401912d0d220b842d9835d0f420d741ac8611031632246328bbf186a307c62b83b90082219406f882c8007003400f80090006007435080250b1a03f432791f9002a04940c991b500d2183c1ad8031036a24aa00ac0fd23f2193c350802520aa050c8e991cf007a016c1ad8355130a09e406d400d8012007400f80090d42009400180fd02d647e42268609027e00cc8e340098006007c00c8609002a009c01c802110b243b4309854300121194157800d0722219c209819d006a18b419380c6801343b442c847b03060d7c1a88547034a127c13284d10f4600243df85dd11b9008601c8027002a006430481830006007c08d84ad088a011c24983c7008a021c13280210a8e0b0c1af404589260f1c0bd854303060134157835b04460b0c3ec8045125601bc02e404588f6060c0228ea90932077423e4045840e105c0684039804e005400c86090006007c8308613079a00e408d846f00be05ec157835b04460b0c1b2809880731824830861300a6148417185f1008a124a013c0190306007c0138609095a01b40234027802a007c414905c802b00643048183003e0e1c01386130072019c00a83d100da096483c883480db0f4408d8445046e114402640678b0a03fc0338fe107e20872033c58501fe15f42ba818321da096412a8835002201ac04581a906e200841ad83df09fd00e600c8609003e0e1c0138613030600e41af800500be)) (q (ReplayFast.packedGroup 4 0x260018009000e0d6485280b68013000400380030012212c1ae835900360ccc14582e7108607c41098013027a154417e86ab002a158c306838d0092186c5aa84d108ea18cc1c183fb0ab64afc3e7886f211e0cdc23f40158aa2210c41c86130c0e3c04015854900860bb400a83768027001c004800d0102000c1ac81f100020b9c1ae828b0666212c0c5860f0c2215ec2c3861b009213447cf8f150a920a9413f8270801f00140d74009801a060c00380550666000a000c00d0306001c00183210bd6179416d82dd05a20b4c1ae8333000a007400480810002446c00781a900320d2c8fe838f00e201ac2a183f7016a3fcc12e803b080e101414285a902e614ac1038013014d00060048003001a060c199800505ba17942f5800700020cbc30881a902020412000c00d0012020400e800303060ccc00282dd000e47f400f803b10de20a4071800108c1007e006800305ba001c0048081003a1344269847507f6008a004c01d00060d7416e800708f6002c12c8387221e04f422b84d3071e0fec2a8886f10861d941dd8008803b000c00681830666001416e8007090e212a00cc5e50bd60da4197400d800e0072004c6df094d001e001835900060ccc0a78321065a001c1cc8543001200342398019040226b44d18591256a189200cc33308e6) (ReplayFast.packedGroup 3 0x3d802d001a002400085e30bd2001c001833303060014040800b214202dc1a5806b214a06bc88d80e30045002e2f185e9065e02da004c001001a001c001844504b200440c18333001d000600680070026000c0c18333000a06bc00a80030012002c000860903aa124c2868016802b000c003800d0012002c000860903aa01241ae83330306001424382590382011c22b827508f600541e880190e7e0e04060843880331a3c6298057182100562c3857b03860e0c23781cf063d004e00080090c12075413a80030016001c392835d06b20ccc1cc911b0702315c39f87d510e9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23983 : (runProg 6 (evenMask 217) (s23983,get4 s23983 0) p23983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h16 h46 h47 h64 h78 h90 h91 h96 h103 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u124 (R u96 (R u90 Z1433 90) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s23983 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4514 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z969 u91 91),(R Z5234 u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1965,Z6426,Z1965,Z1965⟩,⟨(R u57 Z3013 57),Z7252,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4758 u78 78),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1135,(R Z5525 u112 112),Z1135,Z1135⟩,⟨Z2198,(R Z6674 u46 46),Z2198,Z2198⟩,⟨Z3503,(R Z7648 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4882 u78 78) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1450,(R Z5768 u112 112),Z1450,Z1450⟩,⟨(R u47 Z2423 47),(R Z6852 u46 46),(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3827⟩,⟨⟨(R Z677 u46 46),(R (R Z5056 u126 126) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1746,Z6062,Z1746,Z1746⟩,⟨(R u117 Z2747 117),Z7059,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4581 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1012 68),(R Z5292 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2032,Z6486,Z2032,Z2032⟩,⟨(R Z3180 u64 64),(R (R Z7349 u46 46) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z250,(R Z4778 u78 78),Z250,Z250⟩,⟨Z1175,(R Z5558 u127 127),Z1175,Z1175⟩,⟨(R Z2263 u60 60),(R Z6737 u92 92),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3579,(R (R Z7719 u46 46) u92 92),Z3579,Z3579⟩⟩,⟨⟨Z514,(R Z4920 u127 127),Z514,Z514⟩,⟨Z1500,(R (R Z5821 u112 112) u126 126),Z1500,Z1500⟩,⟨Z2602,(R Z6897 u46 46),Z2602,Z2602⟩,Z3876⟩,⟨⟨Z742,(R (R Z5101 u91 91) u127 127),Z742,Z742⟩,⟨(R Z1813 u103 103),Z6150,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2785 117),Z7108,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z4198⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4665 u112 112) u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1076,(R (R Z5430 u91 91) u127 127),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6552,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,(R (R Z7518 u46 46) u92 92),Z3372,Z3372⟩⟩,⟨⟨Z315,(R (R Z4819 u78 78) u112 112),Z315,Z315⟩,⟨(R u96 Z1216 96),Z5672,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2328,(R Z6768 u92 92),Z2328,Z2328⟩,⟨Z3633,(R Z7783 u46 46),Z3633,Z3633⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4978 u127 127),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨Z1569,(R Z5856 u127 127),Z1569,Z1569⟩,⟨Z2665,(R Z6921 u92 92),Z2665,Z2665⟩,(R (R Z3990 u78 78) u91 91)⟩,⟨⟨(R (R u16 Z781 16) u32 32),(R Z5158 u112 112),(R (R u16 Z781 16) u32 32),(R (R u16 Z781 16) u32 32)⟩,⟨(R u68 Z1848 68),Z6226,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R (R Z2857 u103 103) u120 120) u127 127),Z7139,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R (R Z2857 u103 103) u120 120) u127 127)⟩,(R Z4334 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4714 u120 120) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1114,(R (R Z5481 u91 91) u112 112),Z1114,Z1114⟩,⟨(R Z2162 u46 46),Z6610,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3427,Z7591,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R (R Z4858 u78 78) u103 103) u127 127),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u90 Z1331 90),(R (R Z5724 u103 103) u127 127),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u47 Z2406 47),Z6823,(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3732⟩,⟨⟨Z641,(R Z5020 u127 127),Z641,Z641⟩,⟨Z1659,(R Z5986 u92 92),Z1659,Z1659⟩,⟨(R u53 Z2724 53),Z7020,(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R (R Z4043 u78 78) u126 126)⟩,⟨⟨(R u90 Z901 90),(R (R Z5189 u120 120) u127 127),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u117 Z1905 117),(R Z6358 u92 92),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2936 121),(R Z7216 u92 92),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4393 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4526 u103 103) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z978 4),(R Z5260 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1971,Z6442,Z1971,Z1971⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7274 u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4762 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1150,(R Z5534 u103 103),Z1150,Z1150⟩,⟨Z2223,(R Z6696 u46 46),Z2223,Z2223⟩,⟨Z3531,Z7673,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1471,(R (R Z5785 u120 120) u127 127),Z1471,Z1471⟩,⟨(R u16 Z2472 16),Z6863,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3832⟩,⟨⟨(R u16 Z708 16),Z5063,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1755,Z6082,Z1755,Z1755⟩,⟨(R u117 Z2751 117),Z7066,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4166⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4601,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),Z5298,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2044,(R Z6502 u92 92),Z2044,Z2044⟩,⟨(R Z3233 u64 64),(R Z7358 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z258,(R (R Z4801 u78 78) u91 91),Z258,Z258⟩,⟨Z1179,(R Z5566 u112 112),Z1179,Z1179⟩,⟨(R Z2267 u60 60),Z6742,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3585,Z7736,Z3585,Z3585⟩⟩,⟨⟨Z532,Z4931,Z532,Z532⟩,⟨Z1520,(R (R Z5833 u120 120) u126 126),Z1520,Z1520⟩,⟨(R Z2610 u122 122),Z6905,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3880⟩,⟨⟨(R Z752 u80 80),Z5109,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R Z1817 u103 103),Z6178,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2806,(R Z7114 u46 46),Z2806,Z2806⟩,Z4214⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4671 u112 112) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1088,(R (R (R Z5457 u91 91) u103 103) u112 112),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6570,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,(R Z7542 u46 46),Z3378,Z3378⟩⟩,⟨⟨(R Z330 u103 103),(R (R Z4838 u78 78) u103 103),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1235,(R Z5683 u120 120),Z1235,Z1235⟩,⟨(R Z2345 u111 111),Z6774,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3641,Z7801,Z3641,Z3641⟩⟩,⟨⟨(R u68 Z581 68),(R Z4998 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1573,(R (R Z5868 u126 126) u127 127),Z1573,Z1573⟩,⟨Z2670,Z6965,Z2670,Z2670⟩,(R Z4010 u78 78)⟩,⟨⟨(R u1 Z814 1),Z5166,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),(R Z6250 u92 92),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2881 u64 64),Z7146,(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4361 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4730 u126 126) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1119,(R (R Z5488 u91 91) u112 112),Z1119,Z1119⟩,⟨Z2173,Z6630,Z2173,Z2173⟩,⟨Z3456,(R Z7601 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4867 u78 78) u127 127),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5731 u103 103) u127 127),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u47 Z2410 47),(R Z6830 u92 92),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3776⟩,⟨⟨(R Z647 u78 78),(R Z5029 u112 112),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1694 65),Z6002,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2732 53),Z7039,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R Z4063 u91 91)⟩,⟨⟨Z913,(R Z5213 u91 91),Z913,Z913⟩,⟨Z1924,Z6374,Z1924,Z1924⟩,⟨(R u121 Z2940 121),Z7222,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4406 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4546 u103 103) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),Z5271,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1975,Z6460,Z1975,Z1975⟩,⟨(R u128 (R u124 Z3095 124) 128),(R Z7316 u46 46),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4769 u78 78) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1155,(R (R Z5540 u103 103) u126 126),Z1155,Z1155⟩,⟨Z2235,Z6722,Z2235,Z2235⟩,⟨Z3543,(R Z7691 u92 92),Z3543,Z3543⟩⟩,⟨⟨Z462,(R (R Z4897 u78 78) u127 127),Z462,Z462⟩,⟨Z1479,(R Z5796 u112 112),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6872,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3841⟩,⟨⟨(R u47 (R u16 Z712 16) 47),Z5067,(R u47 (R u16 Z712 16) 47),(R u47 (R u16 Z712 16) 47)⟩,⟨Z1763,Z6114,Z1763,Z1763⟩,⟨(R u53 Z2755 53),Z7087,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4173 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4620 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5308 u120 120) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z6514 u92 92),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3339,(R Z7373 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1186,(R (R Z5571 u112 112) u127 127),Z1186,Z1186⟩,⟨(R u124 Z2276 124),Z6748,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3591,(R Z7750 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4955 u91 91) u103 103),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u90 Z1531 90),(R (R Z5842 u112 112) u127 127),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2635,Z6909,Z2635,Z2635⟩,Z3884⟩,⟨⟨(R (R Z756 u80 80) u111 111),(R Z5134 u120 120),(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u4 Z1827 4),Z6198,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2810 53),(R Z7123 u92 92),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4249 u127 127)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4678 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1100,(R (R (R Z5463 u91 91) u103 103) u127 127),Z1100,Z1100⟩,⟨(R u121 Z2125 121),Z6582,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3412,(R Z7567 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4847 u78 78) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5696 u126 126),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),(R Z6802 u46 46),(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨Z3677,Z7810,Z3677,Z3677⟩⟩,⟨⟨Z602,(R Z5004 u103 103),Z602,Z602⟩,⟨(R u96 Z1587 96),Z5957,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u124 Z2694 124),(R Z6978 u46 46),(R u124 Z2694 124),(R u124 Z2694 124)⟩,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨Z859,(R (R Z5174 u112 112) u120 120),Z859,Z859⟩,⟨(R u68 Z1863 68),Z6270,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2916 57),(R Z7159 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4740 u78 78) u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1124,(R Z5494 u91 91),Z1124,Z1124⟩,⟨(R Z2183 u122 122),Z6646,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3472,(R Z7634 u92 92),Z3472,Z3472⟩⟩,⟨⟨(R Z384 u80 80),(R Z4871 u78 78),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1349,(R (R Z5743 u103 103) u120 120),Z1349,Z1349⟩,⟨(R u47 Z2414 47),(R Z6837 u92 92),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3787⟩,⟨⟨Z651,(R (R Z5038 u112 112) u120 120),Z651,Z651⟩,⟨Z1720,(R Z6016 u46 46),Z1720,Z1720⟩,⟨(R u117 Z2738 117),Z7044,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z4101⟩,⟨⟨Z940,Z5223,Z940,Z940⟩,⟨(R Z1948 u46 46),Z6394,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2944 121),Z7229,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4418 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4564 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z5285 u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u47 Z1986 47),Z6472,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7338,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z228,(R Z4774 u78 78),Z228,Z228⟩,⟨Z1163,(R Z5547 u120 120),Z1163,Z1163⟩,⟨Z2239,Z6732,Z2239,Z2239⟩,⟨Z3548,(R (R Z7701 u46 46) u92 92),Z3548,Z3548⟩⟩,⟨⟨(R u90 Z476 90),Z4907,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1496,(R (R Z5801 u112 112) u127 127),Z1496,Z1496⟩,⟨Z2581,Z6889,Z2581,Z2581⟩,Z3868⟩,⟨⟨Z716,(R (R Z5091 u91 91) u103 103),Z716,Z716⟩,⟨Z1787,Z6138,Z1787,Z1787⟩,⟨(R u53 Z2759 53),Z7097,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z4185 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4646 u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5422 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R Z2081 u103 103) u112 112) u120 120),Z6534,(R (R (R Z2081 u103 103) u112 112) u120 120),(R (R (R Z2081 u103 103) u112 112) u120 120)⟩,⟨Z3353,(R Z7393 u46 46),Z3353,Z3353⟩⟩,⟨⟨Z303,(R Z4814 u78 78),Z303,Z303⟩,⟨Z1209,(R (R Z5583 u120 120) u127 127),Z1209,Z1209⟩,⟨(R Z2290 u112 112),Z6759,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3599,Z7761,Z3599,Z3599⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4965 u91 91) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1565,(R (R (R Z5848 u112 112) u120 120) u126 126),Z1565,Z1565⟩,⟨Z2649,(R Z6913 u46 46),Z2649,Z2649⟩,(R Z3977 u78 78)⟩,⟨⟨(R u16 Z771 16),Z5149,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u4 Z1834 4),Z6212,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2820 53),Z7131,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4314 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4701 u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1105,(R (R Z5472 u91 91) u127 127),Z1105,Z1105⟩,⟨Z2151,Z6594,Z2151,Z2151⟩,⟨Z3420,(R Z7582 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R u121 Z1280 121),(R Z5717 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u47 Z2402 47),(R Z6814 u46 46),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3725⟩,⟨⟨Z637,(R (R Z5011 u103 103) u127 127),Z637,Z637⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5966,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u124 Z2707 124),Z6996,(R u124 Z2707 124),(R u124 Z2707 124)⟩,(R Z4029 u78 78)⟩,⟨⟨Z891,(R Z5181 u126 126),Z891,Z891⟩,⟨(R u53 Z1885 53),(R Z6280 u46 46),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2922 57),(R Z7177 u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4374⟩⟩,⟨⟨⟨Z175,(R Z4751 u78 78),Z175,Z175⟩,⟨Z1129,(R (R (R Z5505 u91 91) u120 120) u127 127),Z1129,Z1129⟩,⟨(R Z2188 u122 122),(R Z6658 u46 46),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3493,(R Z7641 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4876 u78 78) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R (R Z5752 u103 103) u126 126) u127 127),(R (R (R Z1417 u26 26) u32 32) u60 60),(R (R (R Z1417 u26 26) u32 32) u60 60)⟩,⟨(R u47 Z2418 47),(R Z6844 u46 46),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3801⟩,⟨⟨Z657,(R Z5046 u127 127),Z657,Z657⟩,⟨Z1735,Z6046,Z1735,Z1735⟩,⟨(R u117 Z2742 117),Z7055,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z4122⟩,⟨⟨(R Z964 u91 91),(R Z5228 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1959,Z6412,Z1959,Z1959⟩,⟨(R u57 Z2954 57),(R Z7243 u92 92),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4498 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4518 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,Z5252,Z970,Z970⟩,⟨Z1967,Z6428,Z1967,Z1967⟩,⟨(R u57 Z3014 57),(R Z7253 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4759 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1137,(R Z5528 u120 120),Z1137,Z1137⟩,⟨(R u47 Z2207 47),(R Z6676 u46 46),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3505,Z7654,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4883 u78 78) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R (R Z5770 u112 112) u120 120),Z1461,Z1461⟩,⟨(R u47 Z2459 47),Z6854,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3828⟩,⟨⟨Z705,(R Z5058 u91 91),Z705,Z705⟩,⟨Z1749,Z6070,Z1749,Z1749⟩,⟨(R u117 Z2748 117),Z7062,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z4141⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4586 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),(R (R Z5294 u112 112) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2033,(R Z6494 u92 92),Z2033,Z2033⟩,⟨(R (R Z3181 u46 46) u64 64),Z7353,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z251,(R (R Z4780 u78 78) u120 120),Z251,Z251⟩,⟨Z1176,(R Z5559 u112 112),Z1176,Z1176⟩,⟨Z2264,Z6738,Z2264,Z2264⟩,⟨Z3581,(R Z7721 u92 92),Z3581,Z3581⟩⟩,⟨⟨Z515,Z4923,Z515,Z515⟩,⟨Z1508,(R (R Z5822 u112 112) u127 127),Z1508,Z1508⟩,⟨Z2605,Z6899,Z2605,Z2605⟩,Z3877⟩,⟨⟨Z743,(R Z5104 u103 103),Z743,Z743⟩,⟨(R Z1814 u103 103),(R Z6154 u46 46),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2786 117),Z7109,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z4199⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4666 u112 112) u126 126),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1077,(R Z5445 u91 91),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z6554 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3373,Z7533,Z3373,Z3373⟩⟩,⟨⟨Z321,(R (R Z4822 u78 78) u120 120),Z321,Z321⟩,⟨(R u96 Z1219 96),(R Z5673 u112 112),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2330,Z6769,Z2330,Z2330⟩,⟨Z3635,Z7785,Z3635,Z3635⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4991 u103 103),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨Z1570,(R (R Z5859 u120 120) u127 127),Z1570,Z1570⟩,⟨Z2666,Z6922,Z2666,Z2666⟩,(R (R Z3992 u78 78) u91 91)⟩,⟨⟨(R (R u16 Z782 16) u32 32),Z5159,(R (R u16 Z782 16) u32 32),(R (R u16 Z782 16) u32 32)⟩,⟨(R u68 Z1851 68),Z6238,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2866,Z7140,Z2866,Z2866⟩,(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4716 u120 120) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1115,(R (R Z5484 u91 91) u120 120),Z1115,Z1115⟩,⟨Z2164,(R Z6614 u46 46),Z2164,Z2164⟩,⟨Z3428,Z7592,Z3428,Z3428⟩⟩,⟨⟨(R u4 Z353 4),(R Z4860 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R Z5725 u103 103) u112 112),(R (R (R u90 Z1336 90) u92 92) u122 122),(R (R (R u90 Z1336 90) u92 92) u122 122)⟩,⟨(R u47 Z2407 47),Z6824,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3750⟩,⟨⟨Z644,Z5021,Z644,Z644⟩,⟨(R u1 Z1663 1),Z5990,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),Z7022,(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R (R Z4044 u78 78) u126 126)⟩,⟨⟨Z903,(R (R Z5192 u126 126) u127 127),Z903,Z903⟩,⟨(R u117 Z1907 117),Z6362,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2937 121),Z7217,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4394 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4528 u103 103) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z980 4),(R (R Z5261 u103 103) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1972,(R Z6450 u92 92),Z1972,Z1972⟩,⟨(R u121 Z3039 121),Z7278,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4764 u78 78) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,(R (R Z5535 u103 103) u112 112),Z1151,Z1151⟩,⟨Z2224,Z6713,Z2224,Z2224⟩,⟨Z3533,(R Z7674 u46 46),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4888 u78 78) u112 112) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1472,(R Z5789 u112 112),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6865 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3833⟩,⟨⟨(R u47 (R u16 Z709 16) 47),Z5064,(R u47 (R u16 Z709 16) 47),(R u47 (R u16 Z709 16) 47)⟩,⟨Z1760,(R Z6086 u46 46),Z1760,Z1760⟩,⟨(R u117 Z2752 117),Z7083,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4168⟩⟩,⟨⟨⟨Z35,(R Z4606 u120 120),Z35,Z35⟩,⟨(R u53 Z1032 53),(R Z5302 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2047,(R Z6506 u92 92),Z2047,Z2047⟩,⟨Z3317,Z7360,Z3317,Z3317⟩⟩,⟨⟨Z264,(R (R (R Z4802 u78 78) u91 91) u103 103),Z264,Z264⟩,⟨Z1180,(R Z5567 u112 112),Z1180,Z1180⟩,⟨(R Z2268 u60 60),Z6743,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3586,(R Z7737 u46 46),Z3586,Z3586⟩⟩,⟨⟨(R Z540 u91 91),(R Z4935 u126 126),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1521 u26 26) u32 32),(R (R Z5834 u120 120) u127 127),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R Z2611 u122 122),(R Z6906 u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3881⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z5111 u120 120),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨Z1818,Z6182,Z1818,Z1818⟩,⟨(R u53 Z2807 53),(R Z7118 u92 92),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4232⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4672 u112 112) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1090,(R (R Z5458 u91 91) u103 103),Z1090,Z1090⟩,⟨(R u121 Z2119 121),Z6574,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3382,Z7552,Z3382,Z3382⟩⟩,⟨⟨(R Z332 u103 103),(R Z4840 u78 78),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨(R u57 Z1248 57),(R (R Z5689 u112 112) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,(R Z6775 u46 46),Z2346,Z2346⟩,⟨Z3651,Z7803,Z3651,Z3651⟩⟩,⟨⟨(R u68 Z587 68),(R Z5001 u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1576 u32 32),(R (R (R Z5871 u120 120) u126 126) u127 127),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2672,Z6966,Z2672,Z2672⟩,(R Z4016 u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z5168 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1859 68),Z6254,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2883 u64 64),(R Z7148 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R (R Z4362 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4734 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1121,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1121,Z1121⟩,⟨Z2175,Z6632,Z2175,Z2175⟩,⟨Z3469,Z7618,Z3469,Z3469⟩⟩,⟨⟨(R u68 Z372 68),(R Z4868 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R Z5734 u103 103) u112 112) u120 120),(R (R (R u90 Z1340 90) u92 92) u122 122),(R (R (R u90 Z1340 90) u92 92) u122 122)⟩,⟨(R u47 Z2411 47),(R Z6833 u92 92),(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3778⟩,⟨⟨(R Z648 u78 78),(R Z5032 u120 120),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u65 Z1698 65),Z6006,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2735 53),Z7040,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4080 u103 103)⟩,⟨⟨Z917,(R (R Z5215 u91 91) u112 112),Z917,Z917⟩,⟨Z1937,Z6378,Z1937,Z1937⟩,⟨(R u121 Z2941 121),(R Z7223 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4413 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4550 u103 103) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),Z5277,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1976,Z6462,Z1976,Z1976⟩,⟨(R u124 (R (R Z3102 u92 92) u122 122) 124),Z7327,(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4770 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1158,(R (R Z5541 u103 103) u127 127),Z1158,Z1158⟩,⟨(R Z2236 u111 111),Z6725,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3545,(R Z7692 u92 92),Z3545,Z3545⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4899 u78 78) u120 120) u126 126),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1485,(R Z5797 u112 112),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6874 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3854⟩,⟨⟨(R u16 Z713 16),(R Z5071 u126 126),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1764,Z6118,Z1764,Z1764⟩,⟨(R u53 Z2756 53),Z7089,(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4622 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5309 u120 120) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2078 u103 103) u112 112),(R (R Z6518 u46 46) u92 92),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3341,(R Z7379 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4807 u78 78) u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1198,(R Z5576 u127 127),Z1198,Z1198⟩,⟨(R u124 Z2278 124),Z6754,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3593,Z7754,Z3593,Z3593⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4959 u91 91) u112 112),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 (R u90 Z1537 90) 96),(R (R Z5843 u112 112) u120 120),(R u96 (R u90 Z1537 90) 96),(R u96 (R u90 Z1537 90) 96)⟩,⟨Z2639,Z6910,Z2639,Z2639⟩,Z3886⟩,⟨⟨(R Z757 u111 111),(R Z5142 u103 103),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u4 Z1828 4),Z6202,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2817 53),(R (R Z7124 u46 46) u92 92),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4690 u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1101,(R Z5465 u91 91),Z1101,Z1101⟩,⟨(R u121 Z2126 121),Z6584,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3413,Z7572,Z3413,Z3413⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z4848 u78 78) u127 127),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5704 u120 120) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R (R (R Z2398 u78 78) u112 112) u126 126),Z6806,(R (R (R Z2398 u78 78) u112 112) u126 126),(R (R (R Z2398 u78 78) u112 112) u126 126)⟩,⟨Z3684,(R Z7833 u46 46),Z3684,Z3684⟩⟩,⟨⟨Z609,(R (R Z5005 u103 103) u112 112),Z609,Z609⟩,⟨Z1593,Z5958,Z1593,Z1593⟩,⟨(R u124 Z2700 124),(R Z6986 u92 92),(R u124 Z2700 124),(R u124 Z2700 124)⟩,(R Z4025 u78 78)⟩,⟨⟨Z864,(R (R Z5176 u112 112) u126 126),Z864,Z864⟩,⟨(R u68 Z1864 68),Z6272,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2917 57),(R Z7168 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4367 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4744 u78 78) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,(R (R Z5498 u91 91) u127 127),Z1126,Z1126⟩,⟨(R Z2185 u122 122),Z6654,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3488,(R Z7636 u92 92),Z3488,Z3488⟩⟩,⟨⟨Z387,(R (R Z4872 u78 78) u120 120),Z387,Z387⟩,⟨Z1358,(R (R Z5746 u103 103) u127 127),Z1358,Z1358⟩,⟨(R u47 Z2415 47),Z6839,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3789⟩,⟨⟨(R u16 Z653 16),(R (R Z5040 u112 112) u126 126),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1726,Z6022,Z1726,Z1726⟩,⟨(R u117 Z2739 117),Z7047,(R u117 Z2739 117),(R u117 Z2739 117)⟩,(R Z4105 u120 120)⟩,⟨⟨Z944,(R Z5224 u103 103),Z944,Z944⟩,⟨(R Z1949 u46 46),Z6402,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7234 u46 46),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,(R Z4419 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),Z5286,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u47 Z1995 47),Z6474,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7339 u46 46),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z242,(R Z4775 u78 78),Z242,Z242⟩,⟨Z1165,Z5551,Z1165,Z1165⟩,⟨(R Z2240 u111 111),Z6734,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3550,(R Z7706 u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u90 Z482 90),(R Z4914 u112 112),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1497,(R (R Z5813 u120 120) u127 127),Z1497,Z1497⟩,⟨Z2582,Z6891,Z2582,Z2582⟩,Z3873⟩,⟨⟨Z717,(R (R Z5095 u91 91) u112 112),Z717,Z717⟩,⟨Z1789,Z6142,Z1789,Z1789⟩,⟨(R u53 Z2761 53),Z7098,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4186 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4653 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5424 u91 91) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6538,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3355,(R Z7490 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z304,(R (R Z4815 u78 78) u103 103),Z304,Z304⟩,⟨(R u96 Z1210 96),(R (R Z5586 u126 126) u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2295,(R Z6760 u46 46),Z2295,Z2295⟩,⟨Z3606,(R Z7764 u46 46),Z3606,Z3606⟩⟩,⟨⟨(R u4 Z555 4),(R Z4968 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1566,(R (R (R Z5849 u112 112) u120 120) u127 127),Z1566,Z1566⟩,⟨Z2660,Z6915,Z2660,Z2660⟩,(R Z3982 u78 78)⟩,⟨⟨(R u16 Z773 16),(R Z5150 u112 112),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u4 Z1836 4),Z6214,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2821 53),(R Z7133 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4315 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4705 u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1108,(R (R Z5474 u91 91) u112 112),Z1108,Z1108⟩,⟨(R Z2158 u46 46),Z6602,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3422,(R (R Z7584 u46 46) u92 92),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4853 u78 78) u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 Z1319 90),(R (R Z5718 u103 103) u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u47 Z2403 47),Z6819,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3727⟩,⟨⟨Z638,Z5013,Z638,Z638⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5974,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2715 u120 120),(R Z6997 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩,(R Z4032 u78 78)⟩,⟨⟨(R u90 Z895 90),(R Z5182 u127 127),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u53 Z1888 53),Z6286,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2927 57),Z7178,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4377 u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4753 u78 78) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1131,(R (R (R Z5508 u91 91) u126 126) u127 127),Z1131,Z1131⟩,⟨Z2189,(R Z6660 u46 46),Z2189,Z2189⟩,⟨Z3498,Z7643,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z415 65),(R Z4877 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5754 u112 112),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u47 Z2419 47),Z6846,(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3806⟩,⟨⟨(R u16 Z663 16),(R Z5050 u127 127),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1736,Z6050,Z1736,Z1736⟩,⟨(R u117 Z2743 117),Z7056,(R u117 Z2743 117),(R u117 Z2743 117)⟩,(R Z4129 u91 91)⟩,⟨⟨Z966,Z5229,Z966,Z966⟩,⟨Z1961,Z6414,Z1961,Z1961⟩,⟨(R u57 Z3010 57),(R (R Z7244 u46 46) u92 92),(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4505 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4520 u103 103),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z973 4),(R Z5257 u127 127),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,Z6430,Z1968,Z1968⟩,⟨(R u57 Z3015 57),Z7259,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4760 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1138,(R Z5531 u127 127),Z1138,Z1138⟩,⟨Z2217,Z6682,Z2217,Z2217⟩,⟨Z3527,Z7661,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4884 u78 78) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1469,(R (R Z5772 u112 112) u126 126),Z1469,Z1469⟩,⟨(R u47 (R u16 Z2461 16) 47),Z6857,(R u47 (R u16 Z2461 16) 47),(R u47 (R u16 Z2461 16) 47)⟩,Z3829⟩,⟨⟨(R u16 Z706 16),Z5059,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1750,Z6074,Z1750,Z1750⟩,⟨(R u117 Z2749 117),Z7063,(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z4146 u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4594 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1018 u92 92),(R (R Z5296 u112 112) u126 126),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2036,(R Z6496 u92 92),Z2036,Z2036⟩,⟨(R (R Z3182 u46 46) u64 64),Z7356,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z254,(R (R Z4783 u78 78) u127 127),Z254,Z254⟩,⟨Z1177,(R Z5562 u120 120),Z1177,Z1177⟩,⟨(R Z2265 u60 60),Z6739,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3582,(R (R Z7728 u46 46) u92 92),Z3582,Z3582⟩⟩,⟨⟨Z517,(R Z4926 u103 103),Z517,Z517⟩,⟨Z1509,Z5823,Z1509,Z1509⟩,⟨(R Z2607 u122 122),Z6901,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3878⟩,⟨⟨Z745,Z5106,Z745,Z745⟩,⟨Z1815,Z6162,Z1815,Z1815⟩,⟨(R u117 Z2789 117),Z7110,(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4200⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4668 u112 112) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1079,(R (R Z5453 u91 91) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2112 121),(R Z6556 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3375,Z7540,Z3375,Z3375⟩⟩,⟨⟨Z328,(R (R Z4824 u78 78) u126 126),Z328,Z328⟩,⟨(R u96 Z1222 96),(R Z5678 u126 126),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2342 u111 111),Z6770,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3637,(R Z7787 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R u4 Z566 4),Z4993,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1571,(R (R Z5862 u126 126) u127 127),Z1571,Z1571⟩,⟨Z2667,Z6923,Z2667,Z2667⟩,(R Z3994 u78 78)⟩,⟨⟨(R (R u16 Z783 16) u32 32),(R Z5163 u126 126),(R (R u16 Z783 16) u32 32),(R (R u16 Z783 16) u32 32)⟩,⟨(R u68 Z1853 68),Z6242,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2878,(R Z7141 u46 46),Z2878,Z2878⟩,(R Z4351 u91 91)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4718 u120 120) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1116,(R (R Z5486 u91 91) u126 126),Z1116,Z1116⟩,⟨Z2166,(R Z6616 u46 46),Z2166,Z2166⟩,⟨Z3430,(R Z7593 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4861 u78 78) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R Z5728 u103 103) u120 120),(R (R (R u90 Z1337 90) u92 92) u122 122),(R (R (R u90 Z1337 90) u92 92) u122 122)⟩,⟨(R u47 Z2408 47),(R Z6825 u46 46),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3756⟩,⟨⟨Z645,(R Z5022 u112 112),Z645,Z645⟩,⟨(R u1 Z1666 1),Z5994,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2726 53),(R Z7023 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,(R (R Z4046 u78 78) u127 127)⟩,⟨⟨(R u90 Z905 90),(R Z5208 u91 91),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 Z1914 117),Z6366,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2938 121),Z7220,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4396 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4533 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R (R Z5267 u103 103) u127 127),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1973,Z6454,Z1973,Z1973⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z7279 u46 46),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4766 u78 78) u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1152,(R Z5537 u103 103),Z1152,Z1152⟩,⟨Z2225,Z6714,Z2225,Z2225⟩,⟨Z3534,Z7676,Z3534,Z3534⟩⟩,⟨⟨Z440,(R (R Z4890 u78 78) u120 120),Z440,Z440⟩,⟨Z1473,(R Z5792 u120 120),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6869,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3835⟩,⟨⟨(R u16 Z710 16),Z5065,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1761,Z6094,Z1761,Z1761⟩,⟨Z2753,(R Z7084 u92 92),Z2753,Z2753⟩,Z4169⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4613 u126 126),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5305 u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2050,(R Z6510 u92 92),Z2050,Z2050⟩,⟨Z3319,Z7364,Z3319,Z3319⟩⟩,⟨⟨Z270,(R (R Z4804 u78 78) u91 91),Z270,Z270⟩,⟨Z1181,(R (R Z5568 u112 112) u120 120),Z1181,Z1181⟩,⟨(R u124 Z2271 124),(R Z6744 u46 46),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3587,Z7742,Z3587,Z3587⟩⟩,⟨⟨Z541,(R Z4936 u127 127),Z541,Z541⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z5839 u112 112) u120 120),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2623,Z6907,Z2623,Z2623⟩,Z3882⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5113 u126 126),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u4 Z1822 4),(R Z6190 u92 92),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2808 53),(R Z7119 u92 92),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4233⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4673,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1097,(R (R (R Z5460 u91 91) u103 103) u120 120),Z1097,Z1097⟩,⟨(R u121 Z2121 121),Z6578,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3384,(R Z7553 u46 46),Z3384,Z3384⟩⟩,⟨⟨(R Z333 u103 103),(R (R Z4842 u78 78) u112 112),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨(R u57 Z1253 57),(R (R Z5691 u112 112) u126 126),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2347 u111 111),Z6777,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3671,(R Z7804 u46 46),Z3671,Z3671⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5002 u103 103),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨(R u96 Z1581 96),Z5903,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2678,Z6973,Z2678,Z2678⟩,(R Z4020 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5170 u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1860 68),Z6258,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2885 u64 64),(R Z7154 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R (R Z4363 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4736 u78 78) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1122,(R (R (R Z5492 u91 91) u112 112) u126 126),Z1122,Z1122⟩,⟨Z2177,Z6634,Z2177,Z2177⟩,⟨Z3470,(R Z7619 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4869 u78 78) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1346,(R (R (R Z5736 u103 103) u112 112) u126 126),Z1346,Z1346⟩,⟨(R u47 Z2412 47),(R Z6834 u92 92),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3780⟩,⟨⟨(R Z649 u78 78),(R Z5035 u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1706,Z6010,Z1706,Z1706⟩,⟨(R u53 Z2736 53),(R Z7042 u92 92),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z4088⟩,⟨⟨Z935,(R (R Z5220 u91 91) u126 126),Z935,Z935⟩,⟨(R Z1945 u46 46),Z6382,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2942 121),(R Z7227 u92 92),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4414 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4552 u103 103) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z5278 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u47 Z1982 47),Z6466,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7328 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4772 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1160,Z5543,Z1160,Z1160⟩,⟨(R Z2237 u111 111),Z6726,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3546,(R Z7695 u92 92),Z3546,Z3546⟩⟩,⟨⟨(R Z466 u26 26),(R (R (R Z4900 u78 78) u120 120) u127 127),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1487,(R (R Z5798 u112 112) u120 120),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6879 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3861⟩,⟨⟨(R u47 (R u16 Z714 16) 47),(R Z5072 u127 127),(R u47 (R u16 Z714 16) 47),(R u47 (R u16 Z714 16) 47)⟩,⟨Z1765,Z6121,Z1765,Z1765⟩,⟨(R u53 Z2757 53),(R Z7091 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4181 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4629,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5312 u126 126) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6520 u46 46) u92 92),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3351,(R Z7384 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4811 u78 78) u91 91) u126 126),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1203 u32 32),(R Z5580 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u124 Z2282 124),Z6755,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3594,(R Z7755 u46 46),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4962 u91 91) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,(R (R Z5845 u112 112) u126 126),Z1553,Z1553⟩,⟨Z2645,Z6911,Z2645,Z2645⟩,(R Z3947 u112 112)⟩,⟨⟨(R u16 Z762 16),(R (R Z5146 u103 103) u126 126),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R u4 Z1831 4),Z6206,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2818 53),(R Z7126 u92 92),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4692 u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1102,(R (R Z5466 u91 91) u112 112),Z1102,Z1102⟩,⟨(R u121 Z2128 121),(R Z6586 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3417,Z7576,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4850 u78 78) u103 103),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5710 u103 103) u112 112),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2399 u78 78) u126 126),Z6808,(R (R Z2399 u78 78) u126 126),(R (R Z2399 u78 78) u126 126)⟩,⟨Z3691,Z7835,Z3691,Z3691⟩⟩,⟨⟨Z619,(R (R Z5008 u103 103) u120 120),Z619,Z619⟩,⟨(R (R Z1605 u91 91) u127 127),Z5960,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u124 Z2701 124),Z6992,(R u124 Z2701 124),(R u124 Z2701 124)⟩,(R Z4027 u78 78)⟩,⟨⟨(R Z885 u26 26),(R (R Z5177 u112 112) u127 127),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1871,Z6274,Z1871,Z1871⟩,⟨(R u57 Z2918 57),Z7175,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z4368 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4749 u78 78) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,(R (R Z5502 u91 91) u127 127),Z1127,Z1127⟩,⟨(R Z2186 u122 122),Z6656,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3489,(R Z7637 u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4874 u78 78) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1367,(R (R (R Z5748 u103 103) u120 120) u126 126),Z1367,Z1367⟩,⟨(R u47 Z2416 47),Z6842,(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3792⟩,⟨⟨(R u16 Z654 16),(R (R Z5041 u112 112) u127 127),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1729,Z6034,Z1729,Z1729⟩,⟨(R u117 Z2740 117),(R Z7049 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4108 u120 120)⟩,⟨⟨Z950,Z5225,Z950,Z950⟩,⟨(R Z1950 u46 46),(R Z6406 u92 92),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2951 57),(R Z7238 u92 92),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4469 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4569,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R Z5288 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2000,(R Z6478 u46 46),Z2000,Z2000⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7343 u92 92),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z248,(R Z4776 u78 78),Z248,Z248⟩,⟨Z1169,(R Z5552 u112 112),Z1169,Z1169⟩,⟨(R Z2241 u111 111),Z6735,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3574,(R Z7710 u92 92),Z3574,Z3574⟩⟩,⟨⟨(R Z488 u78 78),Z4915,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1498,(R (R Z5816 u126 126) u127 127),Z1498,Z1498⟩,⟨Z2585,Z6892,Z2585,Z2585⟩,Z3874⟩,⟨⟨(R u47 Z718 47),(R Z5096 u91 91),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1793,Z6146,Z1793,Z1793⟩,⟨(R u53 Z2762 53),Z7101,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4194 u91 91)⟩⟩,⟨⟨⟨Z88,(R (R Z4657 u112 112) u120 120),Z88,Z88⟩,⟨(R u117 Z1069 117),(R (R Z5427 u91 91) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,Z6540,Z2083,Z2083⟩,⟨Z3357,Z7503,Z3357,Z3357⟩⟩,⟨⟨Z306,(R Z4817 u78 78),Z306,Z306⟩,⟨Z1211,(R (R Z5661 u103 103) u126 126),Z1211,Z1211⟩,⟨(R u47 Z2310 47),Z6766,(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3613,(R Z7778 u46 46),Z3613,Z3613⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4972 u112 112),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨Z1567,(R (R (R Z5852 u112 112) u126 126) u127 127),Z1567,Z1567⟩,⟨Z2661,Z6919,Z2661,Z2661⟩,(R Z3984 u78 78)⟩,⟨⟨(R (R u16 Z779 16) u32 32),Z5151,(R (R u16 Z779 16) u32 32),(R (R u16 Z779 16) u32 32)⟩,⟨(R u4 Z1837 4),(R Z6218 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2822 53),Z7135,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4708 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1110,(R (R Z5479 u91 91) u126 126),Z1110,Z1110⟩,⟨(R Z2159 u46 46),Z6606,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3424,(R Z7586 u92 92),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4855 u78 78) u103 103) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u90 Z1320 90),(R Z5719 u103 103),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u47 Z2404 47),Z6820,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3729⟩,⟨⟨Z639,(R Z5014 u112 112),Z639,Z639⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5978,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u53 Z2721 53),Z7003,(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R (R Z4036 u78 78) u120 120)⟩,⟨⟨Z897,(R Z5186 u127 127),Z897,Z897⟩,⟨(R u53 Z1891 53),Z6350,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2929 57),Z7179,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4378 u103 103)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4756 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1132,(R Z5521 u103 103),Z1132,Z1132⟩,⟨(R u47 Z2194 47),Z6666,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3500,Z7646,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4879 u78 78) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1420 u26 26) u32 32) u60 60),(R Z5766 u126 126),(R (R (R Z1420 u26 26) u32 32) u60 60),(R (R (R Z1420 u26 26) u32 32) u60 60)⟩,⟨(R u47 Z2420 47),Z6849,(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3823⟩,⟨⟨(R u16 Z664 16),(R (R Z5052 u120 120) u126 126),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1743,Z6054,Z1743,Z1743⟩,⟨(R u117 Z2744 117),(R Z7057 u92 92),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z4130 u91 91)⟩,⟨⟨(R Z967 u91 91),(R Z5231 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1963,Z6418,Z1963,Z1963⟩,⟨(R u57 Z3011 57),Z7248,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R Z4510 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4522 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z976 4),(R Z5259 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1970,(R Z6434 u46 46),Z1970,Z1970⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7261 u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4761 u78 78) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,(R Z5533 u103 103),Z1146,Z1146⟩,⟨Z2219,(R Z6694 u46 46),Z2219,Z2219⟩,⟨Z3530,Z7665,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1470,(R (R Z5773 u112 112) u127 127),Z1470,Z1470⟩,⟨(R u47 (R u16 Z2463 16) 47),Z6861,(R u47 (R u16 Z2463 16) 47),(R u47 (R u16 Z2463 16) 47)⟩,Z3830⟩,⟨⟨(R u16 Z707 16),Z5061,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1752,Z6078,Z1752,Z1752⟩,⟨(R u117 Z2750 117),(R Z7064 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z4161 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4596 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5297 u112 112) u127 127),Z1023,Z1023⟩,⟨Z2038,(R Z6498 u92 92),Z2038,Z2038⟩,⟨(R Z3183 u46 46),Z7357,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z257,(R (R Z4799 u78 78) u91 91),Z257,Z257⟩,⟨Z1178,(R Z5565 u127 127),Z1178,Z1178⟩,⟨(R Z2266 u60 60),Z6740,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3583,Z7735,Z3583,Z3583⟩⟩,⟨⟨Z526,(R Z4930 u112 112),Z526,Z526⟩,⟨Z1510,(R Z5824 u120 120),Z1510,Z1510⟩,⟨(R Z2608 u122 122),Z6904,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3879⟩,⟨⟨Z748,(R Z5108 u112 112),Z748,Z748⟩,⟨(R Z1816 u103 103),Z6170,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R (R Z2805 u120 120) u126 126),Z7112,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩,Z4206⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4670 u112 112) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1082,(R (R Z5456 u91 91) u103 103),Z1082,Z1082⟩,⟨(R u121 Z2115 121),Z6562,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3376,Z7541,Z3376,Z3376⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4825 u78 78) u127 127),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R Z1231 u120 120),(R Z5679 u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2344 u111 111),Z6773,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3639,Z7797,Z3639,Z3639⟩⟩,⟨⟨(R u68 Z574 68),(R Z4995 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1572,(R (R Z5865 u120 120) u127 127),Z1572,Z1572⟩,⟨Z2669,Z6927,Z2669,Z2669⟩,(R Z4003 u78 78)⟩,⟨⟨(R (R u16 Z784 16) u32 32),(R Z5164 u127 127),(R (R u16 Z784 16) u32 32),(R (R u16 Z784 16) u32 32)⟩,⟨(R u68 Z1854 68),Z6246,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2880 u64 64),Z7143,(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z4354 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4720 u120 120) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1118,(R (R Z5487 u91 91) u127 127),Z1118,Z1118⟩,⟨Z2169,Z6622,Z2169,Z2169⟩,⟨Z3441,Z7599,Z3441,Z3441⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4864 u78 78) u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R Z5730 u103 103) u126 126),(R (R (R u90 Z1338 90) u92 92) u122 122),(R (R (R u90 Z1338 90) u92 92) u122 122)⟩,⟨(R u47 Z2409 47),(R Z6829 u92 92),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3763⟩,⟨⟨(R Z646 u78 78),(R Z5028 u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1689 65),Z5998,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),Z7025,(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u90 Z908 90),(R Z5210 u91 91),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u117 Z1917 117),Z6370,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2939 121),Z7221,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4398⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4538 u103 103) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z984 4),Z5269,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1974,Z6458,Z1974,Z1974⟩,⟨(R u128 (R u124 Z3084 124) 128),Z7281,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4767 u78 78) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1154,(R (R Z5538 u103 103) u120 120),Z1154,Z1154⟩,⟨Z2230,Z6719,Z2230,Z2230⟩,⟨Z3540,(R Z7688 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4893 u78 78) u127 127),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1476,(R Z5795 u127 127),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6870 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3837⟩,⟨⟨(R u16 Z711 16),(R Z5066 u112 112),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1762,Z6106,Z1762,Z1762⟩,⟨(R u53 Z2754 53),Z7086,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z4170⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4618 u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5306 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2056,(R Z6512 u92 92),Z2056,Z2056⟩,⟨Z3331,(R Z7366 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4805 u78 78) u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1182,(R (R Z5570 u112 112) u126 126),Z1182,Z1182⟩,⟨Z2272,Z6746,Z2272,Z2272⟩,⟨Z3589,Z7743,Z3589,Z3589⟩⟩,⟨⟨(R Z543 u91 91),(R Z4952 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1528 96),(R (R Z5841 u112 112) u126 126),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2634,Z6908,Z2634,Z2634⟩,Z3883⟩,⟨⟨(R (R Z755 u80 80) u111 111),(R Z5114 u127 127),(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u4 Z1825 4),Z6194,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2809 53),(R Z7122 u92 92),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4238 u120 120)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4674,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1098,(R (R (R Z5462 u91 91) u103 103) u126 126),Z1098,Z1098⟩,⟨(R u121 Z2123 121),Z6580,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3385,(R Z7562 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z334,(R (R Z4845 u78 78) u120 120),Z334,Z334⟩,⟨(R u57 Z1254 57),(R (R Z5692 u112 112) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2379,Z6800,Z2379,Z2379⟩,⟨Z3675,Z7806,Z3675,Z3675⟩⟩,⟨⟨Z599,(R Z5003 u103 103),Z599,Z599⟩,⟨(R u96 Z1582 96),Z5954,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2690 u60 60),Z6976,(R Z2690 u60 60),(R Z2690 u60 60)⟩,(R (R Z4023 u78 78) u112 112)⟩,⟨⟨(R u65 Z851 65),(R Z5172 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1862 68),Z6262,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2914 57),Z7158,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4365 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4737 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1123,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1123,Z1123⟩,⟨Z2180,(R Z6638 u46 46),Z2180,Z2180⟩,⟨Z3471,(R Z7633 u92 92),Z3471,Z3471⟩⟩,⟨⟨(R u68 Z379 68),(R Z4870 u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1347,(R (R (R Z5737 u103 103) u112 112) u127 127),Z1347,Z1347⟩,⟨(R u47 Z2413 47),(R (R Z6835 u46 46) u92 92),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3786⟩,⟨⟨(R Z650 u78 78),(R Z5036 u112 112),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1712,(R Z6014 u46 46),Z1712,Z1712⟩,⟨(R u117 Z2737 117),Z7043,(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4096 u112 112)⟩,⟨⟨Z938,(R (R Z5221 u91 91) u127 127),Z938,Z938⟩,⟨(R Z1946 u46 46),(R Z6386 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2943 121),Z7228,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4417 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4562 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z5284 u127 127),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,Z6470,Z1984,Z1984⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7333,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z225,(R (R Z4773 u78 78) u103 103),Z225,Z225⟩,⟨Z1161,(R Z5544 u112 112),Z1161,Z1161⟩,⟨(R Z2238 u111 111),(R Z6727 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3547,(R Z7699 u92 92),Z3547,Z3547⟩⟩,⟨⟨(R u90 Z469 90),(R (R (R Z4903 u78 78) u126 126) u127 127),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1495,(R (R Z5800 u112 112) u126 126),Z1495,Z1495⟩,⟨Z2576,Z6884,Z2576,Z2576⟩,Z3866⟩,⟨⟨(R u47 (R u16 Z715 16) 47),(R Z5088 u91 91),(R u47 (R u16 Z715 16) 47),(R u47 (R u16 Z715 16) 47)⟩,⟨Z1782,Z6130,Z1782,Z1782⟩,⟨(R u53 Z2758 53),(R Z7096 u92 92),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4182 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4641 u126 126),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5420 u91 91) u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R Z6526 u92 92),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,⟨Z3352,(R Z7388 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z302,(R (R (R Z4812 u78 78) u91 91) u127 127),Z302,Z302⟩,⟨(R Z1207 u32 32),(R (R Z5582 u120 120) u126 126),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u124 Z2284 124),Z6758,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3596,(R Z7759 u46 46),Z3596,Z3596⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4964 u91 91) u126 126),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1564,(R (R Z5846 u112 112) u127 127),Z1564,Z1564⟩,⟨Z2646,Z6912,Z2646,Z2646⟩,(R Z3974 u78 78)⟩,⟨⟨(R u16 Z767 16),(R (R Z5147 u103 103) u127 127),(R u16 Z767 16),(R u16 Z767 16)⟩,⟨(R u4 Z1833 4),Z6210,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2819 53),Z7128,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4693 u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1103,(R (R Z5469 u91 91) u120 120),Z1103,Z1103⟩,⟨Z2136,(R Z6588 u46 46),Z2136,Z2136⟩,⟨Z3418,(R Z7578 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4851 u78 78) u103 103),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),(R (R Z5716 u103 103) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2400 u78 78) u112 112) u126 126),Z6813,(R (R (R Z2400 u78 78) u112 112) u126 126),(R (R (R Z2400 u78 78) u112 112) u126 126)⟩,⟨Z3710,(R Z7838 u46 46),Z3710,Z3710⟩⟩,⟨⟨Z621,(R (R Z5010 u103 103) u126 126),Z621,Z621⟩,⟨(R u96 Z1634 96),Z5962,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u124 Z2706 124),Z6995,(R u124 Z2706 124),(R u124 Z2706 124)⟩,(R Z4028 u78 78)⟩,⟨⟨(R Z888 u26 26),(R Z5179 u120 120),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u53 Z1874 53),(R Z6278 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2920 57),Z7176,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4373⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4750 u78 78) u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,(R (R (R Z5504 u91 91) u120 120) u126 126),Z1128,Z1128⟩,⟨(R Z2187 u122 122),(R Z6657 u46 46),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3491,(R (R Z7639 u46 46) u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4875 u78 78) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R (R Z5749 u103 103) u120 120) u127 127),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u47 Z2417 47),Z6843,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3799⟩,⟨⟨(R u16 Z655 16),Z5042,(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1734,Z6038,Z1734,Z1734⟩,⟨(R u117 Z2741 117),Z7054,(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R Z4120 u127 127)⟩,⟨⟨Z956,Z5227,Z956,Z956⟩,⟨Z1954,Z6410,Z1954,Z1954⟩,⟨(R u57 Z2952 57),(R Z7242 u92 92),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z4493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4574 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R Z5291 u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2030,(R Z6480 u46 46),Z2030,Z2030⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7344 u92 92),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z249,(R (R Z4777 u78 78) u112 112),Z249,Z249⟩,⟨Z1172,(R Z5555 u120 120),Z1172,Z1172⟩,⟨Z2243,Z6736,Z2243,Z2243⟩,⟨Z3575,(R Z7718 u92 92),Z3575,Z3575⟩⟩,⟨⟨Z493,(R Z4919 u126 126),Z493,Z493⟩,⟨Z1499,(R (R Z5819 u112 112) u120 120),Z1499,Z1499⟩,⟨Z2598,Z6895,Z2598,Z2598⟩,Z3875⟩,⟨⟨(R u47 Z724 47),(R (R Z5100 u91 91) u126 126),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1805,Z6148,Z1805,Z1805⟩,⟨(R u53 Z2763 53),(R Z7107 u92 92),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4195 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4658 u112 112) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1070,(R (R Z5429 u91 91) u126 126),Z1070,Z1070⟩,⟨(R u57 Z2086 57),Z6548,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,(R Z7508 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z309,(R Z4818 u78 78),Z309,Z309⟩,⟨(R u96 Z1213 96),(R (R Z5662 u103 103) u127 127),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2326,Z6767,Z2326,Z2326⟩,⟨Z3620,Z7782,Z3620,Z3620⟩⟩,⟨⟨(R u4 Z560 4),(R Z4977 u126 126),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1568,(R Z5855 u126 126),Z1568,Z1568⟩,⟨Z2663,Z6920,Z2663,Z2663⟩,(R (R Z3989 u78 78) u91 91)⟩,⟨⟨(R u16 Z780 16),(R Z5153 u120 120),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u4 Z1838 4),(R Z6220 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2845 117),Z7138,(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R Z4326 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4713 u120 120) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1113,(R (R Z5480 u91 91) u127 127),Z1113,Z1113⟩,⟨(R Z2161 u46 46),Z6608,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3425,Z7588,Z3425,Z3425⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R (R Z4857 u78 78) u103 103) u126 126),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u90 Z1322 90),(R (R Z5723 u103 103) u126 126),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u47 Z2405 47),Z6821,(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3730⟩,⟨⟨Z640,(R Z5017 u120 120),Z640,Z640⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),Z5982,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩,⟨(R u53 Z2722 53),(R Z7005 u46 46),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R (R Z4041 u78 78) u126 126)⟩,⟨⟨(R u90 Z899 90),(R (R Z5188 u120 120) u126 126),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1903 117),Z6354,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2935 121),(R Z7184 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4382⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4757 u78 78) u103 103),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1134,Z5523,Z1134,Z1134⟩,⟨(R u47 Z2196 47),Z6668,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3501,Z7647,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4881 u78 78) u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1447,(R Z5767 u127 127),Z1447,Z1447⟩,⟨(R u47 Z2421 47),Z6850,(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3826⟩,⟨⟨(R u16 Z666 16),(R (R Z5053 u120 120) u127 127),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1744,(R Z6058 u92 92),Z1744,Z1744⟩,⟨(R u117 Z2745 117),Z7058,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4133⟩,⟨⟨(R Z968 u91 91),(R Z5233 u126 126),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1964,Z6422,Z1964,Z1964⟩,⟨(R u57 Z3012 57),Z7251,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4512 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23983 ok23983)
