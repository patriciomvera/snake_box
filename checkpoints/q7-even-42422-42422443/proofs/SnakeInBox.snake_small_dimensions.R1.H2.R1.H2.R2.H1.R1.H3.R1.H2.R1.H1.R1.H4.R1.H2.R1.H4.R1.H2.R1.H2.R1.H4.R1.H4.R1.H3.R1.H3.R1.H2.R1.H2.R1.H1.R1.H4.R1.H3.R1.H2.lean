import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s39627 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 8117360113933724549152) (lf 90117)) (node (lf 127005875314855) (lf 837769595174993974) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 8412724202890844700724) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892579) (lf 1022438072832983078) (lf 1892579) (lf 1892579))) (node (node (lf 1646737) (lf 3227961) (lf 1153024869840420902) (lf 1646737)) (node (lf 1450033) (lf 1026940570734198874) (lf 1450033) (lf 1450033)) (node (lf 122609439662223) (lf 9371972912422530613306) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941731) (lf 1022439175968505948) (lf 1941731) (lf 1941731))) (node (node (lf 10403111059) (lf 3457383) (lf 1153029269363392572) (lf 10403111059)) (node (lf 105015777091763) (lf 138550545711156) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804250415303) (lf 9372026973210245202010) (lf 135804250415303) (lf 135804250415303)) (node (lf 974931) (lf 1153003977508569102) (lf 974931) (lf 974931))) (node (node (lf 12684894363) (lf 15301640199) (lf 12684894363) (lf 12684894363)) (node (lf 8389107757) (lf 138554572243056) (lf 8389107757) (lf 8389107757)) (node (lf 2072797) (lf 1044959918052671508) (lf 2072797) (lf 2072797)) (node (lf 15638143161) (lf 7010609506107596963860) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1204359) (lf 3244303) (lf 8191210140623480274976) (lf 1204359)) (node (lf 7046897705) (lf 1144014369970962486) (lf 7046897705) (lf 7046897705)) (node (lf 1777865) (lf 9297996782744185028662) (lf 1777865) (lf 1777865)) (node (lf 57731273252903) (lf 140749300523056) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403045515) (lf 3195205) (lf 7969849220534656024624) (lf 10403045515)) (node (lf 3959840803) (lf 1135030260460388448) (lf 3959840803) (lf 3959840803)) (node (lf 16175079569) (lf 9298194954321929224270) (lf 16175079569) (lf 16175079569)) (node (lf 8389533805) (lf 5903633720499123699724) (lf 8389533805) (lf 8389533805))) (node (node (lf 1237015) (lf 3359091) (lf 8117540274411494113342) (lf 1237015)) (node (lf 9076626847213796245654) (lf 119859250413626) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 124807187226684) (lf 1777753) (lf 1777753)) (node (lf 2056403) (lf 7231916388498450808846) (lf 2056403) (lf 2056403))) (node (node (lf 14832607381) (lf 98959536521221) (lf 14832607381) (lf 14832607381)) (node (lf 139650796044470) (lf 981886979388424236) (lf 139650796044470) (lf 139650796044470)) (node (lf 123710025195727) (lf 140754333909014) (lf 123710025195727) (lf 123710025195727)) (node (lf 2072701) (lf 6493974572352735019030) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1220741) (lf 3244315) (lf 1153049058693939232) (lf 1220741)) (node (lf 3959775243) (lf 1144016568389681159) (lf 3959775243) (lf 3959775243)) (node (lf 14698504387) (lf 9298194941127789690934) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243881) (lf 1022435875286089788) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9961593089371192508422) (lf 3473749) (lf 8191345257408394657840) (lf 9961593089371192508422)) (node (lf 31339638464533) (lf 1144040758250029158) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995625029) (lf 1026943867054456916) (lf 51132995625029) (lf 51132995625029)) (node (lf 7449927759) (lf 6789194529629104635916) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797333) (lf 3539325) (lf 8191345279398627213400) (lf 2214797333)) (node (lf 1531963) (lf 14362001492) (lf 1531963) (lf 1531963)) (node (lf 52233044189211) (lf 1022439170599796748) (lf 52233044189211) (lf 52233044189211)) (node (lf 16443547829) (lf 1153043559927758862) (lf 16443547829) (lf 16443547829))) (node (node (lf 87650737709102135901454371) (lf 125351036813317) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4765294659) (lf 1080981565829988396) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051161) (lf 1022418281220735008) (lf 53332690051161) (lf 53332690051161)) (node (lf 2089087) (lf 7969840199041750106134) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335889) (lf 3227943) (lf 1153024869706203172) (lf 335889)) (node (lf 12819243175) (lf 131950455947348) (lf 12819243175) (lf 12819243175)) (node (lf 1062970471896088716) (lf 1144016568389894202) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175145161) (lf 1022439174357893188) (lf 16175145161) (lf 16175145161))) (node (node (lf 1187983) (lf 3342685) (lf 8117450199120411656248) (lf 1187983)) (node (lf 103915996881045) (lf 15033172012) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232775721031) (lf 9298167937122211463254) (lf 52232775721031) (lf 52232775721031)) (node (lf 1657386792662138928) (lf 1153030365653811212) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1269787) (lf 12483338298) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 125358956118106) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224362949183415074970) (lf 1022439170734014478) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 16577781943) (lf 6493992585651732906004) (lf 16577781943) (lf 16577781943))) (node (node (lf 99517145063587) (lf 98961684070407) (lf 99517145063587) (lf 99517145063587)) (node (lf 15369576645) (lf 837768492375031860) (lf 15369576645) (lf 15369576645)) (node (lf 15101321377) (lf 1022424878559035428) (lf 15101321377) (lf 15101321377)) (node (lf 9445881521099197104318) (lf 7231916395095520575514) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 7969822190140798730272) (lf 155659)) (node (lf 15503646887) (lf 981884783251111990) (lf 15503646887) (lf 15503646887)) (node (lf 5973286983) (lf 8486529193584326639668) (lf 5973286983) (lf 5973286983)) (node (lf 57731139018789) (lf 140752723427366) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7379454317793767374980) (lf 3391803) (lf 8191345251910836518950) (lf 7379454317793767374980)) (node (lf 7583703085) (lf 1080983766262743130) (lf 7583703085) (lf 7583703085)) (node (lf 1695889) (lf 9372080998813587701818) (lf 1695889) (lf 1695889)) (node (lf 1958115) (lf 1044959923018727518) (lf 1958115) (lf 1958115))) (node (node (lf 14161240211) (lf 3309929) (lf 1153030368875036732) (lf 14161240211)) (node (lf 105015777091735) (lf 12214501430) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 9298194964217533874272) (lf 122609976631447) (lf 122609976631447)) (node (lf 679987) (lf 6125039686479826386958) (lf 679987) (lf 679987))) (node (node (lf 14832328853) (lf 16107044869) (lf 14832328853) (lf 14832328853)) (node (lf 16980091067) (lf 927840484519739436) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701915) (lf 1022407285433204758) (lf 69825498701915) (lf 69825498701915)) (node (lf 1108019664322756792) (lf 1153024868632461332) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 1335435) (lf 3227925) (lf 8117450185926272122912) (lf 1335435)) (node (lf 15637749927) (lf 981886982274367546) (lf 15637749927) (lf 15637749927)) (node (lf 5302214723) (lf 9298086854736732602422) (lf 5302214723) (lf 5302214723)) (node (lf 128108608413863) (lf 1022424879901212728) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624369291) (lf 3342661) (lf 1153025970023153712) (lf 13624369291)) (node (lf 12148170915) (lf 1035953267547095140) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 981902372551442516) (lf 6107603027) (lf 6107603027)) (node (lf 8389500973) (lf 1153006176397639692) (lf 8389500973) (lf 8389500973))) (node (node (lf 118209782161559) (lf 3506547) (lf 1153049060707205182) (lf 118209782161559)) (node (lf 3825655861) (lf 131953878499386) (lf 3825655861) (lf 3825655861)) (node (lf 53332287332377) (lf 1022398488668962828) (lf 53332287332377) (lf 53332287332377)) (node (lf 9224480056518695862450) (lf 8117396132835138928654) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 990895282853200020) (lf 100064618266668) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4228325425) (lf 1144016568389681196) (lf 4228325425) (lf 4228325425)) (node (lf 140202833862863) (lf 1022418280818081818) (lf 140202833862863) (lf 140202833862863)) (node (lf 14020088513050675216444) (lf 1153009475603660822) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 122887) (lf 3244321) (lf 7231916400593078714404) (lf 122887)) (node (lf 12550758563) (lf 981897977390645326) (lf 12550758563) (lf 12550758563)) (node (lf 1663117) (lf 9372080996614564446262) (lf 1663117) (lf 1663117)) (node (lf 13282128667113555558440) (lf 1044959920737026108) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13892706443) (lf 3178841) (lf 1153043562209460272) (lf 13892706443)) (node (lf 93091568025196665124454420) (lf 1144046255673950320) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 51133264076821) (lf 1144037459110920276) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175194319) (lf 8117360102938608271372) (lf 16175194319) (lf 16175194319))) (node (node (lf 5972959257) (lf 3441023) (lf 1153043564893814872) (lf 5972959257)) (node (lf 94905178124558541550665770) (lf 15435874388) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357895706) (lf 1022398488803180558) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800631) (lf 7010438369321756573716) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013854883) (lf 131950321729580) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 1135026961187029036) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401457348696) (lf 1022425977802244128) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544902529086) (lf 8117423158830949711894) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 79791760605869320014184452) (lf 3440941) (lf 8117540260117842952228) (lf 79791760605869320014184452)) (node (lf 16040468623) (lf 139647037456468) (lf 16040468623) (lf 16040468623)) (node (lf 12322920488879339945998) (lf 9371909862027747311674) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 893027) (lf 1022435875957178438) (lf 893027) (lf 893027))) (node (node (lf 11879587985) (lf 3375457) (lf 8191345261806441168952) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 16912449580) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 9298194958719975735382) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057856689) (lf 8560280119092047478796) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1270064574753816586) (lf 688133) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9224227824150619963546) (lf 139652607492186) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057755) (lf 1022399588717477908) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249001657) (lf 1153011674492731412) (lf 17249001657) (lf 17249001657))) (node (node (lf 1026913085091496068) (lf 1026919680013271092) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 56630687948871) (lf 9297996781644673400884) (lf 56630687948871) (lf 56630687948871)) (node (lf 17248821469) (lf 1022439172210409508) (lf 17248821469) (lf 17248821469)) (node (lf 17249067249) (lf 7010609509406131847194) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 548883) (lf 3326217) (lf 1153022670414479392) (lf 548883)) (node (lf 3288670247) (lf 1035927978779656246) (lf 3288670247) (lf 3288670247)) (node (lf 7047159881) (lf 9371981916323250487348) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076771388835266596) (lf 1022424879364341808) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5033271307) (lf 3522875) (lf 8191183127821809025072) (lf 5033271307)) (node (lf 16174686377) (lf 1026943869269082208) (lf 16174686377) (lf 16174686377)) (node (lf 15101190289) (lf 8265105228598277226574) (lf 15101190289) (lf 15101190289)) (node (lf 1859787) (lf 5903597691702104670220) (lf 1859787) (lf 1859787))) (node (node (lf 46732801155093) (lf 3457387) (lf 8191345264005464424508) (lf 46732801155093)) (node (lf 135802102669463) (lf 125356540198966) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068439) (lf 9372081019704308629600) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007267) (lf 8117288046444081840142) (lf 2007267) (lf 2007267))) (node (node (lf 10805747853) (lf 16912449541) (lf 10805747853) (lf 10805747853)) (node (lf 4228341815) (lf 1080962874132037676) (lf 4228341815) (lf 4228341815)) (node (lf 52232909938767) (lf 1022420479572934678) (lf 52232909938767) (lf 52232909938767)) (node (lf 1024123) (lf 1153030366190682132) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597603) (lf 3162391) (lf 1153030366995988512) (lf 1597603)) (node (lf 12416589993) (lf 1035930177802911802) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 1080963973643927606) (lf 6107521035) (lf 6107521035)) (node (lf 9076870068535266394278) (lf 1022439173552586808) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1206973497100812292) (lf 3260743) (lf 8560172052492199690288) (lf 1206973497100812292)) (node (lf 12282388627) (lf 1144039658604183652) (lf 12282388627) (lf 12282388627)) (node (lf 6107586579) (lf 1135024762163740756) (lf 6107586579) (lf 6107586579)) (node (lf 16980484325) (lf 6789122472035066576908) (lf 16980484325) (lf 16980484325))) (node (node (lf 7896026202252887867526) (lf 3187075) (lf 8560280149878373056580) (lf 7896026202252887867526)) (node (lf 101717107974313) (lf 117661569302606) (lf 101717107974313) (lf 101717107974313)) (node (lf 12691792317210304249880) (lf 1022407284762116108) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7852564565) (lf 8117423154432903200782) (lf 7852564565) (lf 7852564565))) (node (node (lf 1318945) (lf 113258623778860) (lf 1318945) (lf 1318945)) (node (lf 4094107681) (lf 119852807913516) (lf 4094107681) (lf 4094107681)) (node (lf 140202699579599) (lf 1022438072027676698) (lf 140202699579599) (lf 140202699579599)) (node (lf 141304224522429) (lf 6789194535126662774806) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1171591) (lf 3178789) (lf 8560081973902582349860) (lf 1171591)) (node (lf 33538393350157) (lf 1026933973664432206) (lf 33538393350157) (lf 33538393350157)) (node (lf 1613965) (lf 9298086856935755857978) (lf 1613965) (lf 1613965)) (node (lf 128108608659625) (lf 1022424880303865918) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 2214731791) (lf 3293529) (lf 8191201146618365050936) (lf 2214731791)) (node (lf 101716973740181) (lf 1144052852877934716) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327672045589) (lf 1144040757645852756) (lf 64327672045589) (lf 64327672045589)) (node (lf 1958119) (lf 8117396131735627300876) (lf 1958119) (lf 1958119))) (node (node (lf 12416393367) (lf 8926167047) (lf 1153049062720471132) (lf 12416393367)) (node (lf 94905178124557991190806554) (lf 119861129461846) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610379350171) (lf 1022407284896333838) (lf 122610379350171) (lf 122610379350171)) (node (lf 2089207) (lf 6493947549655459119124) (lf 2089207) (lf 2089207))) (node (node (lf 29140078338083) (lf 139646903238700) (lf 29140078338083) (lf 29140078338083)) (node (lf 1613893) (lf 1144037459110920236) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098144) (lf 1044959918857977888) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 141304358953183) (lf 1153043560464629782) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1384583) (lf 3211569) (lf 1153043561404153892) (lf 1384583)) (node (lf 16040583335) (lf 1008923973335646294) (lf 16040583335) (lf 16040583335)) (node (lf 14966972615) (lf 9298140900131284402234) (lf 14966972615) (lf 14966972615)) (node (lf 909411) (lf 140752723689542) (lf 909411) (lf 909411))) (node (node (lf 1543675923) (lf 3514795) (lf 7231979464182001549372) (lf 1543675923)) (node (lf 65425170178103) (lf 113261777895476) (lf 65425170178103) (lf 65425170178103)) (node (lf 103367511432038939215052822) (lf 8412724223781565628506) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303419314353) (lf 5903624714399380570126) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14698111123) (lf 14362386518) (lf 14698111123) (lf 14698111123)) (node (lf 4094124085) (lf 138553498501216) (lf 4094124085) (lf 4094124085)) (node (lf 15101305051) (lf 1022413882368851988) (lf 15101305051) (lf 15101305051)) (node (lf 17248985305) (lf 8191147083631627206676) (lf 17248985305) (lf 17248985305))) (node (node (lf 1368103) (lf 1035926879402246196) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 1008905279020630068) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141302345441441) (lf 1022413883576811558) (lf 141302345441441) (lf 141302345441441)) (node (lf 17248952545) (lf 1153049058291286042) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3260685) (lf 8191201133424225517600) (lf 1204357)) (node (lf 3825541157) (lf 1135007170581987382) (lf 3825541157) (lf 3825541157)) (node (lf 15638012103) (lf 7896044233139708969014) (lf 15638012103) (lf 15638012103)) (node (lf 9003056068993060733092) (lf 1022439173015715888) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9597722763) (lf 3473729) (lf 7969840213335401267248) (lf 9597722763)) (node (lf 3691421747) (lf 1035951068658057312) (lf 3691421747) (lf 3691421747)) (node (lf 1974497) (lf 8486511193479468286030) (lf 1974497) (lf 1974497)) (node (lf 1663147) (lf 5903624713299868942348) (lf 1663147) (lf 1663147))) (node (node (lf 10182981059645284720644) (lf 3441009) (lf 1153043563014766652) (lf 10182981059645284720644)) (node (lf 135801968320663) (lf 139650191573046) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 9372081021903331885156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023651) (lf 1153011674090078222) (lf 2023651) (lf 2023651))) (node (node (lf 14832377997) (lf 17046683653) (lf 14832377997) (lf 14832377997)) (node (lf 12819325111) (lf 1008906378532012076) (lf 12819325111) (lf 12819325111)) (node (lf 12913153249393756520526) (lf 1022438071759241238) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 2072827) (lf 1153043560330412052) (lf 2072827) (lf 2072827)))) (node (node (node (lf 172037) (lf 3293463) (lf 8191345248612301635616) (lf 172037)) (node (lf 1400875) (lf 1135009369605242938) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 9371927874227233570870) (lf 1663115) (lf 1663115)) (node (lf 62129454243941) (lf 1022421581634715708) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155211) (lf 3457359) (lf 1153030368069730352) (lf 1155211)) (node (lf 1482805) (lf 1080990363466727526) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 1035947767908483156) (lf 14698569923) (lf 14698569923)) (node (lf 7584211047) (lf 7231862344203410636812) (lf 7584211047) (lf 7584211047))) (node (node (lf 1677910037) (lf 3416479) (lf 1153040265150922822) (lf 1677910037)) (node (lf 12416639129) (lf 126457662455886) (lf 12416639129) (lf 12416639129)) (node (lf 15101272265) (lf 1022420478901846028) (lf 15101272265) (lf 15101272265)) (node (lf 2007269) (lf 1153040261392826382) (lf 2007269) (lf 2007269))) (node (node (lf 15100813457) (lf 119855693643820) (lf 15100813457) (lf 15100813457)) (node (lf 1441185969646010400) (lf 138546787287084) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1144037465621479630) (lf 140754333941786) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 9445872513900345131196) (lf 1153018271696814102) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 139271) (lf 3309861) (lf 7305739405685070168100) (lf 139271)) (node (lf 90673421238057828838834188) (lf 123154362794068) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15906611397) (lf 1008908577555513402) (lf 15906611397) (lf 15906611397)) (node (lf 15638257833) (lf 140754334236734) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288604689) (lf 3440987) (lf 8191210153817619808312) (lf 3288604689)) (node (lf 103916265447589) (lf 13825065004) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400632852) (lf 8855419057754612645974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974385) (lf 7010609501709550452748) (lf 1974385) (lf 1974385))) (node (node (lf 14563877013) (lf 12080685108) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648923) (lf 131955757547606) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610245001371) (lf 1022424877082640398) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783975) (lf 7231844334202947633172) (lf 17114783975) (lf 17114783975))) (node (node (lf 88255274378863047984037892) (lf 819754097288069172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940559313576148996) (lf 1144046255204073516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15101321433) (lf 1022413883442593828) (lf 15101321433) (lf 15101321433)) (node (lf 141304358756543) (lf 7231844337501482516506) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1384581) (lf 3522869) (lf 8560081975002093977638) (lf 1384581)) (node (lf 1071953479747289230) (lf 1135024762902249558) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14966972559) (lf 9298167921729048674362) (lf 14966972559) (lf 14966972559)) (node (lf 811051) (lf 1022439175700070488) (lf 811051) (lf 811051))) (node (node (lf 10134659219) (lf 3457381) (lf 8560145037491505184828) (lf 10134659219)) (node (lf 34638307581975) (lf 123157382692916) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 9371954915616207143002) (lf 119311441748119) (lf 119311441748119)) (node (lf 974965) (lf 5903633721598635327502) (lf 974965) (lf 974965))) (node (node (lf 120409073868939) (lf 14630838362) (lf 120409073868939) (lf 120409073868939)) (node (lf 68723570860085) (lf 139653278580836) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353243) (lf 1022425976996937748) (lf 16980353243) (lf 16980353243)) (node (lf 16443449529) (lf 7969822183543728963604) (lf 16443449529) (lf 16443449529))) (node (node (lf 11342766243) (lf 1135006071070359604) (lf 11342766243) (lf 11342766243)) (node (lf 127008023044291) (lf 1144013269855010868) (lf 127008023044291) (lf 127008023044291)) (node (lf 827491) (lf 1022421580158320678) (lf 827491) (lf 827491)) (node (lf 3227907) (lf 6789194540624220913696) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 8191147090228696973344) (lf 90119)) (node (lf 12282290339) (lf 837769595309211702) (lf 12282290339) (lf 12282290339)) (node (lf 8486466157489772093574) (lf 8855446060660679245876) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859779) (lf 1130524463889874982) (lf 1859779) (lf 1859779))) (node (node (lf 1384601) (lf 3277113) (lf 1153029267886997542) (lf 1384601)) (node (lf 3288703017) (lf 1026940570868416602) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 9371981919621785370682) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056429) (lf 1044959922884509788) (lf 2056429) (lf 2056429))) (node (node (lf 12013723795) (lf 3178857) (lf 7969885255928744820796) (lf 12013723795)) (node (lf 101717107957927) (lf 139650057355316) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 9372081016405773746266) (lf 119311441649815) (lf 119311441649815)) (node (lf 974899) (lf 6493947546356924235790) (lf 974899) (lf 974899))) (node (node (lf 14832378011) (lf 15301927012) (lf 14832378011) (lf 14832378011)) (node (lf 68723570810925) (lf 139654083887216) (lf 68723570810925) (lf 68723570810925)) (node (lf 1826911) (lf 140752723279892) (lf 1826911) (lf 1826911)) (node (lf 1153056760913527000) (lf 7231970434992514236436) (lf 1153056760913527000) (lf 1153056760913527000)))) (node (node (node (lf 1335431) (lf 3260687) (lf 1153025968949411872) (lf 1335431)) (node (lf 11342766245) (lf 927843786745823290) (lf 11342766245) (lf 11342766245)) (node (lf 1908937) (lf 9371783759039157452854) (lf 1908937) (lf 1908937)) (node (lf 108203214782563847118798886) (lf 140754334122032) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476787339) (lf 3227973) (lf 8117423173124600873008) (lf 11476787339)) (node (lf 3959840787) (lf 1144037459580928096) (lf 3959840787) (lf 3959840787)) (node (lf 1080987069697294480) (lf 9371981930616901648462) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7584194605) (lf 6493929530858903093260) (lf 7584194605) (lf 7584194605))) (node (node (lf 10256632912558071889926) (lf 3391859) (lf 8191345265104976052286) (lf 10256632912558071889926)) (node (lf 9076653869361651826838) (lf 123157785346106) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 124809066274904) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859795) (lf 8117360104038119899150) (lf 1859795) (lf 1859795))) (node (node (lf 14832607373) (lf 98964972404780) (lf 14832607373) (lf 14832607373)) (node (lf 4228358201) (lf 1008908577555300396) (lf 4228358201) (lf 4228358201)) (node (lf 140202833862875) (lf 1022405086678351898) (lf 140202833862875) (lf 140202833862875)) (node (lf 68727329366109) (lf 6789122477532624715798) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1351813) (lf 3277083) (lf 6789149506826970382372) (lf 1351813)) (node (lf 1400995) (lf 1144016568994218042) (lf 1400995) (lf 1400995)) (node (lf 14698504331) (lf 9371981917422762115126) (lf 14698504331) (lf 14698504331)) (node (lf 62129454227529) (lf 1022438074309378108) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1216014781417381894) (lf 3408215) (lf 8560280138883256778800) (lf 1216014781417381894)) (node (lf 33538661720085) (lf 1135039056419192944) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995624981) (lf 1035951066443415636) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523735119) (lf 7010555458514021908492) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410069) (lf 3359103) (lf 8560280160873489334360) (lf 3825410069)) (node (lf 33539064487963) (lf 14630469716) (lf 33539064487963) (lf 33539064487963)) (node (lf 51133398212635) (lf 1044959917515800588) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023543) (lf 1153049057485979662) (lf 2023543) (lf 2023543))) (node (node (lf 11208532131) (lf 125353251864620) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1135024762163740716) (lf 13356277955) (lf 13356277955)) (node (lf 53332690051105) (lf 1022420480244023328) (lf 53332690051105) (lf 53332690051105)) (node (lf 69826975096895) (lf 8117414151631694954518) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 598033) (lf 3309863) (lf 1153025969217847332) (lf 598033)) (node (lf 11879637135) (lf 138547525812308) (lf 11879637135) (lf 11879637135)) (node (lf 1695823) (lf 8265105217603160948794) (lf 1695823) (lf 1695823)) (node (lf 16175145129) (lf 1044959921273897028) (lf 16175145129) (lf 16175145129))) (node (node (lf 10805715085) (lf 3244383) (lf 8560172056890246201400) (lf 10805715085)) (node (lf 9002857885867424759972) (lf 15301640236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775720983) (lf 9371954913417183887446) (lf 52232775720983) (lf 52232775720983)) (node (lf 1657386792527921200) (lf 8117540246923703418892) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 50031738707987) (lf 12483354682) (lf 50031738707987) (lf 50031738707987)) (node (lf 102816351084699) (lf 126458467762266) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1044959917650018318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577650871) (lf 6789140490831622602772) (lf 16577650871) (lf 16577650871))) (node (node (lf 125906229436579) (lf 98965106884660) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 8264979113515059462196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141302345490593) (lf 1022425978070679588) (lf 141302345490593) (lf 141302345490593)) (node (lf 9408965512754617893054) (lf 7305703371390492999706) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 286731) (lf 3227913) (lf 8117396142730743578656) (lf 286731)) (node (lf 8486322021408760414342) (lf 1008906381015384118) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047028807) (lf 8855464075059188760628) (lf 7047028807) (lf 7047028807)) (node (lf 64328208785445) (lf 140754334040102) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1138699) (lf 3440955) (lf 1153042462026727462) (lf 1138699)) (node (lf 7583703081) (lf 1080983766396960858) (lf 7583703081) (lf 7583703081)) (node (lf 15101190345) (lf 1080977167783460942) (lf 15101190345) (lf 15101190345)) (node (lf 2056431) (lf 140752723886174) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 8117540273311982485564) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 117659958689846) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 9371981940512506298464) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395718072385586) (lf 6493974567954688507918) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12684845197) (lf 16107217008) (lf 12684845197) (lf 12684845197)) (node (lf 16980091061) (lf 98961684070444) (lf 16980091061) (lf 16980091061)) (node (lf 53332690001999) (lf 1022408384944848918) (lf 53332690001999) (lf 53332690001999)) (node (lf 1153056760108089528) (lf 8117423157731438084116) (lf 1153056760108089528) (lf 1153056760108089528)))) (node (node (node (lf 1597579) (lf 3277077) (lf 8560172043696106668064) (lf 1597579)) (node (lf 11879653541) (lf 1008908580038639674) (lf 11879653541) (lf 11879653541)) (node (lf 6107553867) (lf 9371873831031705026614) (lf 6107553867) (lf 6107553867)) (node (lf 131407143297191) (lf 1022425979412856888) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7305793455477668479024) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 1035953267681312868) (lf 12148170899) (lf 12148170899)) (node (lf 5704933443) (lf 1008923970718318676) (lf 5704933443) (lf 5704933443)) (node (lf 16175177957) (lf 6051252709085342334988) (lf 16175177957) (lf 16175177957))) (node (node (lf 118209782145171) (lf 3539315) (lf 1153030369411907652) (lf 118209782145171)) (node (lf 3825639465) (lf 138550948364346) (lf 3825639465) (lf 3825639465)) (node (lf 103971162662587912732344344) (lf 1022399588180606988) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8389566565) (lf 1153022669206519822) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282853200012) (lf 102258474057733) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228325409) (lf 113255335444524) (lf 4228325409) (lf 4228325409)) (node (lf 122610245099727) (lf 1022420479841370138) (lf 122610245099727) (lf 122610245099727)) (node (lf 14020088513050138345532) (lf 1153011674626949142) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 188423) (lf 3277089) (lf 7305703376888051138596) (lf 188423)) (node (lf 12550758539) (lf 981897977524863054) (lf 12550758539) (lf 12550758539)) (node (lf 14832722061) (lf 8043708259921224646714) (lf 14832722061) (lf 14832722061)) (node (lf 13282160193960348811304) (lf 1130531062436134972) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 927820697673220230) (lf 3211609) (lf 1153049059767681072) (lf 927820697673220230)) (node (lf 93091568025198314593222676) (lf 1144046255204073479) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610181) (lf 1035953265466703956) (lf 64327403610181) (lf 64327403610181)) (node (lf 1974511) (lf 1153018271025725452) (lf 1974511) (lf 1974511))) (node (node (lf 5973155865) (lf 3473791) (lf 1153049062452035672) (lf 5973155865)) (node (lf 94905178124558541550665754) (lf 16107044948) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584816600607743361050) (lf 1022399588314824718) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 7986798679) (lf 7969669061156398088212) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013887651) (lf 131950455947308) (lf 12013887651) (lf 12013887651)) (node (lf 14161600707) (lf 1144034160575987756) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517664) (lf 1022435873407041568) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 14093884496544902398014) (lf 1153030366324899862) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1106053) (lf 3457325) (lf 8191327236412815376420) (lf 1106053)) (node (lf 12819194023) (lf 981902375437156438) (lf 12819194023) (lf 12819194023)) (node (lf 13893198023) (lf 8265123232001670463546) (lf 13893198023) (lf 13893198023)) (node (lf 1007725) (lf 1022438074980466758) (lf 1007725) (lf 1007725))) (node (node (lf 1319057) (lf 3408225) (lf 8560280143281303289912) (lf 1319057)) (node (lf 1499191) (lf 17046683692) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 9298239994716249522262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248952557) (lf 1153042460281896972) (lf 17248952557) (lf 17248952557))) (node (node (lf 1270064576834265106) (lf 1089620) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 9224218816401005428890) (lf 125359358771296) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718605909) (lf 1022405086275698708) (lf 68725718605909) (lf 68725718605909)) (node (lf 16577798361) (lf 6789194534027151147028) (lf 16577798361) (lf 16577798361))) (node (node (lf 8412526037914533249156) (lf 1026919677798285319) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 9371783757939645825076) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15101304993) (lf 1044959919126413348) (lf 15101304993) (lf 15101304993)) (node (lf 17249067233) (lf 1153024869035114522) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 548899) (lf 3178765) (lf 7010609512704666730528) (lf 548899)) (node (lf 3825541159) (lf 1035927978913873974) (lf 3825541159) (lf 3825541159)) (node (lf 13490512069) (lf 9372026952319524274228) (lf 13490512069) (lf 13490512069)) (node (lf 128108474179749) (lf 1022425978875985968) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812062219) (lf 3350935) (lf 8560118009296671146032) (lf 1812062219)) (node (lf 16174686353) (lf 1026943867054456839) (lf 16174686353) (lf 16174686353)) (node (lf 16174932113) (lf 9371909873022863589454) (lf 16174932113) (lf 16174932113)) (node (lf 1859755) (lf 6493893502061884063756) (lf 1859755) (lf 1859755))) (node (node (lf 10182836929063844724740) (lf 3285391) (lf 8560280145480326545468) (lf 10182836929063844724740)) (node (lf 105015642841239) (lf 126456051843126) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 9298194966416557129828) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007251) (lf 8560009904213916385294) (lf 2007251) (lf 2007251))) (node (node (lf 12684894357) (lf 16912523388) (lf 12684894357) (lf 12684894357)) (node (lf 8523341883) (lf 1135006070465789996) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451415) (lf 1022424877619511318) (lf 69825364451415) (lf 69825364451415)) (node (lf 1040507) (lf 8560262109091584475156) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7158066364012550996100) (lf 3211543) (lf 8117540257918819696672) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 1035930177937129530) (lf 15637815465) (lf 15637815465)) (node (lf 1695947) (lf 1144014369366638646) (lf 1695947) (lf 1695947)) (node (lf 9076843046387410583718) (lf 1044959920468590648) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1206988890263601156) (lf 3293511) (lf 1153029268558086192) (lf 1206988890263601156)) (node (lf 12550824099) (lf 1144039658134208519) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 1144031961552699476) (lf 14698602707) (lf 14698602707)) (node (lf 1941733) (lf 8117288045344570212364) (lf 1941733) (lf 1941733))) (node (node (lf 963870386017198214) (lf 3219847) (lf 1153042464039993412) (lf 963870386017198214)) (node (lf 101717107974297) (lf 119860592590926) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101272279) (lf 1022408384273760268) (lf 15101272279) (lf 15101272279)) (node (lf 7852564533) (lf 1153029266276384782) (lf 7852564533) (lf 7852564533))) (node (node (lf 6509830169) (lf 9060384812) (lf 6509830169) (lf 6509830169)) (node (lf 4094042145) (lf 123151745450028) (lf 4094042145) (lf 4094042145)) (node (lf 9371954918371161194702) (lf 1022439171539320858) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 139104664395965) (lf 7010555464011580047382) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1237127) (lf 3195173) (lf 1153018272636338212) (lf 1237127)) (node (lf 33538124849165) (lf 1135020364721520718) (lf 33538124849165) (lf 33538124849165)) (node (lf 1941725) (lf 9371873833230728282170) (lf 1941725) (lf 1941725)) (node (lf 16175145191) (lf 1022425979815510078) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473615) (lf 3342681) (lf 1153024871048380472) (lf 3288473615)) (node (lf 103915996995749) (lf 12080021548) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135043605) (lf 1144046255204073556) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114718415) (lf 8191183108030599725068) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563877015) (lf 360453) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559987) (lf 123159664394326) (lf 105016045559987) (lf 105016045559987)) (node (lf 121510733439179) (lf 1022408384407977998) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023655) (lf 1153006176934510612) (lf 2023655) (lf 2023655))) (node (node (lf 55528357437477) (lf 139646432804871) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042021443) (lf 1135032458745249836) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025212121) (lf 140752723378208) (lf 123710025212121) (lf 123710025212121)) (node (lf 141304358953151) (lf 1153049058022850582) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1646727) (lf 3375413) (lf 6789194543922755797030) (lf 1646727)) (node (lf 16040583311) (lf 1026938371710943318) (lf 16040583311) (lf 16040583311)) (node (lf 16040714439) (lf 9371927876426256826426) (lf 16040714439) (lf 16040714439)) (node (lf 909387) (lf 140754334302278) (lf 909387) (lf 909387))) (node (node (lf 1812111379) (lf 3375461) (lf 7969849227131725791292) (lf 1812111379)) (node (lf 31339772698647) (lf 12080283700) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 8486511200076538052698) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175145137) (lf 6493920524759159963662) (lf 16175145137) (lf 16175145137))) (node (node (lf 12550627467) (lf 14362001415) (lf 12550627467) (lf 12550627467)) (node (lf 4094124077) (lf 139653010145376) (lf 4094124077) (lf 4094124077)) (node (lf 15101305051) (lf 1022418280415428628) (lf 15101305051) (lf 15101305051)) (node (lf 17248985273) (lf 1153018271562596372) (lf 17248985273) (lf 17248985273))) (node (node (lf 10846928731713944436742) (lf 1080962874132037637) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 127007083520195) (lf 1026919677798547508) (lf 127007083520195) (lf 127007083520195)) (node (lf 17248821409) (lf 1022418281623388198) (lf 17248821409) (lf 17248821409)) (node (lf 1157564759124345056) (lf 6493992592248802672672) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 1153024869437767712) (lf 1335429)) (node (lf 7046766629) (lf 1135007170716205110) (lf 7046766629) (lf 7046766629)) (node (lf 1646789) (lf 8043618185729653817398) (lf 1646789) (lf 1646789)) (node (lf 9003074083391570215076) (lf 1044959919931719728) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403029131) (lf 3522881) (lf 8117414165925346115632) (lf 10403029131)) (node (lf 3959857203) (lf 1080987063388209159) (lf 3959857203) (lf 3959857203)) (node (lf 1843345) (lf 9298167932724164952142) (lf 1843345) (lf 1843345)) (node (lf 9224444023323630321834) (lf 6493920523659648335884) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12147925139) (lf 3457393) (lf 1153049060572987452) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 113262180548666) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 9372026979807314968678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 1153012773601722382) (lf 2023635) (lf 2023635))) (node (node (lf 14832607393) (lf 17046741118) (lf 14832607393) (lf 14832607393)) (node (lf 140200551866551) (lf 1144014369366392876) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913288357932669026390) (lf 1022439171270885398) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 2089211) (lf 1153049057888632852) (lf 2089211) (lf 2089211)))) (node (node (node (lf 303109) (lf 3326231) (lf 8560280130087163756576) (lf 303109)) (node (lf 3020251171) (lf 1135009369739460666) (lf 3020251171) (lf 3020251171)) (node (lf 13893198019) (lf 9371954895824997842998) (lf 13893198019) (lf 13893198019)) (node (lf 57731273498697) (lf 1022424880169648188) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187981) (lf 3490127) (lf 8117540266714912718896) (lf 1187981)) (node (lf 31339638579237) (lf 1135033558861054054) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569875) (lf 1080983764853276756) (lf 14698569875) (lf 14698569875)) (node (lf 8523751535) (lf 1153011673955860492) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797335) (lf 3441021) (lf 8191345269503022563398) (lf 2214797335)) (node (lf 12416622761) (lf 131955220676686) (lf 12416622761) (lf 12416622761)) (node (lf 15101272217) (lf 1022424876948422668) (lf 15101272217) (lf 15101272217)) (node (lf 2007221) (lf 8191345238716696985614) (lf 2007221) (lf 2007221))) (node (node (lf 123156108083344) (lf 119855827861548) (lf 123156108083344) (lf 123156108083344)) (node (lf 1441185969645944864) (lf 139646433132588) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1144037465621446862) (lf 1022407286104293408) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 9445872513900345000124) (lf 8560117995003019984918) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 204807) (lf 3326245) (lf 8560118002699601379364) (lf 204807)) (node (lf 11879669927) (lf 125351037140999) (lf 11879669927) (lf 11879669927)) (node (lf 14832672909) (lf 1026922976333430842) (lf 14832672909) (lf 14832672909)) (node (lf 16175145189) (lf 1022425980218163268) (lf 16175145189) (lf 16175145189))) (node (node (lf 9731956877) (lf 3473755) (lf 8560145035292481929272) (lf 9731956877)) (node (lf 103916265447573) (lf 688172) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726246480931749908) (lf 9298140915524447191126) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657386792662171752) (lf 1153024868095590412) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 12416458905) (lf 12080701492) (lf 12416458905) (lf 12416458905)) (node (lf 103916399583387) (lf 138552827412566) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675210) (lf 1022425976594284558) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17114783959) (lf 7969714097152671875092) (lf 17114783959) (lf 17114783959))) (node (node (lf 88255274414891845003001860) (lf 837768495663366196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 1144052852273938476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345490649) (lf 1022418281489170468) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445881521099734106334) (lf 7305631313796454940698) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1646725) (lf 3408183) (lf 1153018272770555942) (lf 1646725)) (node (lf 1071961176731369614) (lf 1144031962022789206) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 16040714383) (lf 9371954898024021098554) (lf 16040714383) (lf 16040714383)) (node (lf 614443) (lf 1044959922616074328) (lf 614443) (lf 614443))) (node (node (lf 10403094675) (lf 3359079) (lf 1153025970828460092) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 125356405981236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 9371972930014716657754) (lf 122610110881991) (lf 122610110881991)) (node (lf 958547) (lf 6124994650483552600078) (lf 958547) (lf 958547))) (node (node (lf 981886983751221386) (lf 15033475168) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860077) (lf 131956831289446) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980386013) (lf 1022435872601735188) (lf 16980386013) (lf 16980386013)) (node (lf 17248887001) (lf 8117396136133673811988) (lf 17248887001) (lf 17248887001))) (node (node (lf 100616656707747) (lf 1135006071204577332) (lf 100616656707747) (lf 100616656707747)) (node (lf 127008023109831) (lf 8265123228703135580212) (lf 127008023109831) (lf 127008023109831)) (node (lf 843875) (lf 1022424878693253158) (lf 843875) (lf 843875)) (node (lf 3260675) (lf 7231916398394055458848) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 8560081971703559094304) (lf 155655)) (node (lf 15503515811) (lf 927841587722567734) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 9298167918430513791028) (lf 1646665) (lf 1646665)) (node (lf 1859747) (lf 1022439172344627238) (lf 1859747) (lf 1859747))) (node (node (lf 1646745) (lf 3309881) (lf 1153030367398641702) (lf 1646745)) (node (lf 62125695672361) (lf 1035947769988956250) (lf 62125695672361) (lf 62125695672361)) (node (lf 1843407) (lf 9298239979323086733370) (lf 1843407) (lf 1843407)) (node (lf 1941707) (lf 140752723869788) (lf 1941707) (lf 1941707))) (node (node (lf 14161207443) (lf 3211625) (lf 8117459208518689669180) (lf 14161207443)) (node (lf 101717107957911) (lf 102266795671606) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415255) (lf 9298185957018279116896) (lf 135804250415255) (lf 135804250415255)) (node (lf 811091) (lf 1153006176531857422) (lf 811091) (lf 811091))) (node (node (lf 10403094669) (lf 15436128358) (lf 10403094669) (lf 10403094669)) (node (lf 12685107381) (lf 139654889193596) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034775) (lf 140754333892628) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153056760913526968) (lf 7969840197942238478356) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 1597575) (lf 3178773) (lf 7305793446681575456800) (lf 1597575)) (node (lf 11879653543) (lf 102263641767994) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 8265069186607118663734) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563297027211302) (lf 1022420481854636088) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624270987) (lf 3260741) (lf 8191210149419573297200) (lf 13624270987)) (node (lf 12282405043) (lf 1144037459110920199) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 9298239990318203011150) (lf 1728595) (lf 1728595)) (node (lf 8389501029) (lf 1153003977374351372) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256777027746147745798) (lf 3424627) (lf 1153042463637340222) (lf 10256777027746147745798)) (node (lf 9076653868811560468630) (lf 125356808634426) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 127558583541864) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859763) (lf 8560081961807954444302) (lf 1859763) (lf 1859763))) (node (node (lf 846764701211852940) (lf 98965106622508) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4228358193) (lf 1026922976333217836) (lf 4228358193) (lf 4228358193)) (node (lf 123710025162959) (lf 1022407285701640218) (lf 123710025162959) (lf 123710025162959)) (node (lf 14020088513050675347548) (lf 7969714098252183502870) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1613957) (lf 3178785) (lf 6789194542823244169252) (lf 1613957)) (node (lf 1532075) (lf 113258758045774) (lf 1532075) (lf 1532075)) (node (lf 1663173) (lf 9298239977124063477814) (lf 1663173) (lf 1663173)) (node (lf 62129454227497) (lf 1130524465366270012) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9731956875) (lf 3424599) (lf 1153042462697816112) (lf 9731956875)) (node (lf 93091568025198314593337380) (lf 1135039056553410672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 1080987063388209236) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194343) (lf 7231916387398939181068) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972893717) (lf 3383707) (lf 1153042465382170712) (lf 5972893717)) (node (lf 34638576115739) (lf 15033172052) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584825608357357961290) (lf 140752723214348) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800679) (lf 5903633724897170210836) (lf 8523800679) (lf 8523800679))) (node (node (lf 11476967587) (lf 126452763508780) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1144031961552699436) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 1022421579755667488) (lf 53332690018337) (lf 53332690018337)) (node (lf 69826438225983) (lf 8191201127926667378710) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 598041) (lf 3375405) (lf 1153029267752779812) (lf 598041)) (node (lf 12819243151) (lf 139646903238740) (lf 12819243151) (lf 12819243151)) (node (lf 52232104501263) (lf 8855401027962940342330) (lf 52232104501263) (lf 52232104501263)) (node (lf 8855486620552901755048) (lf 140752723673156) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879456909) (lf 3318163) (lf 1153030368606601272) (lf 11879456909)) (node (lf 9002857885867424759956) (lf 15435874348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 8486529212276024311894) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952559) (lf 1153040261258608652) (lf 17248952559) (lf 17248952559))) (node (node (lf 50031738707979) (lf 13825515598) (lf 50031738707979) (lf 50031738707979)) (node (lf 9224227824150620029098) (lf 131956025983066) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 140752723230734) (lf 1810525) (lf 1810525)) (node (lf 17249001705) (lf 7231862348601457147924) (lf 17249001705) (lf 17249001705))) (node (node (lf 125906229469349) (lf 981883683739484212) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 8412553066105004310580) (lf 1630279) (lf 1630279)) (node (lf 15101305049) (lf 1022435873675477028) (lf 15101305049) (lf 15101305049)) (node (lf 17249067261) (lf 8117360110635189665818) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548875) (lf 3260681) (lf 8191183119025716002848) (lf 548875)) (node (lf 1384489) (lf 1008906381149601846) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 9298185932829023305780) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280644) (lf 1022418282294476848) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1006739467) (lf 3473723) (lf 7969822198936891752496) (lf 1006739467)) (node (lf 7583703057) (lf 1135026961791287386) (lf 7583703057) (lf 7583703057)) (node (lf 16174932169) (lf 1135020364117213262) (lf 16174932169) (lf 16174932169)) (node (lf 1958091) (lf 140753059471464) (lf 1958091) (lf 1958091))) (node (node (lf 1220629) (lf 3359083) (lf 8191327249606954909756) (lf 1220629)) (node (lf 101717107859607) (lf 119858981978166) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 9298240000213807661152) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023669) (lf 6789122473134578204686) (lf 2023669) (lf 2023669))) (node (node (lf 14832328845) (lf 16107044871) (lf 14832328845) (lf 14832328845)) (node (lf 138551150198964) (lf 981883680853491756) (lf 138551150198964) (lf 138551150198964)) (node (lf 69825498701911) (lf 1022413882503069718) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153055660596461752) (lf 8560172037099036901396) (lf 1153055660596461752) (lf 1153055660596461752)))) (node (node (node (lf 1335443) (lf 3293461) (lf 1153029267484344352) (lf 1335443)) (node (lf 12416524453) (lf 1008908580172857402) (lf 12416524453) (lf 12416524453)) (node (lf 5302214667) (lf 963870381587464246) (lf 5302214667) (lf 5302214667)) (node (lf 135805189808295) (lf 1022435875017654328) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 3211591) (lf 8117450194722365145136) (lf 1155085)) (node (lf 12550856883) (lf 1080989263820882020) (lf 12550856883) (lf 12550856883)) (node (lf 5704933395) (lf 1026938369496236116) (lf 5704933395) (lf 5704933395)) (node (lf 16980517101) (lf 6125039685380314759180) (lf 16980517101) (lf 16980517101))) (node (node (lf 819738705199775878) (lf 3252619) (lf 8191327254005001420868) (lf 819738705199775878)) (node (lf 3825639449) (lf 139650460008506) (lf 3825639449) (lf 3825639449)) (node (lf 12691760790363645214744) (lf 1022401787203895308) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8389566549) (lf 7010609502809062080526) (lf 8389566549) (lf 8389566549))) (node (node (lf 990895282450497676) (lf 102263507337260) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4228259873) (lf 1144027563506122796) (lf 4228259873) (lf 4228259873)) (node (lf 140202699612375) (lf 1022424877887946778) (lf 140202699612375) (lf 140202699612375)) (node (lf 114852565098911132447113276) (lf 7305658333195195957270) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 319495) (lf 3359011) (lf 7969786163542802956324) (lf 319495)) (node (lf 33538393350181) (lf 1008919575154917454) (lf 33538393350181) (lf 33538393350181)) (node (lf 1810629) (lf 8265069188806141919290) (lf 1810629) (lf 1810629)) (node (lf 13282160193960214593576) (lf 140752723607612) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1187857) (lf 3227993) (lf 7969840217733447778360) (lf 1187857)) (node (lf 103916265447603) (lf 1144046255808168048) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972254741) (lf 1144039658134208596) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114718439) (lf 7010591487311040937996) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893333) (lf 3506559) (lf 8560289170271767347292) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 16912449620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825607806998102042) (lf 1022401787338113038) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798647) (lf 1153003977911222292) (lf 7986798647) (lf 7986798647))) (node (node (lf 8338730055520019054755) (lf 138547391594540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 1035951066443415596) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457348640) (lf 1022438072430329888) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 14093884496544365527102) (lf 8191345243114743496726) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1187975) (lf 3506477) (lf 1153040262869221412) (lf 1187975)) (node (lf 12819193999) (lf 981902375571374166) (lf 12819193999) (lf 12819193999)) (node (lf 14966972619) (lf 8412697184591615311930) (lf 14966972619) (lf 14966972619)) (node (lf 893003) (lf 1022439174492110918) (lf 893003) (lf 893003))) (node (node (lf 1450129) (lf 3440993) (lf 1153042463234687032) (lf 1450129)) (node (lf 34638441930803) (lf 100067638165556) (lf 34638441930803) (lf 34638441930803)) (node (lf 103366625961301253300994070) (lf 9372026971011221946454) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175177905) (lf 1153043559793541132) (lf 16175177905) (lf 16175177905))) (node (node (lf 1270064576834265098) (lf 688135) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 9224227823600260169882) (lf 126458870415456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057749) (lf 1022407285298987028) (lf 68725987057749) (lf 68725987057749)) (node (lf 16577667257) (lf 7010555462912068419604) (lf 16577667257) (lf 16577667257))) (node (node (lf 1026919682161262724) (lf 1026919680147488820) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 9371873829932193398836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248821465) (lf 140752723410980) (lf 17248821465) (lf 17248821465)) (node (lf 17249050865) (lf 1153030366593335322) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 7969840204539308245024) (lf 77978150488493595035746308)) (node (lf 7046766631) (lf 1080963975053443126) (lf 7046766631) (lf 7046766631)) (node (lf 1646791) (lf 9372080995515052818484) (lf 1646791) (lf 1646791)) (node (lf 9003074085041039229124) (lf 1022435874480783408) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 2885902347) (lf 3375425) (lf 1153022671488221232) (lf 2885902347)) (node (lf 131953274978448) (lf 1026943869403299936) (lf 131953274978448) (lf 131953274978448)) (node (lf 1843401) (lf 8265123242996786741326) (lf 1843401) (lf 1843401)) (node (lf 2056395) (lf 8117206980551277395980) (lf 2056395) (lf 2056395))) (node (node (lf 10182981044251920580612) (lf 3375473) (lf 1153042463503122492) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 131953610063926) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 9371981942711529554020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007219) (lf 1153009475066789902) (lf 2007219) (lf 2007219))) (node (node (lf 14832378005) (lf 16912449543) (lf 14832378005) (lf 14832378005)) (node (lf 8523341879) (lf 1144013269854748716) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451407) (lf 1022425977131155478) (lf 69825364451407) (lf 69825364451407)) (node (lf 1007707) (lf 8560280123490093989908) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1089541) (lf 3227927) (lf 8191327234213792120864) (lf 1089541)) (node (lf 15637881001) (lf 1080966174076698682) (lf 15637881001) (lf 15637881001)) (node (lf 1663171) (lf 9298122883533751631926) (lf 1663171) (lf 1663171)) (node (lf 9076870067985174806694) (lf 140752723574840) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1206988890464952324) (lf 3342663) (lf 8117459201921619902512) (lf 1206988890464952324)) (node (lf 12550824083) (lf 1144039658738401380) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 1008926169741606996) (lf 14430134467) (lf 14430134467)) (node (lf 2072813) (lf 8560009903114404757516) (lf 2072813) (lf 2072813))) (node (node (lf 963870385950048390) (lf 3375485) (lf 1153049061109858372) (lf 963870385950048390)) (node (lf 12416639157) (lf 123159127523406) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 1022413881831981068) (lf 14564384969) (lf 14564384969)) (node (lf 7852433461) (lf 1153030365788028942) (lf 7852433461) (lf 7852433461))) (node (node (lf 6509830161) (lf 117656670355500) (lf 6509830161) (lf 6509830161)) (node (lf 3825606689) (lf 126450682986540) (lf 3825606689) (lf 3825606689)) (node (lf 1008928926708973774) (lf 1044959918455324698) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 139104127525053) (lf 8117360108436166410262) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1368199) (lf 3227941) (lf 6936804524210208047140) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 117656804573268) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1810573) (lf 963872580610719802) (lf 1810573) (lf 1810573)) (node (lf 132506789404841) (lf 1022435875420307518) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214731789) (lf 3359067) (lf 7969849224932702535736) (lf 2214731789)) (node (lf 103915996995733) (lf 12214255660) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400632900) (lf 1144052852273938516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089199) (lf 8560117989505461846028) (lf 2089199) (lf 2089199))) (node (node (lf 10805780629) (lf 1089580) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559979) (lf 125358687682646) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733439131) (lf 1022413881966198798) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023639) (lf 6493974571253223391252) (lf 2023639) (lf 2023639))) (node (node (lf 55528894341157) (lf 139647037456428) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042054213) (lf 1144039658134208556) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321437) (lf 140754333990944) (lf 15101321437) (lf 15101321437)) (node (lf 141304358887647) (lf 6493974574551758274586) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1187973) (lf 3424565) (lf 8117360117232259432486) (lf 1187973)) (node (lf 855780697633505422) (lf 1080981567373705302) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 13893165199) (lf 8412724206189379584058) (lf 13893165199) (lf 13893165199)) (node (lf 909355) (lf 990910671921840216) (lf 909355) (lf 909355))) (node (node (lf 5570207763) (lf 3391845) (lf 8117423179721670639676) (lf 5570207763)) (node (lf 34638307680279) (lf 117659824472116) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610110882003) (lf 8855446081551400173658) (lf 122610110882003) (lf 122610110882003)) (node (lf 17248952497) (lf 8117234003248553295886) (lf 17248952497) (lf 17248952497))) (node (node (lf 14698111115) (lf 14362402902) (lf 14698111115) (lf 14698111115)) (node (lf 8389107771) (lf 126459138850916) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 1022420479438716948) (lf 16980353243) (lf 16980353243)) (node (lf 16443580633) (lf 7010591491709087449108) (lf 16443580633) (lf 16443580633))) (node (node (lf 10847144904496058220550) (lf 1080962875541815348) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 118211393151171) (lf 1080962874132299828) (lf 118211393151171) (lf 118211393151171)) (node (lf 9445746397716005191840) (lf 1022420480646676518) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162371) (lf 8117306070738196004896) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 7969849211738563002400) (lf 1597573)) (node (lf 3825606697) (lf 1144014369836744758) (lf 3825606697) (lf 3825606697)) (node (lf 14564270277) (lf 8264979114614571089974) (lf 14564270277) (lf 14564270277)) (node (lf 1892455) (lf 140749300326448) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3547567) (lf 8191201142220318539824) (lf 11476770955)) (node (lf 3959873587) (lf 1080987064931844192) (lf 3959873587) (lf 3959873587)) (node (lf 1974417) (lf 9371954909019137376334) (lf 1974417) (lf 1974417)) (node (lf 1941613) (lf 7231790286609372577804) (lf 1941613) (lf 1941613))) (node (node (lf 12147957909) (lf 3482023) (lf 1153029269497610302) (lf 12147957909)) (node (lf 9076653869361651925158) (lf 12482936890) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 9372081023002843512934) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023603) (lf 6789194530728616263694) (lf 2023603) (lf 2023603))) (node (node (lf 12684796045) (lf 17046683655) (lf 12684796045) (lf 12684796045)) (node (lf 17114325179) (lf 102260219002924) (lf 17114325179) (lf 17114325179)) (node (lf 12913288357382577635406) (lf 1044959918186889238) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 2056411) (lf 6493947550754970746902) (lf 2056411) (lf 2056411)))) (node (node (node (lf 565253) (lf 3162395) (lf 1153042461624074272) (lf 565253)) (node (lf 3959791659) (lf 1144016568389681157) (lf 3959791659) (lf 3959791659)) (node (lf 14698537163) (lf 8486529194683838267446) (lf 14698537163) (lf 14698537163)) (node (lf 57731273498665) (lf 1022425979681292348) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1171471) (lf 3375445) (lf 8191327243009885143088) (lf 1171471)) (node (lf 33538930286629) (lf 1135033558995271782) (lf 33538930286629) (lf 33538930286629)) (node (lf 981902380672499858) (lf 1135026961187029076) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7584211023) (lf 6494001588452941152268) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825410071) (lf 3473789) (lf 1153042464174211142) (lf 3825410071)) (node (lf 12416622745) (lf 138552290541646) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 1022425976460066828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980549861) (lf 8560280120191559106574) (lf 16980549861) (lf 16980549861))) (node (node (lf 1335331) (lf 123154228576300) (lf 1335331) (lf 1335331)) (node (lf 1441184869865881632) (lf 981902372551442476) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1144036915530088654) (lf 1022408385615937568) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 9445872513899808129212) (lf 7010609507207108591638) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 598023) (lf 3162407) (lf 1153022670682914852) (lf 598023)) (node (lf 12819243179) (lf 125353386082388) (lf 12819243179) (lf 12819243179)) (node (lf 15906414733) (lf 1080966172667183162) (lf 15906414733) (lf 15906414733)) (node (lf 15638241481) (lf 1022435875822960708) (lf 15638241481) (lf 15638241481))) (node (node (lf 10805715087) (lf 3490139) (lf 1153025970560024632) (lf 10805715087)) (node (lf 101716973625493) (lf 14362001452) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400518164) (lf 9371927891819419615318) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577312605488510992432) (lf 8117423153333391573004) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563942553) (lf 12214902838) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276715) (lf 139652339056726) (lf 105015911276715) (lf 105015911276715)) (node (lf 9224371956933029675162) (lf 1022435872199081998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114783927) (lf 8117288049742616723476) (lf 17114783927) (lf 17114783927))) (node (node (lf 88255274414894044026257412) (lf 837768495797583924) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910847266820) (lf 9371765743541136310324) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 123710025179297) (lf 1022420480512458788) (lf 123710025179297) (lf 123710025179297)) (node (lf 9445881521099734106302) (lf 1153009475872096282) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1253521) (lf 3424567) (lf 8560118003799113007142) (lf 1253521)) (node (lf 1071961176731336846) (lf 1008926172224684122) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 122609439695047) (lf 8855464078357723643962) (lf 122609439695047) (lf 122609439695047)) (node (lf 109412288176133264657432618) (lf 140752723837016) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013707411) (lf 3408231) (lf 7969876248729490063420) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 126455917625396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 9298194960918998990938) (lf 135804653084887) (lf 135804653084887)) (node (lf 958515) (lf 6493929531958414721038) (lf 958515) (lf 958515))) (node (node (lf 10805797013) (lf 15033491552) (lf 10805797013) (lf 10805797013)) (node (lf 4094074925) (lf 138553901154406) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 1022438071625023508) (lf 1843421) (lf 1843421)) (node (lf 17248886969) (lf 8560117993903508357140) (lf 17248886969) (lf 17248886969))) (node (node (lf 12282306727) (lf 1144013270325116980) (lf 12282306727) (lf 12282306727)) (node (lf 7896134315035445444742) (lf 8855419039062914973748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811043) (lf 1022425978204897318) (lf 811043) (lf 811043)) (node (lf 3293443) (lf 7305703374689027883040) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 548871) (lf 3178761) (lf 1153018272367902752) (lf 548871)) (node (lf 127005875298467) (lf 963870384741597238) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 9371954894725486215220) (lf 4899528773) (lf 4899528773)) (node (lf 1876069) (lf 1044959919260631078) (lf 1876069) (lf 1876069))) (node (node (lf 1646761) (lf 3359035) (lf 1153040263003439142) (lf 1646761)) (node (lf 3288702993) (lf 1035947770123173978) (lf 3288702993) (lf 3288702993)) (node (lf 1974479) (lf 9372026955618059157562) (lf 1974479) (lf 1974479)) (node (lf 1941675) (lf 140754334482524) (lf 1941675) (lf 1941675))) (node (node (lf 12013756563) (lf 3260777) (lf 8191246184813662093372) (lf 12013756563)) (node (lf 105015777091751) (lf 113261912113206) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 9371972933313251541088) (lf 122609976631495) (lf 122609976631495)) (node (lf 811059) (lf 6051252710184853962766) (lf 811059) (lf 811059))) (node (node (lf 12684845205) (lf 15436144742) (lf 12684845205) (lf 12684845205)) (node (lf 139100906021045) (lf 837768490630152236) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034767) (lf 1022405086409916438) (lf 53332690034767) (lf 53332690034767)) (node (lf 1153056760913395896) (lf 8117414150532183326740) (lf 1153056760913395896) (lf 1153056760913395896)))) (node (node (node (lf 1204363) (lf 3195157) (lf 7969876233336327274528) (lf 1204363)) (node (lf 12416524455) (lf 963872583899070522) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 8486430115492035936310) (lf 1663051) (lf 1663051)) (node (lf 131407277777095) (lf 1022421581366280248) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476885643) (lf 3293509) (lf 8560145030894435418160) (lf 11476885643)) (node (lf 12550840499) (lf 1144037459715145824) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 9372026966613175435342) (lf 5839167571) (lf 5839167571)) (node (lf 7315693613) (lf 6493947545257412608012) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517546404981246148614) (lf 3473779) (lf 1153043563148984382) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 126456320278586) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 1022395190134030348) (lf 53332287332425) (lf 53332287332425)) (node (lf 1728691) (lf 1153018271159943182) (lf 1728691) (lf 1728691))) (node (node (lf 990879889287708812) (lf 100064484048940) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228358177) (lf 1135009369000722476) (lf 4228358177) (lf 4228358177)) (node (lf 140202833862871) (lf 1022413882771505178) (lf 140202833862871) (lf 140202833862871)) (node (lf 14020088513050675347516) (lf 8117288050842128351254) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1105927) (lf 3211553) (lf 6936768495413189017636) (lf 1105927)) (node (lf 1400971) (lf 963883578881130574) (lf 1400971) (lf 1400971)) (node (lf 1810635) (lf 9372026953419035902006) (lf 1810635) (lf 1810635)) (node (lf 108807456308923179341512744) (lf 1022439173821022268) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13892722831) (lf 3473751) (lf 8560289146082511536176) (lf 13892722831)) (node (lf 93091568025198314593337364) (lf 1144046255204073477) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133264076869) (lf 1135030259721961556) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114734831) (lf 7305703363693911605260) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825475609) (lf 3408255) (lf 8560289168072744091736) (lf 3825475609)) (node (lf 32439015923739) (lf 15301640276) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 140754333827084) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523800663) (lf 6789077440436839301140) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013838499) (lf 126452897726508) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1008926169741606956) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800609) (lf 1022424878290599968) (lf 53332555800609) (lf 53332555800609)) (node (lf 14093884496544902529118) (lf 1153024868766679062) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 598057) (lf 3391789) (lf 1153030367264423972) (lf 598057)) (node (lf 16040583345) (lf 139646433132551) (lf 16040583345) (lf 16040583345)) (node (lf 12322920488879339946054) (lf 9298122885732774887482) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 909421) (lf 140754334285892) (lf 909421) (lf 909421))) (node (node (lf 1187981) (lf 3342687) (lf 8117540271112959230008) (lf 1187981)) (node (lf 9002839869819446395028) (lf 16107044908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641470535) (lf 9371972927815693402198) (lf 52232641470535) (lf 52232641470535)) (node (lf 16175194289) (lf 8191345237617185357836) (lf 16175194289) (lf 16175194289))) (node (node (lf 1270046982567772170) (lf 13825531982) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 9224227824150620029082) (lf 138553095848026) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817045) (lf 140754333843470) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249001689) (lf 8560027921910960783380) (lf 17249001689) (lf 17249001689))) (node (node (lf 810740302977712260) (lf 1008905281503756340) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 47834057990211) (lf 8855274923874838855732) (lf 47834057990211) (lf 47834057990211)) (node (lf 141302345474265) (lf 1022438072698765348) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304359002353) (lf 1153018271965249562) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 286739) (lf 3293449) (lf 8560118000500578123808) (lf 286739)) (node (lf 2751782949) (lf 1026920779524898870) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 9371972909123995729972) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076773038304280612) (lf 1022420481317765168) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812045835) (lf 3506491) (lf 8117396151526836600880) (lf 1812045835)) (node (lf 11216124826914660876304) (lf 1135026961925505114) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16175079631) (lf 8043744299713359953998) (lf 16175079631) (lf 16175079631)) (node (lf 1958059) (lf 140754334580840) (lf 1958059) (lf 1958059))) (node (node (lf 46732801122323) (lf 3391851) (lf 1153040264479834172) (lf 46732801122323)) (node (lf 135802102669479) (lf 123157516910646) (lf 135802102669479) (lf 135802102669479)) (node (lf 122609976533143) (lf 9372026976508780085344) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 7231844330904412749838) (lf 2056437) (lf 2056437))) (node (node (lf 14832607387) (lf 16107233392) (lf 14832607387) (lf 14832607387)) (node (lf 1564735) (lf 1008905279020367916) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 1022418280549646358) (lf 69825498701903) (lf 69825498701903)) (node (lf 2056315) (lf 1153029266679037972) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 3326229) (lf 8560181050895361425440) (lf 1597587)) (node (lf 15637749925) (lf 1026922978548154426) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 1035927976699134006) (lf 6107521091) (lf 6107521091)) (node (lf 9076870068535266394310) (lf 1022438074040942648) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887652990688889487364) (lf 3227975) (lf 8191237171017337569328) (lf 9887652990688889487364)) (node (lf 12282388643) (lf 1135032459349426276) (lf 12282388643) (lf 12282388643)) (node (lf 6107619411) (lf 1080981565829988436) (lf 6107619411) (lf 6107619411)) (node (lf 1974509) (lf 6493974566855176880140) (lf 1974509) (lf 1974509))) (node (node (lf 963853893275631750) (lf 3449251) (lf 8560262135479863541828) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 13825114190) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210438467608) (lf 1022405085738827788) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8389566517) (lf 1153024868229808142) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282853150860) (lf 102263641554988) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 4094107697) (lf 117653516222508) (lf 4094107697) (lf 4094107697)) (node (lf 140202699612367) (lf 1022435873004388378) (lf 140202699612367) (lf 140202699612367)) (node (lf 141304224653501) (lf 1153012774138593302) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 581639) (lf 3424547) (lf 8117360116132747804708) (lf 581639)) (node (lf 26941055082509) (lf 1008919575289135182) (lf 26941055082509) (lf 26941055082509)) (node (lf 1941701) (lf 8855364999165921312826) (lf 1941701) (lf 1941701)) (node (lf 15638257893) (lf 140754334220348) (lf 15638257893) (lf 15638257893))) (node (node (lf 1140973581) (lf 3277145) (lf 8117414170323392626744) (lf 1140973581)) (node (lf 101716973740197) (lf 1144052852743716988) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995510293) (lf 1135033558256894036) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040911055) (lf 7305739392490930634764) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780631) (lf 3539327) (lf 1153043565162250332) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 17046683732) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350227) (lf 1022405085873045518) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986667575) (lf 5903651739295679725588) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 138547525812268) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 1135030259721961516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457315872) (lf 1022439171941974048) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 115457101795695841518534718) (lf 1153042460952985622) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1253511) (lf 3522861) (lf 1153042461892509732) (lf 1253511)) (node (lf 12819161231) (lf 1008923973201428566) (lf 12819161231) (lf 12819161231)) (node (lf 13893197967) (lf 8855419042361449857082) (lf 13893197967) (lf 13893197967)) (node (lf 892971) (lf 1044959921408114758) (lf 892971) (lf 892971))) (node (node (lf 1204243) (lf 3490145) (lf 1153043562746331192) (lf 1204243)) (node (lf 34638441930775) (lf 102266661453876) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038939215151126) (lf 9372081014206750490710) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248952553) (lf 1153049057351761932) (lf 17248952553) (lf 17248952553))) (node (node (lf 12550627475) (lf 1106004) (lf 12550627475) (lf 12550627475)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (node (lf 1567305453124927572) (lf 1022408384810631188) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 17248985321) (lf 8117360107336654782484) (lf 17248985321) (lf 17248985321))) (node (node (lf 1026919682362613892) (lf 1035926879268028468) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 98531217821732469624815622) (lf 963869282075836468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101272225) (lf 140754334023716) (lf 15101272225) (lf 15101272225)) (node (lf 17249050849) (lf 1153042461221421082) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 8117414157129253093408) (lf 1138821)) (node (lf 3288670245) (lf 1080963975187660854) (lf 3288670245) (lf 3288670245)) (node (lf 14564270279) (lf 7600896327959819272246) (lf 14564270279) (lf 14564270279)) (node (lf 9003074085041039229092) (lf 1022438073504071728) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 5033385995) (lf 3408193) (lf 7010609521500759752752) (lf 5033385995)) (node (lf 1466419) (lf 1035951066443415559) (lf 1466419) (lf 1466419)) (node (lf 1974473) (lf 9371927887421373104206) (lf 1974473) (lf 1974473)) (node (lf 2056363) (lf 1152999579327774732) (lf 2056363) (lf 2056363))) (node (node (lf 83418980840614172431630340) (lf 3408241) (lf 8560289152679581302844) (lf 83418980840614172431630340)) (node (lf 105015642742935) (lf 138550679928886) (lf 105015642742935) (lf 105015642742935)) (node (lf 8191327264458147414166) (lf 9372026978707803340900) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 6493992582353198022670) (lf 2056439) (lf 2056439))) (node (node (lf 12684894349) (lf 16912539772) (lf 12684894349) (lf 12684894349)) (node (lf 69823216705591) (lf 837769590141796396) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364418639) (lf 1022435872735952918) (lf 69825364418639) (lf 69825364418639)) (node (lf 1007675) (lf 1153042460818767892) (lf 1007675) (lf 1007675)))) (node (node (node (lf 106501) (lf 3277079) (lf 1153040262600785952) (lf 106501)) (node (lf 8560118009301034123428) (lf 1080966174210916410) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1794251) (lf 8265123229802647207990) (lf 1794251) (lf 1794251)) (node (lf 1908841) (lf 140754334187576) (lf 1908841) (lf 1908841))) (node (node (lf 9731940491) (lf 3408207) (lf 8560181059691454447664) (lf 9731940491)) (node (lf 6863008549520194945170) (lf 1080990363332509798) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 1026940568519524436) (lf 14430134419) (lf 14430134419)) (node (lf 1957999) (lf 1153009474932572172) (lf 1957999) (lf 1957999))) (node (node (lf 1253401) (lf 3391869) (lf 8560262136579375169606) (lf 1253401)) (node (lf 12416639145) (lf 125358150811726) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 1022418279878557708) (lf 14564384921) (lf 14564384921)) (node (lf 2072821) (lf 8117540248023215046670) (lf 2072821) (lf 2072821))) (node (node (lf 1297089471455625232) (lf 117656804573228) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1441185969646010416) (lf 131948912214060) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1144037465621479638) (lf 140752723329050) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445872513900345131228) (lf 8191147084731138834454) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1630343) (lf 3260709) (lf 7231952429390097743908) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 119855827861588) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1941645) (lf 981886979388637242) (lf 1941645) (lf 1941645)) (node (lf 15638257865) (lf 1044959920871243838) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473613) (lf 3391835) (lf 8117423177522647384120) (lf 3288473613)) (node (lf 99517816152213) (lf 12482723884) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 8265123247394833252438) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1958095) (lf 1153022669072302092) (lf 1958095) (lf 1958095))) (node (node (lf 12416393365) (lf 1105964) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 126458199326806) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 1022418280012775438) (lf 122610245066907) (lf 122610245066907)) (node (lf 2023607) (lf 6789122476433113088020) (lf 2023607) (lf 2023607))) (node (node (lf 88253503491431971867082756) (lf 819754097153851444) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953868501719538221060) (lf 1144040757645852716) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 141302345490653) (lf 1022408385884373028) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887615) (lf 6789122479731647971354) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1253509) (lf 3473717) (lf 8191147093527231856678) (lf 1253509)) (node (lf 1071961176731369638) (lf 1135024762768031830) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 16040845519) (lf 8855446063959214129210) (lf 16040845519) (lf 16040845519)) (node (lf 811083) (lf 1022438076188426328) (lf 811083) (lf 811083))) (node (node (lf 1812127763) (lf 3424613) (lf 8191210156016643063868) (lf 1812127763)) (node (lf 30239992635415) (lf 119858847760436) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 9298167939321234718810) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445818464107210014896) (lf 1153002877996924942) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14698373275) (lf 14630821978) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504365) (lf 138553766936676) (lf 33539064504365) (lf 33539064504365)) (node (lf 1810651) (lf 1022424877485293588) (lf 1810651) (lf 1810651)) (node (lf 16443580601) (lf 7231952420594004721684) (lf 16443580601) (lf 16443580601))) (node (node (lf 10847144912192706764806) (lf 1080962875676033076) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 127007486173379) (lf 1135006070466052148) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859683) (lf 1130506871703568422) (lf 1859683) (lf 1859683)) (node (lf 3195139) (lf 1153011675298037792) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 8117423164328507850784) (lf 1138823)) (node (lf 7046832169) (lf 1144014369366392839) (lf 7046832169) (lf 7046832169)) (node (lf 15638012101) (lf 8855274924974350483510) (lf 15638012101) (lf 15638012101)) (node (lf 65427989127207) (lf 140752723509296) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 13624254603) (lf 3178821) (lf 1153024870511509552) (lf 13624254603)) (node (lf 3691405347) (lf 1135030260326170720) (lf 3691405347) (lf 3691405347)) (node (lf 16175079625) (lf 9371972923417646891086) (lf 16175079625) (lf 16175079625)) (node (lf 7584194661) (lf 1153002877862707212) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 3539313) (lf 8117459209618201296958) (lf 810731505810817156)) (node (lf 9076653869361651925142) (lf 117660227125306) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 9372081028500401651824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056419) (lf 7010555459613533536270) (lf 2056419) (lf 2056419))) (node (node (lf 14832279693) (lf 17046757502) (lf 14832279693) (lf 14832279693)) (node (lf 17114325175) (lf 963872580610506796) (lf 17114325175) (lf 17114325175)) (node (lf 123710025195735) (lf 140752723296278) (lf 123710025195735) (lf 123710025195735)) (node (lf 2056379) (lf 1153006177068728342) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1155205) (lf 3195163) (lf 1153043561135718432) (lf 1155205)) (node (lf 3959775267) (lf 1144016568860000314) (lf 3959775267) (lf 3959775267)) (node (lf 13893197963) (lf 9371972910223507357750) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243913) (lf 1130512370738184252) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1215980696489771014) (lf 3424597) (lf 1153040263674527792) (lf 1215980696489771014)) (node (lf 33538930286613) (lf 1144040757645852679) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972369477) (lf 1144034160575987796) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523735143) (lf 1153012773467504652) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893719) (lf 3506557) (lf 1153049061244076102) (lf 5972893719)) (node (lf 833265998702641304) (lf 139651802185806) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1794139) (lf 1022435872064864268) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 1153042460416114702) (lf 16980549813) (lf 16980549813))) (node (node (lf 2617548835) (lf 123154362794028) (lf 2617548835) (lf 2617548835)) (node (lf 1597507) (lf 1008923970718318636) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 1022413883174158368) (lf 1843297) (lf 1843297)) (node (lf 9335178535360133824700) (lf 7305757412386998288406) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 204817) (lf 3211559) (lf 7010609514903689986084) (lf 204817)) (node (lf 11879669903) (lf 126452897726548) (lf 11879669903) (lf 11879669903)) (node (lf 15906611341) (lf 1135009369000935482) (lf 15906611341) (lf 15906611341)) (node (lf 15638241449) (lf 1022438074846249028) (lf 15638241449) (lf 15638241449))) (node (node (lf 11879456911) (lf 3539291) (lf 7969876246530466807864) (lf 11879456911)) (node (lf 134702591025301) (lf 14630469676) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 8855446079352376918102) (lf 1761367) (lf 1761367)) (node (lf 1657386792662171696) (lf 1153025967607234572) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14564139161) (lf 12214919222) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 123159932829786) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224371956933029609626) (lf 1022438071222370318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781975) (lf 1153009475469443092) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274414894044227608580) (lf 927840488210939956) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15369543875) (lf 7600896326860307644468) (lf 15369543875) (lf 15369543875)) (node (lf 17248821471) (lf 1022421580024102948) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099733975230) (lf 7010555466210603302938) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1384593) (lf 3178809) (lf 8117414160427787976742) (lf 1384593)) (node (lf 1071961176328683662) (lf 1008926172358901850) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 122609439694991) (lf 9298185936127558189114) (lf 122609439694991) (lf 122609439694991)) (node (lf 1958125) (lf 140754334449752) (lf 1958125) (lf 1958125))) (node (node (lf 14161191059) (lf 3424615) (lf 8117450201319434911804) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 131953475846196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881943) (lf 9371981937213971415130) (lf 122610110881943) (lf 122610110881943)) (node (lf 974947) (lf 7305586271203111387150) (lf 974947) (lf 974947))) (node (node (lf 10805797005) (lf 15301910628) (lf 10805797005) (lf 10805797005)) (node (lf 8389107765) (lf 139653412798566) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 1022439171136667668) (lf 16980386013) (lf 16980386013)) (node (lf 17248755897) (lf 1153022669609173012) (lf 17248755897) (lf 17248755897))) (node (node (lf 15503532199) (lf 1144013270459334708) (lf 15503532199) (lf 15503532199)) (node (lf 8486430125394151096454) (lf 9371927873127721943092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876195) (lf 1022435873809694758) (lf 1876195) (lf 1876195)) (node (lf 3416479) (lf 7969786161343779700768) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p39627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x388c1b7879b0f1e1e7c952856518b6333466583ad111248d2406c80d022a244c41552a78a6247b603491ed119d4a9673f8e870b8e4a8e24c8cc0a5431bcc429d29716ee1c5c345870f0dee1e0c076842102be3a3c3cd8231253a1e7c1c682b905b60b646c28def0436214c72c92a1072628ba950c6970d164734044929f80a209fa429c0390f3a09941308d671c1606fc94f81db1a8e214c01f81a3032e24cc0448e871baa211c541856901a205040db529f809200dc04680cf017e076c4108855925a215294ecab1156a022294bc79f252e0e3294dc0e10111458e8b183b6a533057c04452978e3e1c5c39d865b0f0a0b6430b5295847a0dec1a65293827a052c2775291a2ce1cb433687a4a51f0c9418e810102a204ba946c181031e407a945c2b505664882918c79b0daa48c2944c79b0eb21b343ee52878f2e0e5c9225199a3322352478c0e90375231649788c4917723c445d528582be08c4941c0ed01114a0644e88909203247448051fb8f2e0e5c8fd527f87f618ba93ec943110e49ee3c987c90e060d2293cc8eb0b9549de8cd8934a4eb1e5c1c891faa4e712bc2c28544a4e31c9434d526f927223aa8ffc5fb23fd49b63a286bf0f8d49ae06f80caa4d31a443918560a43323bc90c490f883e0222382c8d7121e1c12912c79f22b60dac8ae82b3056a4892933c845107b24c441e5265a3da01a28adc79f0d320924125915a910306dc1978849125a2202442c8e51109498e25784ee900b201443249118d761f1a33ec9110cf9498636387daa4bf1d6c3ed525d8f221d1c3e552238f3e1c9c15982b52446158a92cc79f24b2157292dc79f0ae605dc2af855d0d324966393836c8fff1ffc49b5257900a24d43d35255848a1a6a929d2210d3549463cf8245073a1b543f1871d06d9493e3cf8245073a1b541b2871d0fc549364a288d4a4331e542a485470ce648623e6c7930f99492e1fd9156a4931b0c3e6518f8f3e463a923c9371272225a922c7490f9523be3c88943128e20143ff893511ae4912400c80111dd49162a485470cda1bec3d25243820204d2920c52309dd48fe46a8805247b245436f451d8ec60c920fcc1f904fd145e28e871b0a2d48ee21f843b006548e69009234a46f0fec3af863504de120a91ac7930e8a1afc3e446258bf61892919c6010d9e0fec3af8634a4630e743ee522f873e1f72382c5450e0a19f2486c805121a19f2916c67d126a251448648dd90022372907c79f241d48ae2ca879324521e9449a880511aa250c8c352298b2a10ac36187930df21bec3e3917f0a89489e49c88d6a44b110c911c4410065488621c8435006545fe8bf88d6a43f02a41e681090065487614486dca43723fc4a452198e021f1a90bc6030c0a00ca90ac7470b2e1f1a909c9371272245a908d1611229483e1c487bea41b1aec905c7930f91482614486dea40f1acc34d52058bfe1cf43588616a407091413d5201a3ea250a47fc92f11fd45a68b4867ca3ff0fa431251fd9202247446351fb853a0d228fcc4a709d51f1e3c987c6a3ef23548fac945126947ce368820aa3e303e408f51ef8da246c28f6c913101947ae1588729020a0c7a8f4c3c307fd479e0218223038607aa8f2c82723c724cc423416d896615720b5c16d001205aa07fc0ff01fa1ca28f0c2a706c9477e0968763025d4776152831ea2af1d848ab51db8e3a1c9c28a51d989ea13f4394500fa01e3fe41109004a01f087410f900ea3af01040ab8088a38f18a420c91c6a3ab1804315869aa05f070c0f4502b8e760b921e4c057079210cc1fe5025a04a40bc203902aa04b102c207902488fb11f41e483fca3a710542388402a3a31b3c8e7c4330d35471e02a91c69fe7087c10d8ff28003002c000824d03ad473602a82270111472e36a83a0a39310dc34d51c7841600c420051c58a1a141c39451c3882a11c425151c180ae106404451bf867e46f639d82e8a37705f40c082e8a37306440cb82e8a36f24cc42951b1844646c28dac00b0002075c35381daa367056c0dd51b180aa070c10551af801a000c000806907d6201c455c931115546b624a8088a3571e64358873d0f7146a62118088a34f468c3d691a5926a20144438921069219e438551a38cd219bc385834923432494497888aa33f01f429e519d8dae120a8cdc945110d46068c085c8a3332514474517f8ffe251a8acd1590ac522264a18947100a1ffc49a88890f521bf48bf516f8bf21ccc353916ea32f0a9c17451958f3216043df51938a4617228c8c5ff0c29463e1b383690e2a1a1c3df518d906a24b4410518b8ec61ca28c4c79d086e15828c3c7930d8610ac3e387010a8946162c0889b8f321ad439b87be9007200c44d5183883a1e0a8c0d16111d145fe3d5866f069145f61ef8032a2f71e7425985ab087a156a8bcc79d096616ac21e8562a2ef1cbc35483830f4d45c63c99171100a24d48b688890ffe251c3e587cd0df2199c3d3516d86961bf48b65175928e45ce49c8888a2e31e4c443894306961c0c3e5516f83aa18428b6c34d0cde1e9a8b5c79311aa235c40287ff126a251c3d286670f8d45a649c890ea2cf1e54254856b0a8945961e184130e720f8a8b1c89522c325144a1515f8d520e043d5515d8ac21c9c1b5515b8ac2456625c84bb0065455e30086d1041218d28aac75d0fc5454e03e80830529) (ReplayFast.packedGroup 6 0x23e482e838d1c99417647c87190c02264c1bf872f05720114345807700f248c482e838f07320cfc981505d91f21a4c39280450d1602f497c48f993260dfc15c807700f202f447c838d20ba0cfc980505d86fe1b2c022868b0eae48bc971905d156228bc1c990faa0bb0dfc021905d20c243ec0ea839313594b9643b886b923a21aa971c37f0e5e0114345838f25d64b941bf872f00861a9482e92d920c207544e2505d80864b8c4e848f993260dfc39782b9008a1a2c03b8079017a091497d833f260a23e438e87510ea60d941b6818f25ee2ac450789c315520e5497348f980ee0ae403c833f008a1a2c91888f91562283c194839521b923e69188077057201e419f824513260dfc022868b017a4bf498088f90f0a1c541b6818f25ed23e6352837f0f221cbc3d3893d123a23e42fc86370ca6183c82e81d5072a269a97ec077057201e419f92fca60b0dfc39780450d160e3c1ce93050ea64c0a982c38f06fe1cbc022868b25d64c0e98192e595624b944e15303a0ba4bf2975c6cb0ca618c413092e0a0bb1cbc352837f25b2010c4e2905d25d54c06020804325ff41847c482c121a54bf60218a1d13a2417619481d520b94bee12280450d1602f4156839925f30d941b6818f12fe4bde0208043008a25540ea90651ed241bc267896aa5eb10ac8b352f38082010c6ba8ddd05823892978c38525df010402191978e76465a976ca0f0e564bae5078a110d4a4b623d4c7910f514ba632987530e2d4b9e35492d8a5cb1aa496c8aa8a5c7075483052e18ca61b1437b527d895e164c2a351f58f4e44a68fa927ca1e343c487c511da252182488e48b9923a22e2878c60921e14b7e2c987c6a5bb010401f8019002e06bc0d2855102f5495e92b8886a5b7250440183b6a5b31e4491c87a6a583133496052d789ee1ca2841d0830c4244aa967c1d5259d4b5615b8728a4571cec91552d383361182968c94f24694b3e35385f90e660df414c83290c1e4b3616292cb91f2247443b52c9847a0dcc93a52c791ee24bc43452b785320ca417d51a1a3421c2a915c04100860a9419a82e6959f07546ee4a33841e381a47ed2b700d1235612f826506d922de03492b70169214e36586f68f1f1b1c3ee47178d8a18c2382d19b11291a5e46a894511d21722345c5ff0e72196c30a40bd8f3e1a2c34a86970f1e1e6c3ce8853146618dc3298717008a00fc38286f30932121c230856501791c1642986a50e2e00fc021804514661e7434a86f3090e11842b288b725621c1245bc03f00861e6c95889d08e0b26c491589b8817b17e45468acf14722aec4e68a9f14a608f43a286bf0d4e16242158705127222dc47e84690c4602f40f88278a58b247447c52b19c4637bc1278d4681870124061480b925a202c034488980d222240eb52a98e561a942fc82e705ca073c1b7860f0f4e39fe47b892f127539661d58e589ce705440444e67a54214ba6d0c8c9106324c44184c9d8a7602225d2c15b1749248e49c89230e151c5e4298a332552127438b870f25621e1c37986530cc6181c7118e7f193a02248eb8137067a056c0a883391b0a37546d0803901e203640258e730416479c0188def07c6085c733840d099a20364068068a58706dc747ce8f10694b0695d8115257f232c413c933104d4af62b58cf8a577103429852b980d202bc95bcdf710114ac63798781256203ac671ce3719c6388a958c7810de6198c71b8e23193a02240ae8ce3876a375264ec68b00a21a5c9584c9381e20492648cc910b0a161c2c48c929923324464e859119c532462c985951921337664a859719ad325e66e858b192d323e2c6858f191d478e0a9812c902b478c40a52b589420222959c0512563015413c52af81c209ea43ec92f10f94ab63998925925e249438548cd925a2332955c845103b24c440e52a1919a3a3e49688489ce71e6c34b868b0f3e392e1d082769c7f0e4c1ca8c209bef24cc40a4cf182ba2e9607480889467214c954871f0e2e1a2c38786f70f0a33c411880ed146637dc04491cd00ae18c45d28abc946728cc6fbc043008a3a3c6f786091ccd28ce076870f0e2e1e14118828119e202248e6868b0e3e1c5c31880570e561a943878785064e1e6c3c7879f174a28cc560837507260edc92387a6974b3a3c70586211ce5214e954871f0e2e1a2c387885325422e9432d86f70c2a1e1411880ed008a02248e68df70f3e393c1c08375135d37de345871f0e2e18c402b879f157a28ec6fb8373139d37de7258df70c4238fa954c7170e1e1984952c4210f052f4e0758088974b214c3cf8bd31c9e0e041ba8ba497a7214c3cf8c7f17a60dcc72752a190a61c5c3cf870f19e2393c95087871c6e05741d88dd4a543196c19e92a118fe0dc460652a1867a196c94bc37f06ea2f92678c7170e1e1e0c0af878490a71c5c38788530f0e4a84678815d1ba933c6950870f0e2e214c3c286610cc64a5c5bb8dd519e2066c74352a18e1e1c5c4298785254238da951c815126620ca950c6f3076a388a678c79d19e21e742b5849d150533c69518569196d332e24385b295072a0c5408088911346dc404485390a61e0473f8653252e2ddc95088891baa332c0cd8e8719e215a49514cf18f3a32da665cccb1d0e13240c98d84911339fc3ce888919963a1c2e3856b093233c2665c1a11b0a13342268e669113)) (q (ReplayFast.packedGroup 6 0x167c259855aa30f1a943d6516d8ea244e636987daa10f421c3109138a2bf0f0c2004a318e6628c28aec6cf246d22de01b88b6a2b31e4495450638f22469a649d1f5251d2e963c89290928b1e748ac466b8cd6468a49cc79122d918562ff86149267015c8e949318f3e4572497c595230d24b62fd930892571c6c83149298f3648ba46ac79f11a9249e0258c92924308c45d2491d8f2649f248dc7972529244e3ca927292171e448af41f9848607e2483c7932489000610b800081cb039414a434d8f2e0d32306c5f90c19044e01c811283bb00ec0ee41d9807607620edc03b03b5075e01d81d687b300f41ec43d7807a0f5a1edc03d07b502ce01b80b2815f00dc05740b1806e02c205ac0370169049e0258126824b012c09241238096048a08bc039022d02fe02480be8183012406041f5809a07d20f9c04d03e5046601c811887bb00f41ee41df8076077a0fbc04d03ed045601c811487db013c1f643ef809e0fba1f5c04f07d50fc602783f08f971e4c3e546238bf6188a433c93910cd23d649c88f490232514408480f928a203a47dc94511f500564898014914b244c45248579226215a40cc913103122c648989069047244c41148af922622c23fcc92d0ff1228e49688a290c324b44304835925a20d2414c92d1051227649688ae90f3227443c486f913a21ba33ec91d0cf923de48e891a838324bc0e04875925e21d245fc92f117d239e49788f69127224c47348e191262382454c89311512426449890a91a7224c46948b5912622d2472c8e51211218e472886290b3239442c47f792661fda450c933114120fe499883e8feb24c43fa485d92622172385c92b0e15213e494870a909b249c385481192421c2a0e0c84f0381203e42681c080d320440344809901e01a2403c80900d11fee4038068802b1fec00a47fd8ffa00523fcc7f900291fde3fb801491af251c49c88d70a9949263c9924886931e5c1a443518f2e0d421a5c79706950d3e3cb834e8f4b1e443d247ad8f221eb23d5c7910f551f3e3c987ce8a931e542a4454d8f2a15322a2c7950a89151e3ca85468a971e542a5460f8bf2183a308c5f90c21029602880a4a3c7014c8f147c98f361f223c7c79b0f1d49ae028926a8e2f180438b40bd8f3202f2930c79b24c1497e3cd925ea3bf014c8ef51f380aa47ca8f8c04123e147a602b91e8a487014c92152158d8648520b6c79d02d947863cf91e088fb015c23e502f844640ba8e3c229238d082e02a820a8803015c20043ff80ae0ffa1fec05707f9100e02b84028fbf1e6c3ef47dd8f361f723f0c79b0fc11f6e3cd87da8fc71e6c3f151558f3645520f4c04303d1157e3ce855e8abb1e742ae436d8f3e0db22b1c79d0ac5156e3ce855a8ac31e742b047bb8f321eea0e6c60503990f3e30183ce8c6b180431a412f80a604ba098c053026104d602981348267014c09940cb80a2032a08fc041023d04b6029812c8c2f17fc30b46198bfe1862319c6010c6518c630086308c5f180431741e78086079a0f7c04303dd07ae02181ea83db010c0f643e3808a0f8a1b2c79f06c90d9e3cf836686d31e7c1b4436b8f3e0daa8bbc79122ed186e2ff861a8f7f1e643df47bd8f321ef23dcc7990f711ede3cc87b6a60f014498353018f224c0292bc04324ad1a2e355868aa4d31e749345165808a459275dc251049a3aea3fac7f500294c5e0348113104e202298ac4010c060f2c39453138e52042c98653118d26092c1248729261f12d425b8032a61b1a4c98652c1828a00f4960530d8d2202ac90b530ba036441686983b5213d4166882862120fd410e19492cf03aa41643109042a6131afc311530781c211bc05253058e221c643c140a5814a032a981c245073209ea974c60104124ba2980c7950f2e31c297ec7390cb61e0a97dc6a703aa095297ccb710b122d9a93fc7550d921804329927ea5ef015c28b52d18bf217ec6895183a1de0ed481f4ce98e8a1d1c674508386724b423c6d0832269185639c91830c291e2e3c5870d0f19327629c8c9ca5db054c0a88786a5d71c7438a92e78f061e140af833ea5c714dc28b52d1866e0222937c7570cc60cdc3c2525780e2008c0f551f580a60154192489191222274968511d8f22495a49bd26f126d221e3c891f4900b201444350638e2613e43c34943928a250c91a4a318bf223cc439860f058a18dc193878492b31cac35287a78f221e9a47cc60125d11f263a8878e88d723e436589930f22011434580bd12b24bdc9738a31145e27a44e1823d072648ac507874923f6224444e894f246a1f2455486c30c02194c3a9863125c22944317825b08d64752518c99325ce256497b8791008a1a2c352872b0f4e24d44a292e324564bac518839507262802518d2f70f221a9439587a7126a25144438043008a4b648318a310ca64472975d2f70f221e9c49a8945110e0114345838f25b228c4300875325d528c697b92ed138a4b2451852e39286221c4c992e712b24bdc47c89db13460e3411e91fb072643ec4eb875725c54b9e022868b12fe264c4ac80bd008a1a2c47c92e724564bdc3c886a50e561e9c49a8945110e25744aa92c912c14bde1c0837513594b9e365879113d2276c4d189fd0d4a1cac1ba8751245e275c92b92c892b34bc447c8958a5c70e3c91a89ef0c024baa82ec751246123e615c899306fe) (q (ReplayFast.packedGroup 6 0x48443e354d58c424542a69c17729a312cc9c453cb8f3e4f2aa67c56d299b1cb43d254cba98a054c09791e309f20c4c3b54bb39766532c5d885691771532e2b3856d17915326331846b01112ece5d98bc70ad62f3a893c3a9224d531e25186530805531608181050ed71dd43b5872883af0b040eb54c382a21e043bc876d0c620c34a60c131297f04140818728a97b1b4413b54bb82a6140c097445fa76e1992225c45f08961a6aa5cc2a9055e0cfaa5bc2b304920daaa5ac40707820454a50d4a107ad52ce31081f48007035401b8141023220ac40c9265000602c28e7c3e30d66473aa58c831024552be16e811ea95b22d441d54ab8d9a1f8a9adc4230842021c042935aa29742e42328f26a10f421c8a554a981ce128aa53c087010614f2a52c123001f003c0f954a3902e02c2a50c8a9105d527e409881d017d5276043807f0945526e31c83d8a933102c40554978d421cbc1bf87a6a92b0a94a2154938ec21b441048630a9231cfc3df548f8892115c34d4323843200ec025813d24c90c6e191871d0635523627d853ca91714f424283fca913041c394548781e20452a42c1c703d5520e2f2853ca903044c00480aea8ff1acca3ec7390c2d51ee26f853ca8f30c441828728a8ef216440d5475a81a0452a39c61307c551c60798114a8df516c057546d88e2143c1fe546b906651a64138114a8cf1504a2c5465801202c2a31c0f128c304544128831124d517e42c882ca8bb0f0c8af864f07c551560469454a8b737dc40f54198226506409254558182515440f545981ee05a409288351081515e41994559bee02c2a29c09901b6032a93dd161233649ea44ac897112a45cc8b0927aa8a31c9438c8320a89f1e5c37f867d111a252c93d46ff8dfe1c1ca26d20b289745d41a45449845607aaa23c22d03d1511614c83290589510e3ab831c99e71cb42b687a8998704eca1a80f7104220d4092490f808a243a5f4cbe906e62e4a65cccf3198615a465c4cf38ada15ac679544189661462a1fc4bd0e512f0e1ba8bc2a87b199c905543b9cfe1832a1cc703069150de07b8122a86b024c0604f65807200f401d8f64a867132408a53a7a74e030aa18c3090265202640488e50c9950be354872d0f4d50b6449883aa8574c3c28c515f8826457aa14c1bf03ad509e6c082c31bd52f0e1b98bc2a84b0e041ba837f170d49c63cf82450dae49c41b5542387ca13caa10c79f055a462aa04c2ad2811507e1058278a83b129c26c541b822650664138832a82f0a649d65415855a0c7aa09c245279d504610d9264a66f1cb499b540f855a0e6c1b3540d903220aaa05c29b06e20d2aa04c399280f09141b65405a4ca233c2965403a6220d929eec75727b95006156839927794ffe3a387caa7fb082419253fb820204ba9fcc7010ce615129dec24527794fde19a93e4a7eb253449f93f38f9a1f2c33393f18df21e929f7c37512714fb61568728a7bb1cec9ee53eb8d9e1d7c1fd862ea7d30754399860ea7cf0a6449243518f9619d43818350a7cb0a9481553e3a492313a9f0c72d0f514f7e39c861a92531d7436a8928a7bb0cd43c353db854a0cd417153d98e821ca29ebc0d501694f560ea82c4a7a712a42a353d18daa0e743f15383870a0a9c9c153cf870a47829e6c38527554f2e153931123c14f261ac8728a78f1e9490087caa78b4c441b553c38ebe1ca29e0c74123214efe33b8544a75f1cbc35493aea77b0db49ddc18f06c94ee604c8032a76f1d4c31a53b585321cbc9d653b3829a04b29d8c2a706d54ebe1c187aca75b17ec3a68924a7570a9c1b353a9902224d29d3c80b1041213e2fd874d109d49062539240a74b0a741a553a382a604ca9d0c8790e154e7e21985b4a73b18dc30b539b8ce21f1a9ccc2a705c94e5e0a7812ca72b209c40353938cda1e929c8c17724494e3e0bb9388a71b0dcc11e834ca7171b5c34d5389886e15dc2b05387854e1ca29c2c72d0a461ea449b85caa70709141b553818d4a1cac3d2518f8712463a9bfc4a926e14a3e21b928ea6fb1d6436687daa6f71aa41c087a6a2d745ac2a2866d0ce61e9490087c6a6f31cd449253718e5a15ac5d2916b0a8a251c9b853778f4a4dd633387c6a6e745842a293718ce61f1a9b7c8dd0a8d4db690087a6a6d71b443175369838e079a9b3c3c307f94d96954893ea6c71e9c93b834a8af715ec99540c5848e031413d53618afe1eda9afc10123bd4d769138544a6b71e0c39d833ea6b30f5c4548068a6af1ac439e87b6a6ab0e241d046158cba18521f0c6b307c246429a9c923128d213e46e884ea6631ac4998535182024d3e0a8812ca69b1cdc94a534b846a199293cc5690a462e9493c5349870a0daa9a3d153268b08c419f534390124d0643181f2a67f09ec13e824304154cf610a880aa67709141b25183a306432299cd1f70f594cde35487ac974b489c3ff8ba4a66b049c999c8310ff54cc639e9190a65f0e24996c57f0f754cae35a87b6a653028406553278daa4c963a887daa6471b5492f47e18daa1f828ccd1990b954c8635a931f8aea1eda98ec6b50f714c6e369925ea6331604984c6b50f794aa640085c8a32715b48c952958d6a16043db52918da616a43ed528f8ae6156a93ec22b03dd49ce39b8784a48b08cc3325237895248be2158544a3a7040409651a78a2e145425b812ca347) (ReplayFast.packedGroup 6 0x577e2409328a8c704e4a3155dd8946576e3578460a3cb06dc8f28114a35303b48d455d9807a103493255d7812602faaead5cd075638e2ae9cd6f0c4235e2ae8c6091981573eae78e0f076a3892ae7c3b107663832ae6c3b1074e389aae5ce7b0b8a3a22ae4c0a1242d571e0688cc2ab8b0cd4aac55c380a60154a28552589525492ae0d5c1165a0e4458c55c187260e5458255bf95de0e4c58155a3ab46376c71282c31ae556f68b087caab7735ac0a28dcaab730afc0a18112ab6f04e4adac0f1024556ce1328d58ab6323dc46d55a18c123772519d5a1146637aaad7c1b5180156b61619428ab5705240a08d7aab530354ad3c08f015d51262ff8605289156961618bf2ab47568c6ba82bd1ad9568e15f82c11bb9568610d82151bad567e01e803b1bc122260df8888a903202c4038817104e5202acec039007a35daacdc2dd2ab1566602680491aa5565eacb8e1b0422381aacbc21f042a37c2549c04d1526381aab6c4172ad95656379934aab2735e42728d68ab2303cc960558f827e138c6d0c1251b4214aaac6c0d5011e562e0578815902a06daaacc5ff0c0a5562ac4d19b10e5561e3048dc6ab0b04ec0925583914a20daac0c04f00963652abfc7190e461804301851b0a3211c41ff557d899e2fcaabdc5ff0c0a08bc0f555799cca133473e55779b8e13346e5557588f2514aab9c585095e151aab8c5ff0c060f8aab7c5ff0c024d2c9229550aad755ac6de556d8c02180c27d8400aad718846e4556985e6361aaa6c0412a99559e6f58d81058238caab2c06911520f72ab1c5ff0c023334669863919a155864a391730695557e71983b51c352a6e6ed86091c512a5e6e68e2f076a385a549c5ff0c022a4c54b863915354a9638c871108464a92aaec85d0ff5556e2cb8b34aab308b40f555578e6618241624cdd8f82324466e55559b8236ec1608d6aaaa3374c71a83b51c3d366e7368e7909ca366aaa6c0fb0136485aaa4c5ff0c0202140418664a9431f9c93051ed871e1f8a4f5c4230de6254607684a28eef1cf43df470582ea05c4019462d87224b2438283ba80b7012c02d8f00863347b429543178cfe1a1c13d43158a5a22bc467405d82a6140c098405b862a1cec0268f1b00b60c347958315009e3cd48f88ef700ba3ce48b287390eea3ccc8f383171e8501768f88ef7009a3c6c02d830d1e560c5418c84cd00ba3cca18cc04d1e3627841608f190e72479a02ec315009e459479a405b862a013c79a805b22ca3cca02dd5491dee27ac0278f350632140c79c850f1e82137c18a804d1e3613344a8805b13c20174316860723ce3c6430482c11e861ddc795405d80a6171478a814f01d602248e682231e560b0478c405b899a001c002805b00ba0ae4a508116aa930c54a9fc73b23e135961e183e293d7013c20a8f348c5b001c02d805d0a560f6c315c8a5119d0c6618a804d1e36013c79a91c71e860c6479c862d010a021c098802d01f218ac105462d86323ce40278f35009a3c6c8e38f430c5a5534098462d862a013c79a802f005a03e4200862b9dee013c79a804d1e3618ac386873b22ca1ce4a9f8f331e3213343048a5a8633013c79a804d1e36471c7a1831502a604c407c873b22ca1de439c8ef71e663cac8f383179e320b0430489ea862b013478d804f1e6a359c6b2831702a6140c20b8315026200bca5f862d08010c560298319062a0c343c2862926290c5eaa48f15009a3c6c0278f35062e55140268f1b009e3cd46b38d65272e00bc01681030416554c0438400862f552478a814f009a3c6c0278f351ace359418b8319062a0c348f59553025d55260278f351ace3594aa895532a92013c79a804d2a8a3c6aaa9c50b0a261ca2aa8c04d1e3655440278f35062a0724aa2820aaaa30894113954f9e4e0ed4795554b908e209c0895549809a3c6c0278f352a96471caa4954d82a21e2aaa5c319061a1e1aaa4c131238e00b43c59547844e082aaa2c6290c5a1e0a8f8c14d23e1550e0e181e6aa8308941198632aa7f07ac8f3822f0c6154f6159824906c954ee30d822f232154e63b492258ee61ca2376c1770aee4892373c6ed0dce1a6a416c64b11ca20b22b8c4370ae2157a911c7272445092e34c824904962512a9bc4af0a994dc6254859526e154d63a4920aaa6710dc2ad55319046210a8b5c747095e45aaa97d36d0f8d54b60ea93a0a2d715a48b5552b829e04baa94c7270a9e155c8ad836caa4f1e948fb922eaa4b1a5c9175523a6f6484c90e55218512387aa8fc5ad0fc5547639b87e52641546e0a88132a447158c2219222aa3312cc28a551787f61d7c28a52df8e8e4b7a9f6c75727d9474630091d0a7db1e7c9f65515a2c249b2a89d281129e482aa88c59f02d9543e1ca920aaa1b18e435c921caa17167c9475509a41619d41a4550785120952a82c75f0c5d540e1568364a43b1a8c90e53a1a88a0a649d055018b461f6aa7fc22f03dd513e35d8393289d53f61c9823d289953ee3278788a9f30fa490a8597129622e423354f78ad248bc46e893f0f5553d638283b6a9e71e6c3ae94f1854a1ca2a77c289076d53b611e834891eb23d448b54eb82ba53a607581baa9cf458490554e590de247aa71c2ab02360b92a70c6b308c24644073865f0cba0222a6fc6390c19537638d8788a9b71d5c19a91dca9b31cbc1bc87a6a9af)))) (q (q (ReplayFast.packedGroup 6 0x5bd631b86dcade709148f056f18b4e4c8ab77c74922c2466c905867524e95bb6121820303995bae4ac89352336458439586a526c60d34381867524155ba6352872b0c1d5b9e21b855eadcb15ccb71d6e10e0a15742af84bb088600cab70c4b90882156a8d6c7230d35126e24d91acadbf046c0d456dd86e21a7cb6a88052d9d5b6e35d837d051257d2b6cc7eb2daf1d443ee56d583aa08f4a8356d386ea1e9c49a919b07261d2493a867525695ae649a86752d715b468ab949308320ff2a85c57327214db6259950a90df21bc4a052b5a6da482a24fc49f25695b3e14d837729d95b3600a884302d1581609c9604a9931984a6454e18e7253829e2c79f2789500e3cf9402a2bb18048ae40a98d2a02a2b5dc6a12d755a560a09694a98f1084a63563d881a58f2950c149254151a60a29468ac1b101cb0654b1827a52c2059c20f01650b7e0ab82dea3cb05048f2548b882a522aa7bc58729ed530e30094c2a70b15b49c253118f3e4c4298ac0572629544e3a495128c57102431556818d425a0293dc37324f558663cf9618998703dc66152c381ee4b0ab0dc0d52c355b2e2e19622ad9304ec0db54f98d8653e237fc6710dfd49e62c29278ad7b0a74b5e55358d7654d2b57c75b2d5d5a6e208969a97a7014c5e955ef828657baaffc40f2bfd4f662ff93d8a8ef04fca3b55ad841e56b2aeac3272ba95b1e0a08114a8ab033ca2a54b3842a52ca0ebc21903ad517620f945c974b15ac5d241c18bfa0702407c5fd101d5aae0a996aa83d708bc0f546278832189ab42c38b2d09582e116960aad8b0534b1056038bb2580a314c2290c5157de3ad95f6a853083ca1454af82ae52baa4ac335292951b620a946cad8708ac0f4543182a250c2496c7451259249e09c8926ad8308c4072457b8fde15ea02dc04900b535962098d64ad7f1074ab854ab8eb252aa9b3c41326cd02f634180bca3d3104c8f4502f808640baa89c3972a2647eab5ec23d072e0d22054d489015205eab48c2ab2d214a2e910928b02de0daab5dd36d2a694afe0a292bead0f1d44b4356b9a3360d22b5bc4370aee157a2a4c5950a915ad62c09356ad6745fc3e7544d8cce19bca2656b18ec218d2b57c6cd2956143c31a529984624a62b56c22b052918ae09f83c109ca0f6c315852cad571414098487b924621ec17d56a9acb20f8ab53c04b027e202a9e0c1e7278207a20ecc2150c1206fc0ec56a58ea618bab51c3eb001a0302b50c0550066081c096569f81c211e4994569d8a66145a0f5c61303d550ce079814528655a6e0a58530ad3300f4451880b000e0f5ab4bc68f0d32120aa63c07d0a6e531ab4ac4cf23c9243e0ae80eb121d46a611991a8ad2702a4053869a8c4f189c23983fead230aa4019568f81d606bab46c03103d15a2e36484332d131abc34d4bd3829e2f4ab1ed63d07ad5a1e3f49260a70f1e7c9c356858b025242b41c17302de485ab40c28926f6484e90986de8af71cdc2bd567f8e261c6c3c3492b8a2e1d544958514acfb180c30087230e321454b3dc41507fd09f65ae8b3f0b222da213ac27d0d1e09d2b3cc64f292559de1228368aceb169c2d48b308eef1ac43bb56738abe158425985baace3485c8b283c30e520acc019566f927a59b69628610acd70ab499d54df8d3e537ab34c0dd2651599e25985ad0ab559960ea9046acc720f441255b581e256d2a43c139290d59868ef95e70e51597e0a88309025959766fb9632995b1824656565b9042575aa58c32f296221fab04c3fd2c121002a44c109291158de0469636a6834d0441c56598d66185ab2bc1bf03e5330e04980d10276330ca2c858725855956010801902b210840445653882e0222b28c76d0ef203fab27c8150161593620a847507f9592e2409452ac934994467852eac8f02340585645a4ca212c0db564181c25902b21c7710ece52fab20c475019558fe09394ad07dd51a62969469119558f6315852a8c5318a4105554baa9606dab1dc41f07c558e604680bea7b30a949ec5637819e02c2b1ac41d0a7958ce04780b0ac470504b1156318eb616c4afc562f8a822d7a961c13b25860492b16c235011156d609c946b2b6958ae04680cf018158a632d86ab0ded589ea5f812e8f931fa43e45625882e0ff2b11c0f123c9588607c812e86170c2c1808728ac3f08bc8e0561b9bee2284b0d561d933e266c044561b87ae00340585499809e5262b0cc73b054e4762b0bc01900420222b0ac1c7056d584e00b801f0111584603e807f06020b3419f560fa97e57b2b06c04f07824d62b05c2cf03d50b7e08f82d105be1ca2b04c6cf0c6151c60a09470813f027404f869aac0f13fc23d560581e220a441a8113024e0ae417582b6ac0710840a984ff0a7951ce20f9472ac03088caa1480d80722032affc3c10c420fb223dc15327f511be237847b0d3557f6a2c816900be210c40c80b0abf7101c1e083eb07ae228445655f98da61f8aafbc5b127a149ee1c9823d24f54c6e2d8931aabeb1d241ca832922c6482a134c25f04d21a6aaf9c0f32be3133ca5a547789ca0492059c0b328ee50a2af7c0f30582044a950c5c7099206dc950852aabdb054c27f812eabd704ec07b92c3024557a6079814509924afe08a92bf0a55579e2848105025d11fe23f80a4abcb04048f155e389020ff28cfc081233d578610781bf03b5) (q (ReplayFast.packedGroup 6 0x1cb43c89721894e5d0a383c6790e0e0d22b86c6372519510e21e855e90370cbc40d80b0a0c7129c83153cfadfa1e843f593cf0eae1cb435080c106ea1e9c49a919b127a21ac1a08881071e2da42b5944316060a6c2be8aeb2e420e3411e96d5213639147218257069e2de48a980ad02c21ce40d680ff023d53765bc967916fd510eb7e872d0d4203041ba87a7127a23dc43587eb292a0824575972116fe08f435c950d04aa48745bc81cf2efd2206b7e80c106ea1cb435087a7126a466c3f5888116065b3c57553e78fea204a440d3cf05720bacb7e872d0d4203041ba87a71282200c49e886b0fd616fc5759721047a491c1dd8257110209529e7d6fd0fd6030439686a106ea1e9c49a919b16324b2457553b18a661d54a2052258eae1e7415782031926510c2599224818303043f58b2c86d3164497a40c186d20302946c7570e760cd43c44885aeaa423a1ecc60907b10da61c7888524b605dc2b985e30b423e2c122836d06d20acc15a97090d1a110c220970700aa00ca7c5c03f0082069a76ec56b27a522163f596fd110a5024b7e87eb110a1a84396816115d60a249bd893d126a23dc92696810dc619cc35c8637292633fc615c56b2e1922161c786a10e5a1e445b482450ad612a49e787a51dba24ec43a9721110a1cb4350856b0f4a24d4926893d11ee12a40b097710a952fb639c953a910b0db458c8aeb16060a5c9d6944516fe073c0ea971d16f103063f58b2d251a176c2eb96fd0fd603042d086a10e5a05dc44287a7127a250447b8803281205dc12293492e420edc1938f8b17da1af490e863727121c4ca6e4bed98560ca45f64f8b97360ca45ca488586de0e0476e93b125de27548ad40c1a51a160cb7e86a10fd61cb43c88f8b0ad612a43d280c1127a24ec49a924d246e4f4c8b381610ce619dc12288850b4a4d24b408b9b178a2e543a793e6a6930a9c9a448858d4222145d653b186de4ec476e4f8b9796491cbbd937b127a21ac19383810d423e2c39d82a7070a0b8c0e795070cea5a02bb9c4370e261582946c7eb2f025df27c5cc3906522ffa76ec37f13a70e045ca488591ee5dca060d6fd0fd65dbc15687570e5a1a843d284a9126a493449e88f70a965d04339843128025024b3583990302061c0c5928d23ea3e2c76e814101aa02c4409881d01823cc436f828905165db44e889d3175a22dc86b80c7080a420a40dc88510355e262069648af0f0ca4923578587022ea2bc0d7852dfa5e043f597870e5a1a843d2894110060edc1dd8147095224d4926893d11ee21ac2df8aeb0dbe19d433982572c9e152abc3d6fd0fd60e045754bd797aa18e45eb578585121fac57557838e2a1c743c45781adfa1fac2b5977caef71a846398245055a0e64bbd93cf0f4e2f2c49e924711ee0c9ca2182092c0233fc35c950d243a33ecbbfc63728fd5df65b48b2d02ee15c2bbdc38117955de693b937aa0c71d3c83157778c6e524a31ac05500ae18d2bbac833107e059aba0c4a92e815dce14497718ce61b7abb7c16128115d56baa90a2aabb070c190550b870a542aa77c6d50fc5491e9bd924729dd0bfe2b9976e85fb0bf417f829f009a55740fa576f82ee5442955d2ab036d593e04780d52c9d5db61d483b5203d5dae3599190aed3506c091576781e6044aaa5c0f30282552abb2c5832e715d8e1539406a9df0e04a7755038736540abb0c5fb0e962042440c219028e035444057438bf65d0a3fec8630ff95d7e0b0975caddb0abcb76575d887a16842af575b805e00c496a5759848e090c01957578f2e0a74964874f23414f6e39d93daaeab0eac8005753899a40caba8c39127495d3e259872887bf00c41ef953aae9b0ac401950e18dae10f42d096e304864382ba5c7610c655d262a5867b06995d1e3b0820906415a1635a96849907524c64154e5a9ca1b7aa7ac37329ea5b3aba2c22704e95d0e3a5892490b321643fe4f7b8d9a1d643184f7981f6047a7bbcf791eee3deaba0c42b0a955cfea7a9274ae7b090c10281ccae7702a4a44869b048e05eab80d70102f55ce636a839f22a95cde24a83e2ae6b00bc0bd4bc986e62f22b99cb2b06e62ba2b98c3b3074a407a8e4c6af23915cbe1d9908ea1bf0404b2f4f799ef6132426790de9eef3ddc2638f78a0ef0bcc83b5677a18242f426390aea2fb0e74b3b47418e8245f2b96c71b0ac55cae85285411fbd501e1ce9406ae53133c7be5727883a0f8ab92c64f2e471d4c318517d8d6646448be8616acd70e64b35572197065c7e1448aeaae3b1ce43279658adfb1fbcb7e571b82b2047a1fcc05707f200cab32c37d2cc95c663468562ae2f18e468e57158d3e18e4a8688f527d123ee47d8914ae2709dc13a86d726515c460a9812ea97b0824a5e53fd84660a528d6c76127f9423684683a907563ffa870d1ad0ab53dee8738f7b099a4382b87c29504f5423684683ad20115c36254854aae1703b414a5259a4b21a642af57098e4e0d642b0570784ee49ac13f51dba3b65c168f1851ea53f015494f5503aa061a3c8aa57038d46095ab80c02b09795bfe3ca84a91245488e06f82948497092c911836ca2fb078c8be553b8c3654ec0f34179855a502425981790972324c1018032adfb1fac5c256fb872a54d29aed2df095e164c9ae8946adf348744868914ada30824b688325063a00bcb7bc151025d) (ReplayFast.packedGroup 6 0x4bf63aa8788a50b1aac32d962925fa1854942878481d303a414a588f814205eab16c4232c596236361935ca63f1ab43f68737263d622e2c68747122153be3a894eeb11316249bf588785321cd449158858b121f345d28946b107073c902550f8e92543a60cc4372fcd305e60b93eb183162063a887e29113083c44454a5906a2184a52587f826604b43aa94beb0fb1cdc3db587b8ef213e43945879a17e3dcc26690b2a1bb0eb486e5395828a03cc9ca552d86fa54b2c3bc11f0349130e00a884302cd03d607a84c323c960be9d7838303aa60bc49d538b848a4e2ac3ad6e91cfe4e02c39c8fd2b5161c647b888cb0df03c44065779aef24b22c20c4af0cd55e8e90296010c6149563cf925487b3103c1ec5675acea5e8a1efc6b307bd47263ce91c8a2d716248b557a58e8e6102b05c4992f494f0e3ce93c28c4b1d1431253b18b3e4ec29f4c6a727d124c60e3960a8d0b15e41c4817706d61c543428930ace3015cb3852cd8d4e4fa40ea92ccb0db1abc37b586b8282203292fc5a724bd61a65a8977b16c519a6254856b277e1eb4334866d124a23648b357998eb25e620ffc1ff3079619e2d3875b0fbf1f6c8e587deb0cb0e2c2bf873eb0c71ac4bcb5667af5a1a342bc9666b0c3160c2ad585f900a0d22342c6850f7d617635e86dab0b71ae436d585981265162c22c139283303c4a0c4cc58ebe611265dccbb0b123312c2bc87d0dfd61561b882c4b0a71aec36d4da1827e368242cc03b10b25782c28d1b71209613e21e85a10ac51eee34684608e7f1cfc3dd584d8f2e08f4351867cb0430a743cb85670b1212a4c10584b8d4e302ac21c58f24915f16c2185952f8961268c695d6b08f1b2c13c5395a72a045ac22c3fb0a3d610e36185950f9d610636185970f9d5f4614e83972fa160fe26184c11f1d60f63af86d10c6160ee16e81aeb07302ec0d7583781f65c6ac1ac6bb0d862cea2fecb1b27d62c9a14fc5fd053e2042c19c14d026160262599808b063513495a543d895250f29e1c601278554163689504b0530084c14572d8b5e10f4b969138a9cf040c09a5277869249dc3d6543d8ad619c6a1e86690ce2539c3d256bb8d765aeac17c875058960b65d1917717c55e9624397a4b0571a843d2582980de047a8cac6b523294ea62fc93a927010fd61fa83cea78712cc9e15827847a544ac12c4a9094e335a9dfc93b126a249492693beb04705440985821a50e5f4c4a486711249607e11e837b2ffa49dc1a4581d8ebe0feca8b95e50a3d50f63c88923124a251c49d943cb0371aec96f57d38f2a1f1c4a497d3128d60668178320a58f4b1c97d58178b06157ac0ad2cb05915f5e35a97d6ab130a6c11e81d5069e5624164542189665082a48c38b2921604e134919cb023466c479580fa2e65b3abd3c6cb0f3a1abcbd3580d86f6246c99b580b8fba1f7c36985b4b01315dca99580784060c72a1ed43d0f49601633a834cb007080cb8346258d7e1892c00c59316a54e4e91387ff272630aabffc4372ccd5ff61bd942eaff747dc76e57f981ba032abfbc0d32bad5d36157974cafeb03440db5171872645c2bd8d6670d1a5eb2bd7d7b12f5a0d5c34697e6a85b129cbd74599a85a1662bf9c75b0e515fc6bd891cb2f595fbe93d88648fcf1ab43f387b6923749dc48d57ed8d865eea8b4d08d21a93dde02280411eed0b4e16987288e0f45cc3839168afd7156c0c78562afd316b4b9c57e7896616b42b157e582ee45e2bf1c3fb23395f86021804105d15f7e2bc917aafbb16bcafc57dba3365b3aa8fc75b2a3d5f662ca9236afaf15d43df57d5871e5bcabe9c925244e4efaa84c7932a115f46a2696d2a4131a8c90457ab8f2e45ccbd557cf8b264dfabe6c7610e2d5f2e0bb9408af9305dcb5b555baab62d4abe3c6bb0d424ad2a73d4e712695f06be08b22af8b45fc91746ff91161bfaa84c6790e16249494086ff9292542233cc6790dfd5f0ebe18c0506fa2f3abe1c37f07022e3abe0c39316e55efe5b98b5f0b2a2cd292ac6cb24a95ef68879101099a3e22bddc6a907024ad2bdcc7130a3d5ede81e90ed076a4312bdac37506e62f3abd9c79b0daa49529e6c17727995ec63ad85ad0fbd44e62d791388f7b1ad43de57af8bf25d5a3dec58107121ef2bd6c5ad24bd5eae3838922af53129c33557a7886e15dcbacd38924d212e425d97590d355e9603d8045007e01d4aee57a3966a16c45a9533b854e0e1499d51998ace161c8cc9792aed303c409c9768a6674ccc09257a18362069abcfc8db2f255e761c4966aaf3705740dd533b873a4ceabc9c5672f250cce152811d06660b92bccc6cd0c5d5e5e02280430c355e560b0810d03620692bc9c587246d5e4631b93ea81831fc4060578f80da00cabc6c157023d320e31b8c8318455e2e0bb9382af0305dc1c281aaaefb17ec360842b0cf95cde09584b7021521e63d4887912815bf63b19310a34b5cdc230466b86ea1e441c8829d0e9e19ac8d287a6a9bb1a443945063853a1cb483153cf870a59aa060c7eb01822e0a912c7550e760a9c9889348933f193c9f54881ad221ca2060d3cf2dfa1cb435080c106ea1e9c49e886b12761fac440838f0722267c4cd8b19244a2d74575823d2a0e073cb108b0305365b54bbd94dcac431cec152833529b60b9c08e9620a44b15cc2cf951123465b943489224aef7))) (q (ReplayFast.packedGroup 6 0xcd45c185ff0c026504ab7993f0efa1dfcae28b83327603ac3f980ed01ce652cca78aeab2772e0cab7993f0efa0cdc14a971f3276386aca8cd71099a3842ca7c2891bb234d46df82530b8e383c3d88e16b29739ecca58e14b29b1a04388819703321efaca5c28917ad64feab785ff0c0264fcca4c423269565066838d0b180e5c545e8593faade2e0c746833717ae0a24b858e1eb25757146f686092d7e3992ab7c7190e2264acaa49947327e1e1c2129941037655baca2cded1c3e093c6a259418e321c443c384250bde55bac9fd9410bd21c44c9585ff0c0a1fccc69872532821ec41719947327e55245c195cf328a65240dd8dbeb2930a24b358ba906e22e52ca2d93f2b9e64acca395490376370aca0d92b327e65043f786810e221efc3bd954917066524b8f9944b29317fc3008bd11a0e342cb8a838b180d651e2ff8601010201fc33259459c2a385c2e394e91b7d6506c9587f3328218042ff8637170603045dd8ccd19a21cacca1c6b92a4565060608cd491070cbc4419428b27f18042ff992b046649140408294b2571c643888785170664a438c87110f121fbcc9d992ab27b1c14934593b8bfe18045bc863916fd64e62ff8b7897af17fc3008bd6b26f18245bc592bb25653ac6e85935849e22dac95ce33325637ac10c82eb0e321c940a3955f0756395c13083211c0e06fc0f9885d10fe0cbc15c91f12acd64ceaaf8dd0b25f0e2459359298e321c44c948784b25717fc30281ed0bfe1814b6185ff0c0a07a4392871132560b94a71833300861c64043807100fe088c190992f3263573c6e18dc1075e36fac97d2170c02180c0be8191261a06ec09780c907fe64bc38c87230bc617c428a592f9c9a38d41d78e1eb2572e0c2ff8601325664b47468e1f05122f5ac96c5ff0c0a5b0ac95c38b0e321c44c94c7890bda1fcac93c1d517b1617e11e829b076a0eacc2f92fab24b1c643888784b247030466959218bfe1814c69591fa32a1fcac8ec29b0e6608f40ea92fb25ca0b12c8dcde70c12397ac39cdc71a7636b406a814130e5646600496c6b22f1e1c2129244ab930404ae459158182558ac89c0c10fe5644636783fb2d61643e21084a290a70a4c429590d8d0e1a3c37b53cb8e765f849e5529b88424a6a312d26d243618927fbcff71d6e093c8035909b2124312c85cbf919a22eec66997151999642689283ad2079641e3bc91d8b20b0dd43d5590385b60cfa8c5d74d231564063a887eb2a0163fe3308663011154ce2599532b1fb1d6c25998f4b1cb10f4c7258fb8da610cc24158f9a4da2c9ac7bc07300de14f2512ca2d0ada28923f3c7370b021f9a3acc6cd0eb218d2995c737265562be32996a4ac3f010cb0f4cdf882e0174281802f07f9336666c858d0b2633d266cccdf0b123362bf2c749072a4ada92dcb2924b662bc17f97e4b1eb014c02b851eafcb2e0c5b7858f2fca2ceac57d25b170662bcc79cb590b1a2dbac57d25b165205dcc5758f1ad8a4fdac57cb83315e2d642cb8b3aa3b71c748ed525b96520e7492d58ef82ee62be2b9975ca4b72ca492d81772fcd496ec5798ef0b06496c5b758ef8b162d62c57cb3b0b0657e421e871b315d63b609f9458aee70ecc1d690faa76703e49d9565380ae594a990d77326415f9ebf3868d2a3d6076259981ca1ff05449fd4f87a1fe3e1c266910ab1d7251c8b998e987265b3ac73c8cd0a6121ee14c8735065221eac72c6d30905638e20a8400b1c30a6c3979276a9bb1bf43d351ff8e9647fa440c73b0f3a1a4422188808ac71e74a6e8562b1bf129c3a39508b1bb1d143e747db8e36155c3ed473f87161cfa9bcc4a926f15be635196f8b1b702e4230511da23a0d3ab69c72b2da5512e11e837b0726221e44398db0dfa512ac6dd20b0df2221ac6cc37b2d79635e35087a6b1ab23744a688df250262e2c69c22f03d10926159824906d9634621a9898b19f093c69751ff8d8247fa9cec7af273a1b722a4c42b0a91026e04d8032ae9f1e74ba758cd847a0dcc1a447018e121c0437d837530630e4cb5cd44d30625ae43d3515d8e76010c02082e6992f324464b50fd886645727c2cf85099e43f2c65cb0d2f262c1a444c04d111150ee352943b318963263529526a34715cc8d158c7873a4f32c62c56b2701630e1ba83932569312e2c78c4aafdb0e54bf658c184b2035c12a56b38b9a036406a8256a6e749349b9517faf2645fcb595413871e504ac5fc42b2d66251c913854d317b05849c14c35a92630d2c5dc395120d62e61c99438b16f48043e658b58d4a533aa0ec523283962ce1ca9235164d62c62b5916711ba4fd2a1cc7cd0f9619d4a1c58af82ee158ac56d2f50ad64ce2c54c4a73151206e06a81b3103543c6878905ea83703c409c941ab157165492458a98a461352441c85711055c16389870d2e0a1452c53c793053a46848fd56eb87265baac10c74930415f3e3a397ceb14b1aec3e65527895215aca934937a99e24dc8c957fbaff6533ac2dc63930b5628e25485670b0e549ac4ec5af313962863a497d0b13f1b2c8e4589d887a158ac4dc6a1299d5ff649b87a89237246cbfe53938ad64e4ac4cc6af24a9625e1c983752416480467956b38d8616543e3491d8b265acc48e588d88566232c4ac7390d8e1d44942506fa18a49f483758938aee45eac48c417080158a621e85af0ab5) (q (ReplayFast.packedGroup 6 0x224abc8ad0816f01040368a4302365e3c05b956a94cb107c30285ff03d237ac73d8e63159236042668ccd14d229945dd81d517f20cf404482933279509e20f8e8d0fda2b225ebc7190e224b9a564c6050bfe511c388992717ae2b24c8a991e95932f5c388919517ae107c731992715921a4c392877f2ac639eca13819f03120dacab554279c921c9438882e9284e36042668bf897af649c20f8bd70f62063c0d087f30efe16fcc8a8e631cf636d4ac88d8097af649c564841f17ae1fcc3bf99152ac717fc3008deb1cc639ec74184c7199a334466a860b0d72548c5dd4bd7b24e107c2ff86010716642c3bf8bd71cc639ec2638e8297af649c1c5877f0bfe1804c858ac90d221a045eb82892ac61182abbc2312e15558eb60819d2a412b36abb8d6a9593649c20f85ff32461fcc5ec8ac91bd665c45514ac9b246343c2ff8d17159a2b24ab199493236159c6518d00b293649cc9187f30e221ec48ca5923b246649ac9bce8d1cca18246f65927883e17fc7468e65326e37b2c08d5871ba155e61b783812af21a4c392996106d5107e2ff8601083e6522acace411c7613346ba5521b2a23852967cd832b2236da937d5911b4d2a8e68b99271825290e3498725329d107e24c86010366181411a820b0c6e17fc20f8aa3154e341c61d8a4324de63fc19e8c07259e2f42937c6890d260a4c07082789487107cca382351a1e1df45e882952a4119862ff86010cc1107e30081b30c0a08d410586890d2617fc20f82770cc3108caca441f8d261a2430081b30c0a08d4105841f0de609e407091b30cc21df43c089d52afe39f46e985c51d1611e42dd49d582a2585cb2f441f8efa18040d987190bfe4d6c9a542cba7d26044b6741b38366107c38887ed0e320b2c4ea8a3f8de61e124eac2cb0366107c38887ed0d021ee41c48339083e06cc3f68681254a17fc388926f01da4a744ea8335064e0a043dc836f1486652c51f991d13f9290e4ff991d1485275620f81b30fda27444ea994a859718142ff81b3083e1c443f6926f03d21a043db87b90d121bdc330957132de06840cd95510f0265141658bbab2e337ac39286810e2252441c58e4905d2094c0cf8d42b2df1a0438887b903461eda5eacbd506e63202cb6c3b31c7564f6c9e8e1ab2d736fc1268dc2b27b17fc302807f01ce07a4c9e595f9bee4f5abc2c37f06ea2faaabcc3752f0955ae6a18deb1c92094c5ed837517510b2eabc8d82836706cc165995f2b8a0cd4ab5838d17b65094cb5556b871a55ac1c0996b9c921df4726595f8e321c941cc91f532bd65a619c877d299165966978dbf049e36eabc7c6050c0601d4bc7596193aa2744b414da99b4e36a41da8da2b19f062ca04838c9c1b64c402081a1033a328c7068bdb09326582706d5511c1a36943778e1a9b4b0ed4c678dba9a5b36946d3824f1a59657e20f869128125004b059682aad717fc5ed956b18296506a12993b97b60dcc6445861810606eaab7c0eb299138367068ddb049e34daaafc5ff2abe55ae644993b3281557e2ff9177070624d46ee919b03aa5b3c6404abf8d121a042f986f68597107c2e782cb121317bca7545cf8e321c443c486ef0f0d0b2e20f81b30b9e1c6438882cb0f0a1bd4aaf45cf9ba20b2e37986ef2aa106ce20f87190d221c8c30087110c6e2e1416587890f0a14843f899390dea657c0d989091a1653ac6e08dbf075e256449f88010ba2173c2b298612add242620f87110c6e1c643c487850fe206cc21087190e4a17fc30281e9205e01fc041832132b606ecab541b38bfe18140f681cf0e3218dc38887890842107c3c286f50e561a943f8872532ca0b941b78959127a4b14308803d081e107c36c87190e4a17fc300860503d240bc106832132b6659c55f864b1a1624240da81b300d1659ecb383b51c2618846f859679be61884715596583620b84c98595f883e1c64388863705961e143f8878929d6657acb1c1fd046d65865e88bcb0ad22a5acafc41f0e321c4431b82cb0f0a1bd4c9c87892d7e2a6cac383b532bb37643048e10b2b718043018503080164ae6eb86091bf52ac62ff8ab13255655eb41836cb2ab45dca6c8ba8859718dc340841f0d12655c37b877f066a57145c2995d0e561a941939955127a24ec962887532b627f41bf89d114ca07546f28611099a0b2acaac72b32a9656ecaf841f32ae656c34486932565657e24b841eb2bb107c2ff8ab1156a657424b9082b2bb127420f595b893a420acacc41b2ae1655e1408327170a107c340833532b2655c37a846ab2b31c6439285ff13fe2ad48fa837f071e4b6e96d8958b2af107c37a994ab2ab4dec4ac837f1729654e9de838cb29f5a0c1b5594ba54a03b484154518e321c9418f826128a1561eac38dbaae2f5c5c68c594186ee3772c9ecdeb049e350ac9dcd1903aa2f6ac95c5650ad2328c67d46238e96188ac6dc6910d02636aab7cd0b0ad233fa9b0c22f2c3e339e212845e99471814301993c993b1ae435e8ca2883f17fc300956f327632749a587810efa0cd420f8e7d1cca17fc300990b098e15f47424c9f8d021c449b04c9daade0cd4c9d87190e22327464f8783018217fc300990a993f1dfcc958e8c993b0cdc38c87250e3e17fc300871115622ad468a8ccd01824c1429c8533193a4c546738e7107d2124464f593f85360de4162593baade) (ReplayFast.packedGroup 6 0xdbc4ac893f100217440d886f5152e5afc0d18b9b15363694cae460d83660b942ff8c3f0c1a31245cd88791bb637ac8acc1d507162f726edc5ff0c0a64b40f683871bb521e605b8e3303660b9451087250e2239244e883af10f20b8a306c1b305ca17fc61f86a50e56509c1b78959127a4b14b74860d039e4af40d985ff187e02dc39287112ace45645ee52bd87a24af2a13c1b305ca28745108e4927fb0dd45218c2294d315942b48ca3187128fe340956e85cb0b9453492f3016e1c643888a3ea5e702dc38c85ff0c021c44c8b87849a331804302822504152ace5598dc094d30b945348d191a2a4bca68cc7f105ca29a437a87f299a31cacbbc42e58366346466882e507414bce05b99289a334bcc172cd1905ca0e1458152f385ca29a49795355851a1932979d2f3071a02dc0d987250e22376c17352f38e3218dc05b87110f125afc95ec6910d02068494ec19d08c1392eb4c88169bb71a4c34486012362392a68cca69016e17fc30282b91bb634640f68a6517b5376e94e8ddb016e0ca4719529d8e32376c05b87110f120a64172836f065264e44ac893b10ea555cb5f8e28a4ef02dcc924ddb857255ec05b85ff0652376c57581d516f138e602086050c06028407d803299a31a24349827719a2395a690c23d24ed29a6172838b016e29a47138d2105c9348e3f686f69a4306cc9aa4d15b28e4ff2534c2e50c0216045348329182129a634087110f6e17fc194838914d133463008605120b08a410542e585ca241471c4a6997d62e5460792c90fda223460988f72a19241605b8e25120a334453492f3148529a60d980b714d2389448289fd148529a63928e250c021c445344cd183660e824ffc5ff0c0a1c44b6182e2920b014c02a890485cb02dc2ff82e519a20084037925713fe047cad14cd185ca27464e889fd172a0dcc5218bea93a30df41b889d114862ea25eac57d0fe52b266c58d9d0c423652172c711016e1c9417185ff0c0a0b9455ac07103d10b96392869305ca0dac0d986010e2202dc17191b10d1264b47254ab3aad236f2172c0b70e4a457438882e501f6485c0d9860105c646c405081b30d121a4cb418ab1874209fa534c2e305ca46c49d9890494cb0ca40ea8dda920b36441798df490f364b470d4529810a021c19f44d3aba63602265cdc91b7a18846e840b7b2b202da235d2bd1991107e5328e8c858f18142ff81e883b71a94395966f270102de0ed80b705b2556205bc1db06de2b2420f832703661a242ff868109962ad461f80b7021a0b6c4818c0f04620a6437b87ed0fe234646838ab10e5e21e416340b788d61dfc23581b30bfe132c61f86011a2a2acc4e9841f1466567c0ed836f016e2b2436c8ccd0182341c5688bd50a52348c6bd84d3099e131473b87b11a3233cc326893b120a4eb48db829914d114a626684c70a5235f440481b5033635aa5eacad11aee397426481451cbe20240da819b1b8d2b4620784111cb929a632595632bc237fc2668d6e8c973784af08dfa899711ac05b81b313a664ac0ed8a691206132c25f862108162b2436c864a9207055cc81464b8c0206cc4e9992b083e28cc668877f0c9655e44818de110ba06fc0fa4a69867629a405b81b313a664ac26584bf0c42180420f868115921a2411886f719a2030468587311886102c0268a332b3e076c1938c110fda1dfc14c8d1d2af215b46bb991b305e068c0c7819b30e529a630080b70366274cc9584cb097e188420f868115921a2411886f719a2030403f808703b61a440ce81a1090e57724e9c6010c0a551a265cac90c02180c20a848707fd12fe72d86091bc511ae20f868115921a2437b992d01da08c40d9871926b617fc982815f326e4a720edc41f0e321c442358783016e2b243f689d32b36076ca1389d32b36076c56487ed016e1b6420f81b30c02181415c833b041628cc14f8cd5070229a214fce3b1bba37d420786092bc2614432641db95921fb423580b70db206cc2ff860115a2103c5ea8d211bba390410d8609097e132c2638d15187e346432687a90e9a241449d8935236e4eb414f829903b52f5656889d315921fb423580b70dea29a45ea956b04a2094c6ec4bd58d261c942ff818506d6067c5ea86093236131c6f2556b8bfe34c4534860907023462568cac90fda1bd471d8de11c22093453449d395921fb423580b70e4a17fc3888ad105d2509caca956b2af237846bb82c313a63052abcc6092ac555ae68c837f181d558e6f284cd1ad9509e2ff8cd5199a2fe41bf95a11c752b462ff8605288d2b0669d8d3f099a34a2235c77f02be02dc564841f03661c6434486810c02181430187110dee1ee49ad823101da082cb0b961308d600ccb298ac114cb38243108e70816f107c746877f083e398c0d98e7b14ca02dc0428ad1320636042668b4e95a3107c72481b314ca02dc042833f00f601cca1387250bfe18140f48deb237e29a41298d430236067c55fd8db242d29a6abc8bda94cb2b2420f807f0462386c5328e490766374455f91b294cb107c1138e07009a08c470d822d1bd608347318e7b081a00f42ff8a651b0213346668bbb03aa0a1c12793951a86062c6da4a65844e381c02682311c3608b46f5820d081a0b6c8f88193033a36746e88d43027e0364c9a40b7a84e107c0d98a6502ae640c19f8e49008218142ff81e9016e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a040bf8a3f830611824eac5f31cc9217e4ea80c31bee36b442f8d3b01e6209c532811293ab030c6fb8dad10be34ec4ea8a3f1c21299602f963293ab035c4ea95a6947f28fc6e382b92ab237841618e3b02b636b40618827033623c472f85ef2866397251fcdad10be34ec0618df72b5227545348e1090bf36b407981f30186209c5328dc70282044c15c95591bc2217c51f8217043638443308e6290bf1804301840500c62f5c3c08e630c76102c42f8e5b106e0ffc411846308ea50d46ac4bd781ce00fc72e8ad1051e102473181511cb608d48e041f3809a07cc4e98dfa94cb2f5c7088c3f14ca03cc061882702260ae416195591bc130fe0ad80e7007e030c8db8145027239746c98421239a2f4c6fd822d1bc2065c71d824d2b592f5e01f80f30186209c1188bd70226051409c8e5d1b2610845e94bd78c0a17fcb618de10586299251fcdad01e6030c4138dc70282044c15c95591bc20b0c71d8a3f1c2208c433096c10dea2f5ccb798ce947f371c0a08dad007203644058821147e00e46e3814101b2202c42495751cc206dc2e28e6517371dfc72e4a3fabae35624eac5ff0c0a093ca238de08de35a9c410464b81e628fa061c8330186192c4e940c38186364c07886f11066108420a89d51cb9004ea59862100260fba378c0c31b2620cc07887190e4a1c7c30087110de23974abf931513ab51dc72d46f18186364c419815f124e137c3788e6113a3176429e485f9b2618043018405051e1e04731840b1cb6100440fc4df124d0a3e20287190e4a1c7c30087111cba1024abf89d081872e6c72880c31c220a3c69d881f2b650a3e5cd8e5101863844147807b01da05440298dfb10be17fc30296c31bc206fc10796c103ea63fc7318621082a396a40fc81f10e3033cb1c428f81da08c44ea40c38d121a4c140827901c2030c0a886930d120a0413c8133025a009c6218dfb042201344388039187e371c0a0828f100d30fe0a880c30d261a241408279025a009c06581330e3230fa621c719019a03640658dc7187f11e423a81bb0bde469a147c28102a2014c2ff8601080a18ec731823526961df404486d9008600fcca2828e97370e3c344869304ee29a6732887f8dea55da061cdfb10fe08540618e6290ff0bac42f95c52cae3782378c4df0c02180c27184e91cba624472d464b861a0bacadb8d9283e701340258dfb061a364a061c77d1cc901967328065026e051c0a58dc71cba17c4478406594d2030c0328213325a07ca197c00b015d07ce0268de12b3e06fc9a140c383e60bac17993b31b25019610985ff0c021014732864b1b260bcc378864b1b26019403184051cc62b4420580ed0dea17b472d84a308c611d46ac80c3294a20820f9c32f1b8e0c9cc9681f305e6364c6bb8de1037e1c440a1959d0426013438c8a691cca192c3fd885d03ea21e473186211cb621fc20b878890ff1804301840132b6137c2878e5d1cc21714b24464b8bfe1804202863b0de2398a31dc40515a2102ccad8e5a865f64b40f982f31b2635dc6f082c1037e050cace821303e201345cd8019004203bc0a78113104a20ac42e885703ea192c5349265235218ec73141f39aee050c1098de1037e0b040f9885d10fe0cba61dc0f1262d2b3e3108e6294d329a45678e1097370bac17993971b252b3e5678dc7019a39942f986f522a606ea567c3ab01a256cc7284a6981b2035c1d78dc71a7629960cb8e3a8de308cc3788664947f05040894a2193a634647148a1d876a38424e8d3151cb5235612994288c1b084c17981f285cb034406c8d54853f5734aea8e248367363407c8d70816f183414f838f03661a243498601016e46c44e840b7816e1c9438882e705ca0a7c1c781b30d121a4c46a80551a3209ec71c836d1439235605b87250e220b9c172829f071e1a24349827704fe014471c88d5143b0e44596460d960618142ff81ed0c1a28743498725053e0e3c1b682e5016e64e45329960943b0b9405b85ff190229945d449d1b25a09da306c29f07220b960d98b18853f02dc3408711053e274430695511c9a0b940cd87b685cb06cc2ff82e5187e3124306829f24ee18dc39580b72aa218046218a210e321c443c3815d147e311cca18b9a93a30a7c0d982e5143a2884340871106de1ee49fe8c488c1b0a7c05b87190e221e1414f86f325e50a7e0d985ff05ca30fc4e88c49053e18dc306836f12b224f496296e9039e1cac3008c43144202dc3928711173621e4ca193e9188e2f7417381931c19274630681b3053e0b942ff8c3f0c0a2e6cc69887913a245646ec49d185ca06cc5cd82890fda311a43cc6f11a29183614f81b305ca28842ff8c3f016e1c9430287111736634c1718bdd13a22b3a14fc1b30c020b9462185ff187e183431c8c470fe21fb461d8c4910f229a40d982e5143a288452181b305ca31242ff8c3f0d4a1cac3d2893f10021c6405b87110c02310c3c485210c7218f461183750ba25afcae78d19325a2e6caaf829e90f306cc1728601188617fc61f860d0c72311c3f68c490fe230ec38c80b70e221e242908a1d14421c8c392871f0c060dbc4ac893f100229a42e88879036246c4c969967152e105c1ff995b0342068c0c78475262529a60d98a1d144229a243cc1b305ca180462185ff187e183431c8c470e3202dc38887890a421fc461d87ed1892) (ReplayFast.packedGroup 6 0x2d120d9c051007e026490b81b300ca133c95e52f3aaea38642e192bd88aa385a8d3c20d043e086c8d352af9b6a358cb4f8e88a4ef37dc41399190161491606a9471281a58ca8ebc0f323c947062059264a34f17fc30281e91bb1456610685ff0c0a07a45194e659cf6086c6f24e63acba201a71cce39191e5602730c0f3101939762ff86011cb9397e24e99469cbb173c3324e5b8d121a4c3008605044e082c8e6830701da4aba31dc0530c750196cac80649ca3036406a8d349c77052409d8d969c73013c0268dfc957f2afc7354e29a556575a706c7190e4a1804302820b04de0c7a6fdc23523ad378623a91e89b8f1774bcd4dad88c6163cbdf4d9b8d2609ea6cac7190e221e226c9c13930dd35de2a084e928b135660a781ba99bb17fc30086f32489323e18689d2957f39dc2728d988bb71c6439187d90b7216f42ed851a94d31a9439592d890bf4634493455b9d0239ac2748d98857b323c66e41f39b3607cc27084e31b2907ce73484e91b2d030e0a793fa8137014c080809a80cb019406181f2851f105ccad40c38bda3992032c1f30b7e397442f8dc70292030c6d680651b260a3c07b855b024a20ec469852e80cb01946bb82bd03e6010402980f9242e02646ac8abf10be371c06880c31b5a07cc2df8e5d029206dc422881d286a118c730967d08ca29a215ec2bd1bb71a4469dc68108c1030e72e885f1b8e05240f985bf00ca35dc61f8187030a356471d8d3b01a2030c046958a957f177c7324815902a58da42fc2bd10bd156e26f84e514d10af60f980651aee06546e382bd029239742f38e64857b01946bb81951b8e067c69d81891b5a068471d80c32b5237dc42380d503e616fc0db41f380ca35dc2ad8e0d057a39746ed814d01f2143c72d804f08122afc0c481a1032a067c6d68e3b1b8e34ec0a4803701aa030cad4812d102e202c73281f31c52566c186877d14652afe0328d771bb603e470682bd159e2afa6edce0d057a369638c87230a36345620a957e989303549614acf8e321c8c510c05300ae146a15ec55b0c0255b472d82bd00aa37ec5108e630c42261a510c77b1cc9217e0328cfd1aed0af60328d771c1a156c27f8d931892397c6ed8cfd1b8e3454ab68e5b0d221a0430082bd19722b3c2308e29033a217a15ec0651aee38342ad84ff1b26312467e8dc7057a345471c8a2099fb1a443408da4957f010455f42bd9a2a38342ad84ff1b26376c6248e5f2ada396c0328d7702b2010434885ff0d02180430286030e2233f471d87bf1972636c23084210066039c077811b011207b415e8acf93a61e045678dfa9a2b1a04706855b09fe364c62482eb19fa38ec0328d7702b2010434885ff0c0a180cc6d8461084200cc07380ef023602240f69083057b08346f08e29057a52c267ec0651aee064c0c3819d1b8e36b469d813b01aa03dc0478d14997332e46848ccf0ace33f271cc6810e221dfc3db4e0d9c1a01946bb8e1182b2310a706c0651aee5b146c98c490d221a047068da51b8d38360328d772d8a364c6248e5d1cbe156c30085c716a613944998e5a989301946bb81891891376e0328d77008218143018ca30e0a31260ca8dad1892371a6d2c19108c1355602893b89a2b515c0914a219c520bcc5108dfa989304ec07b80651aee06840cf8e3b1a76023c06195a9102e204c41a8855107a048c0b382eb06e20ec45108e291bf6566ca148de09887108429e463b81f2485a2adc6910d0218ec2308e610c76397c6218dad0a821a44391855b00ca35dc34987250d021c440c8819d1b8e38ec1b587bf0b8631ac1ba8cf6988701946bb8c43030a34ea621c6910c761a040568460943b170cb64463b80ca35dc31d81951b8e39943bf8e290342217e1d88e3a8c7718ec73080651aee39742e2885e8c7701946bb8a1d1cba06240d08195033e36b471d8dc71a76052431d4c3f80a238e2534ce5b14cb180430198e2943b01946bb87190e4610840ac853d31ea217c0328d77033e34ec0ac84210a7a137c0c48dad00821c9438880d52586364c07c91f1261a068494d8e3b067638a41718147045656341288e1090bf06546e3463bab1a030e12982511c2264b46f0409b8c0a180c01f809a80cb030c7148143021a1c94388863b1b5a03cc03282b905ce044cc9688251c22207442f97f71ab1217e061810d0e4a1c4403282e7325a384471485ff0c0a03841da8dc71cca17cc0dd808303d101960618e2900ca371c50e80651b8e030c7148a6510be3562532c3ab04ca394242fc0651b8e18ec6d680f3018638a40a1885f0226209440e89d581a2575a032c0c31c5203ac53280651bf63464a28814f13aa06ea532ca691bc218ec6d680f3018638a40a1885f022620ac40c8e1114ca34ec1278a3e94cb38440618e29032e2992534c5ff0c0a07b2532c3af1c7528fe04780d7015d217e0618e290bfe181416081ed1bc118ee31d8dc70d221a0451f863b02fe371a31dc0c31c520eac1da8e511c2209840328dfa83e717fc300820d044208747318e110de6108c33240c39cca29a47088a651b8e03640a0885f03e600e43be8e63043e030c6c9863b24ca233c3bf8e5d187e397c26485c70a6130fe708818f32d92e6e23183ea818729946e3814110be030c41380f1290e044c15c95591bc20b0c71d818f1cbe13245cd4bd7843e5262532c85f0d22)) (q (ReplayFast.packedGroup 6 0x56d494c8ab289a71c8c392810b097e146401f805f019a1a442ff86050e2205740cc8197329a158430580d30bde108429e84df0cfa5b0c33085f72372134c6be8e4309ce379a269c06507a2180465c98db242e015c269805700ca03c426794b513c638f41618de28cfb01946d38e171ae203dc26794608c170664032815d187a35246af84cf0bde108429e84df28c512fe39285190c162fcc0cb81990e2218142ff96c32372019433084bf1cf635ec6f28e411cee1824161957c897f18142ff96c300ca36945328661097e35f46b695931b02131c65644bf80ca0f442ff84cd0cfa39bc71e8de3097e569233ec0f10cf92fce04b805f00ca372c6b584cd01e204544128da514ca20c4a3b8dc890730b0c5f986613021182e04b860b1b7e372c6b580d301e2353c1a28dc90cfb139441c460b8a321a443918725033205fcca68561021630f43058cb71aba139433e4cb789be034c70a8a6509ca384a305c063196e19f40698da50c1519f633e8d5a996f1c8c031871907ca146c30580d31a9203c441c8d5c987b00fc30286031aa920e60318065099a51a2305c06507a238546b895211c2e03c495f8cb10ad232a228cc09700be01941e8851901ae182c6d28a651072384c6df8d8d036606546b8952101e252d254dc4cd2b6920e641c860b0cc221fc98248398cc23654305c0cd0c165e6c41c48b380ca0f44304992b15360bcc6c448a788f2527241cc4210c16146406b80cf012e03346a78dbf107211e425186f51ba520e61a280970cc2098c2658dd11b92361c03283d10e321c8c2ff86011b9e147c2748ce5325a561a305c09700ca0f44348868108c217ac2f48dd28a33025c697860b1a7a14642f7867d9a2a299228cc0971a5e01941e88519032a33f228cc60b1a7a299403283d10c1634f428c8d412ada2b046948d2b09be03c402f94608a33182c69e8d2b012e34bc03180cd0e321c8c2c1867d2f36146233ecd2901e201941e887190e4a1c7c3008711262a105c5608d3f0c93138ca34460b9a56019438c872307ca0f043058d2901e219242c184e90a3e19f441c88a71a4e119417248a789d201941e080cd2652118c172483989d2160c03283c10e321c8c39287110ac60b945a9858716a119f62748d2900ca025c69783d10bde2b04a3146499a82025c697860b00be03342f0979b1a5634a4078806507a22b04a5a460b812e34bc0ca81b380ca0f446ed409781aa025c0d980d11a4e098c69986611a860d1469e862100ca17fc300992d1a6218245ba4097812e06cc33087190e22156e6ca887f0f05025e06880970ab6356c03281b30cc2358c30285ff2d863544304803f019a1804210860b1a9617dc6a9862115564a64a288d5705e630f2305c42100ca034404b855b1ab60f040d986611ac618142ff96c31aa2182401f80cd00a6054c04482251aa6188430588a707b1182e031806111ca19222fbc0551a324a64a2842e580be018c172455b80ca06cc33080d1012e358c30285ff2d86354430480cd14ca10540fa847108aa358402b80650bfe357c8bd855b0136656c6a68d5d0a82131c65b455b807e1c6439185ff1a96146494c94511aae34646a982f31621025e04b834588ea07d204bc1b3012e062c0c6806500a25534391969f0136058401f8099242e03bc13186610c0a17fcb6180d100be1c64300851f068a118c2fb855b0c1635a46bf8d6d1ade35e4304862109d233922adc55b1b31182e02f806300ca133c08a8825105622ac45283dd00ca0f4425f95ff325517de6ce8deb255e36047248e6f09d2139e1619418868b06cc04c926a812f02640d9809724d507d630086032cf5025e0fa8051007e026490b80ef0366098c33086050bfe5b0c02c805f00c60184032803d0e321a242fb846308f211d441c88b31cde36747038db51bd634941e0863b04ca06fc6c087e31cae02dc3e187c51d1a1bd466e8113104a20ac455883d0fea215c1f58097012a46d4af084e70b2619f4305816b068a213266ec6050bfe5b0cb609566916718140d985ff2d861984231847908ea20e439287110e321c8c2b1826300c201941e886890d26180413287e306da02dc66e992b0c1212fcaff8ddf0c4222cc5938863072e07da66ec5ff16c216242428b6a907306cc13180650bfe18047028de91cda3a24304862116e919862118cdc85cb0b9409242f987820faa0fac1b30132014401f92170e461c94090810b04ca07d407781b304c6014402f80cd2b0a048c26f8a650cc20be41798e531c4e51dc118815725363952330c0ef1bf237f417794771be637fc118965483eb06cc132819d00a2098c30285ff2d86018441c88631ca207d46fc83a71be907d630285ff2d8600fc03080cd05f20bcc6ef8e27037e08c4330815703ea022472b84150c42394a728c8631ca20e9c6ef96571bf139466fa96571bb916669a081228ab7048402f806300ca118c23c84750ab639ac09283c105cb20dc45783ea83670364391872505ca39440288099007e485c0d981210b32385c0c6819f0215166606c82e51ca206cc028803f0132485c077805f00ca4af42678d712a9a369c979846308f211d470c8e130b861504274859902494bce728945305c94af61728e51036a2d14242945283671c6439187250e22363404d95751b4e158c70c92f303664af470b93178a822d0a95ece1f0bd2) (q (ReplayFast.packedGroup 6 0x1e403d8aad2db6354c507863712f525de8bb893522c2255403b8075008a01e403d868b1a92283c0ec92e912ed354e35d921c9aa311b42514d4da75e39fc8b74d4b80f201dc03a807b03b2255493687c715761aec9748ac29a930e044aa83950d5245dc397893b25b221f455497e503e223e2699c045155e1a2c5614d21808a270c34589c8995b012c6c9401b80360114343824517da28ba649c7530ca61e0a53ec583317529be4e488f9138929ae01f8045086e15dcaed4a2b942a0764a49926d156d282e35d86a12a5d266e35a803f008a266a4edc38913b5266e21b857508c1264e025933493170754c3a4985a8120ab492582090ec2324a4bdc1d9292625de9368aa892e3348423049658bf24ab24b0c6a10f5525564cd896b12aa25944b8905d12c125c63a887e912e24f444b049718daa32b43ec896100ea01e4122970e92cb01dc03a86d512aa64040dd834112ca1f944bb897b130a262c2c185ad25ba0dbc4b8498b930a15b4c40838f301228aa4c2c7e5132525ee1a0807700ea06ec03c807b2e720764bf492dd06de264c4b8ccf3127e20048c9897092ef1b54c80897a92cb0d0403b80750daa2554c8081bb0ea201ec49493272f5a1f7496e853d071e0dbc4b28977153e282c537872d2f5125de4c9895d12e215b4831496580ee01e439b838b067e1e1a4aac019002e255482e817b00ee01d44b285bf03763e2c2b2932725ba0dbc2c1892913161cb43d48935249a466c4bb84a90a8a19ec4c289609317255482e807700ea25942df81bb0032005c0bd8f8b0b02264a4b2c95512ca262c82e8929008a1cb46998a7d1512282451496f10d1629ac4dc942d150134ce4bd87510daa1f741c7905d12525bc44b0856b14570dd44ae906312e125964aa905d12521d443cd8019003a259453e8a0914525bc425e8a6b1456129c5468c9f8e5a19aa4b2c955264e160c82e89290ea225944c54a2b8032006c39b8c9f30ca4b524c5d05d12521d443cd8019003600744bd89932de21cdc64f9865097a4b524b2c4a90e5a15ac350982b2a4e24d4926919b0a8a19ec4b28375130b49d44ae496594564a4451149558fd625ec3f4898b0fd21f94699896500ee01d43a886d500f201ec4aa858303b262049e8930112ee12a42c2899312ba25844b8872d31360a7487e893b275a26124aac9771326159c254872d313624d492685450ce65a044aa4d33808601146a58d331a92352e2c389769a93264c39686a12a4e25da699ca8915861cb4c6498a3155a1a749ef49378d4224da695d0292ea63d72693c6ad1a4b16045594685848a1a12690c43309450e1e1c392ee9a2b5da42774d138eb6510267ec72d308124de2c5893699cb0fa48fc4cdd945e216451c4cb7941e216450c4cad80ea005c617c5af019530263968bf38d5234825cdc08d019e51bcb1c49fd93fa279c2c489e495671fb4c3e4a4d890e16342cb8499149929ee9f48377258d291e53d8487148e163c24c8a6e93c71ce4359861a90b71acc42d4891852a09d242dc7392f2d07660ec80890b065ce442d961d1122278c4b8858d090a25ea4f1c43d2fbe264c8d1897b2496261435f874522f245ec4b589e3312e25824f1d66b07320d649de489192ca163c4bd859726da25c242fc7630e760a94ba7485b8b065ce40ec808912ee58742c4859512f612144b2467d872619f242cc73d30c520e644896ce8cfb15ac1ba920b24024f82305c0cf10be58e20ecc5832e720764b0e45f780aa014c393871b0649139e02a80510d321a3413f41d983b2139c28cc9750b2e259a273c05700a6160c3b1851f0966259c2ca897883b3015c02880530b06467421e81d912f21624b4e897c83b325d42c98978815f035c12781d910b62154454881707b2003405744d3878201a445a947b07d5075e0eb945f2bdd07fe23a8de103fe4d9a265d26d240262d225fc5953191016604b80650e461c942ff86050e22146402c8d87033206440bf81971b3235a40858d91099e30f46a580d3097e36346ce96c31b1246e430495a4897f016406986611b190ba623881f480b3025c28c82e9032218142ff84bf2d8636ec0c28da301ee1c94349819d06d6370c3408711033e1efc6e6805900ca0f4430086613022134c6a7809309ce37241e085f71ba6182c6de84cb037e2c9c1bc88588c171bd468c957728a117de2ff8b7689cf025c02f8a6503ea11c426f94671b9d134e30285ff2d8601941e881910cc2604439281850d2606741b58dc30d021c440cf87bf0c02098c61e83450996046c5938c0906f2344a25fc51905d2061404b81910e4a1a4c0ce836b0e461a440cf85610d021c443df8dcd00ca17fc3028dbf01a6353c61e8345023612fc2638dcb03da1a0438887bf1b9a36eccb58bb30bda374a25fcdc3097e36eccb58b8b17720de45ce44bf8e321c942ff86012b36479cabd83211566132c61742e98a32025c02f806300ca12fc0bf818b031a35ac6e680f1099e045441288ab05d236fc0698d4f068a5a7c6e48dcf28a60f042748b9a85d3025c6e18d6b00ca0f4439285ff0c0a1c44b618dbb05d220e225fc4bf0a3200fc04b805f019a01941e887230e4a17fc302810b187a134c6b58d4f01e2034c6df84212d8619842fb8dbb302236f427381a31b860b0c089945f2bc1139e0668519007e17dc04b8d6b00ca17fc6e684cf14ba) (ReplayFast.packedGroup 6 0x1cb401f89ad25de0dbcb5d8d211392010453486cb1372271425f97cf315e26c41fd89b48083005c4aa922b134e006c4e6896b0e5a00fcbc589ac807f1d241ba97d08037255400b922b134e1d244b587a110b20e1c4e189ad0bf21cc414e801b0bce2724b7d89472dfe266c4dc401b802e0e1c4d6922b134e13044b5885913861cc44aa98210afe26f200bc96b12aa1e4c00d85f90e6200fc020806b1346273400b89a70e920e5414c8579137212a4b7f887b128e07c4b7d923514dd005e01f89a312d6006c398895500ee01d400b807900f607640228295139225dc4d6839306e20a6cc5298df128e26d48b98349047223cc4e286d10412492c065827891e701e403b807500f6076401f8045139225544bb89ad072662944a3801b00d62734020896b0e6217e43a288f292ef00fc035979d1399011601f806b139a01044b5801b0e6217e44aa804525d2251c4e2874511e650044d648f393460a6cb7f84c18af226e215dd1630f9901ae00d803f008215949c0893b10fa24d48b0806b12aa01dc03a807900f60a544e496fb134e076493698a5138a0e4c4bf89ac80d7255436c89a306fe01144d383952fca29a40f88a6e808b255403b807500f201ec15d4041807e25ac00d873100821a94035804485770764974926d1389011600d803f00820aec02289551346272431c9497138a24d4a4991612df6269a15dc6a512d61cc44aa89a306fe1e9c49e88f700d6614c4e4406b92d6121c24c960b136226f421b98a31371011635287a112d61cc44aa807700ea01ac31b89a306fe1e9c49e88f730a6272437786af2991010e35d86dc808300fc4d1803f139a0aec31b8043007e179c4b5801b0e6201d403c829513921a7c260803f12d6006c39885f912aa1e4c03b8041008a01e419f89a70e920e5414c8329241a3ddc4a4877b124a60fc87644c192d6255403b807500f201ec0ec897f135a0e4c1b8829b314a637c4a589b511ee492cc2e89b085771cdc0218753007e179c03b807500f201eca49833f25ce1e243f7853d27d6128a021c03f0bce006c303807900f619944e2803f134600fc4bb804306e226b2021c977007e179c4aa86bf007e006c03b807500f201ec02181d924da252c47b88f31391010e4aa8745007e25ac00d87310bf201dc03c833f008618e44e4404392d625543c98041008601144eb8f951ece3e347be84c106520aec4928a0107261bfa4ebc96b008a275c19489a693af43ac26790e292ef00fc2f3801b12d601dc020804500f225dc19f89c9134e18e419490eb2e52438a4bbc9550d7e006c03b807500f201ec0ec926d129623dcbce8ac311e71a7c31c86da8bcf2734262c6ad156500fe00d896b12aa01dc03a807900f61a9c01f837d03aa179c26282eb03b21d5c97488f312ee2aec936894731d6489c51c940902ee121c24c8a8d14a65e4c54f4977a5d201e403b807500f607644b5895522ee24d49269161233649b4c748b27281229ac0b08edd150923ce4b5895500ee0104021804500f61e6439b87ed0d5a2acc8328f691bda41c41ea83d3099a0444087906d0ba614f426f84fb09fe47648338fab052e58fca8a8a30898b006c01f837d0bce07544b587310bf2255403b8079067e13143578487140a23cc5358a093192349450c48f3890e29ac5028595141113164b589550f26010402180450989179e01f837d003607542f3896b0e6217e44aa879300ee01d40208043008a01e403d829511e6076419f8a15098b1d2419493a11ec6131482b48f383aa0df44b5873112aa23cc50a8395288a241c8b0887291e725ac1be8977285e2b0c4aa88f3156e49b4c75979d146923ce4aa94930c6e4fa4479919b31d228d44bfc245073252f24bbc1d506fa25ac398895500ee01d403c807b127a24ec49a92c510ea45849f494450c6e28aa2f3c96b12aa1f0403a80410086011403c86d905120a548299049208e3d8426784cd209e41343d885e70fe500fe4b589550f8201d403c897713f225fc14a89f50512266c2bd86b513ca27f44f385670b0201d401f804500f611846a890c092ff25dc4fc89d712fe251c913896b133615ec24389df13c9275e4bb89f90e6e1fb435687b906de255403c89d713c627bc35f982713b5277e4f3979313bd278e3a9865325cd25de00d86a712d61cc44aa937b070224d48b0897713ea25fc4eb8749072a4ad4361848713bd25fe4aa807700ea01e403d81d925d249b44f7497792d61cc49bd893522c224f447b89550d765434a9196fb13de18dca4989d6803725ac4aa8043008a006c4f488590d161ce430c89f913ea18dc4d1872d0d76548a00dc01b10b6270a00dc955008601144bb897f122a458400d88590e7218643278d3315765b6c3a28d4b1431006e4aa897f122e45ccc748977155e1cdc517801b15221fbc997401b92ee2abc4aa897f122e45ccc748a2f00361a14540401b92ee2abc4bf8917244e0df44f18a2f00361ad4541497f92ee25ec4bf4a8380ee01ec03c807513362a0c4b5857b1522159c4aa858909521e6401f8043008a5e4c9e9854514a2058421386d7090e49c4230869b052a1ec4ca249e392aa16244b584a90e6a0e4c14d982131aa637ca848a0f2f2629cc3a28a5124962aa24bdc9550086011442c87390c3234cc31b8d5292ef010c02289e312ee45dc49a9161127a23dc4aa807700ea)))) (q (q (ReplayFast.packedGroup 6 0x394e9fb86cb0cb6008c00f802100de06ec3f898d3232e35441d0817b0e3a5402728c40709a538fe76d824f20c138f639591869c531e6cbf94e27a3fe486cbd249238bf21ccc14c89229c0b19bc33a98b70f4937fec5b98d69bfb005c21092829bf31d54c3d46698f2219a26f4c79526f1378e06a9276943b035450e4ddf854e4f2a6dac37330bd36b61bc98e09b4f1c9c8ed4d9d8e5650ea444c03b1111325e2df8c969b271cc4c64491d8e8e24726c6c72f305d362639695269af31cb4c564d6f8e5a628a619c72b18652ace3538ab293eb013c4fa49e5ad7e27926b6c79f271535a62118e5c94f708f453d4d638d4a5b4a6b0c3773239357e397993e9ab71f046d64d578b5660726aac72d27252aa61bb8aa89aa31cec8dd4a8382722a0a26ec0f32b710be620382f8887f10fc26e405d882e01724c2c3991309352e10796569a2716b46894d498c0663421fac4b507e934ce2d798e485630ac4b9b43338e760cca692c73b2731348e39d93869a431ceca714cdd8e7653ca171c73b05c533362d698fc996f1c3c38887130e1a0b7a619c79127512b0e396943c95771e549df4ab78ec25b42559c3712da92abeab891ce955b0a6cc2a4aa98e66562254fc6a32a0d2a46bb69754951f0e54b7740a98d2202a229dc53b298d2a3601e960c8c5b0dcc3164a898786522a542c017084a08cc6784a8381e2044a540c3c72c7529de186934e94e75ccc1ba838115ad29be80d83ab21a529ae3ff917305365364337834894cf1d1cc184a57864a0c7408296f694a7005c349995694a31ad48e84a4d8e6e483a524c7370f7d291e3af863494730e243bb4a35946a15a42b38a62946b295c2b68a8e946313144c74a2f899e03c409c94b494571c34389851a94531ac4a484a23b1364804c454a19802e1b2c8d887532c0240bc39d928486270c4c39441d7837e075a173c73b05cd285627f93a2942305242e381b6941f03748d94a0982a2579ca3c812d02661444a5f4a07802e47ac92943c988c2106c07084a284b71b0c2c7842b08cd02f6357806b11f2180405e92e1092e096c1e486e6940b1034263969894034c1c06584a301461b2cb4449fd88c636b4bdf858716d127e600b962c93eb102c4d649ef806e398a4f4c0d11c51279e41188af2d450f6e1e0840707b527960ac841d0a7a1de43b687812ca20b7ca5784b52d51278e0ae85dd0a7a1db4b2884f505bd277e3ab87888de7005c8d486f322a5276e2cb8b508167094c05949d781aa58ca4e6c039006e3a624e2c9c531012726b1885b1138b09bc8ce49c3999a0a6c4de8377047a33340ea86a70c6e270c4e2887710d60954b6a828119a61ab43658d22938b0a6c666873305720b14a22832718661cdc3ab94930f0a1fb4c8549c3999a1a9c66a834114ce65541bb823d0536075439986a7127a24ec49a92c510d621d48cd916f04aa6304c9f82c9069e103c10e81431cc126f63998377047a29ec96683a9059526e64dc9023075240424dcc3b521b926d620683d693632dcc5878397164526b601d9410934f04fc09244dd848e032405544d789ba1bec26b49a3911e4a0446e89410a96266e33687aa92f70d5c080832492ef091413b495d802e25724b5c01701da25768d492990f09255636897252c025c72479c6ab0cb651f2443c01700a639ca02ec50300ba00bc200487b8e5a15ac99c8c2a90b719fc3ee48598ea21fac94845e7a13e3b2c129905289831ccc9ea44bf86161ca416692ea870f1cdc3f7932c85fb399c0db407b871201de356873700ed01e61608f7280ef1fb43dc40418e8e010203ac7470b1a54ba035c6c5315d01161bd8886808316343e340358e5a1654c56401d8532259200dc911240260aa00cc46528a9005e00d8017245625ac4aa80190e621cb465b801d008233741c382a71a66457419380348083005c00e8955245632dc1ca873b00ee01ecc1396ef0d761b0c35f89151a6625ec5288aad15521fb4329875324fe123c29e8782803b0dbc1b992ef19b9006600d8017003a0a5c15380192d0a005a00cc019002e48ac4b58955143228e471f8373304e637c35d86c30d7e29dc5618a5324fe2aea00ec01b0032005c39d896b12aa5f841b7801d0e920e54978838b147208f433c9827053a629c35f98df09522aec53b93c3151900d61ca828922c65bea00ec01724560e2c50c40198032005c915895c803300649bd893522c20e04354801712aa1d241ca97792d761f2cbdd92d90b06496c361801d006a0a9c593927f144500d625987550e765f84ba786912fd500764aa8749072a5de41c096bb00324dec49a91610f96496c3e08a4d148d006601a83810d52005c915873b12aa006400e8a090e920e54bbc96bb2f764b645148a890d862a143cf82a7149218043a9872924fe12f201ad37b10b624d492683810d52005c915896b12aa5f3c2b597d9006a283c5398a51072a5aec96c8aad24fe2aa201ac96b0ad64dec49a924d12aa5f64be7893d11ee005c9158035140e28140208a152a1a354cbc88a108083005c915896b0ad649344aa97d9090e281201ac96b0ad62554be784a926f625044018935249a24ec43e88bf07021aa400b82b9006a1d241ca92b5287a622496c8673052e152c8ae8327076e0ee414382832a96136c26c83d502920bf402596488037005c915896b12aa269c1ca801b139a) (q (ReplayFast.packedGroup 6 0x1e12956c29b06e20d22440c44111014a6e1cd87c8a5331cdc3f2931ca52300b425e528b80fa0cfa942c2a5066a0b9a4dec29b13794a0e31c93e8a4ef06246925273872a1d241ba829d24e32a3ca268935320949ae39a829b31bd494e368824507320824a0489852e0e028413f523b845e08d4173522b85362592912c58d0b12336a7b3c58d0b2633da6abc4710b65355616c81e682cf023c0b34ceb81e256e2674c0cf2b4d32be01b80d724c9329606e95de994304fc20484e50a5d29ae1bc8a6a840f12cc8bc85ab040e355a642c7e526353196b18812e989f03dc0b4424b82ee092a622c055038641b2620c5ff0e721ca2618c3510b124dba3a1d4090e8a1d0c0bb8b630f8630c45be8c3587124612618c7451692058437c8d550ad6251c3d48c29126a2db4926892f090a2ce23e1c36f2cd51d0e3a38745055a1d0c1c791f50f861cdc5ab83891ecd1f0e3e1874528122b943a28b7d0df24dec49a924d02c205dc5b18edd169130a62c483510f961f3446e93f88b330a94171400b8422529441080bf0012002c2cc4c27a0925d12610c1592c6920560678814917708ac171425b86a222ec1f4825a8f9f1d241a888dd0b121e4c2b384a90a8a19cc33b87cf310e251a1a8c589129a1f2c2c4894d06a21f323dac7530c9e1e9639c878486a316244a698a50f4a0d443a48b150b1225348c698a50f4a0d445bd86c30e8e309a3d2c94d127e16242b493f286a325342c487cd0f4a0d444a685890d861f2c483874718511e963d283510b1225348c6890718811e962c4894d24921e941a88589129a46349748ca08f4b1e941758351129a16243da865327fe30d23dac7a506a216244a68ce90f951e961a88589129a463493f8b7c86a313141a887a518421ed43d8836f0b1225348c6888f0f961f34a1c87430d6e64bc60fc7370ca64b8431a92730f0610840af896a86a30d442c4894d183d30863d283510b12253403b8c1fa31a62945bd92490f96241c64587471862492c6574c178e120d2a3d2c5650b122534c52893f182e308462292490f961f3437c86670f4a30a460f8ca4988b16244a693fe984316244a68906982f16244a687cd0aca253449f85890cce305c9f887ca982f16244a6918d16f90d462b28589129a463449f84a9182e311492487cb0f9a241c3a386730a8a0d44614922b184229ccc6a4c298ca630d493f92e918510d46622835100ed31164a68589314a46345bd92490f96241c3a38b15184f2d649258b3a983f31149258cea982f621433394ce86a30d4449f836f19e616244a6888f28721f2c4838747090e118c2c498a5231a2dec6428c1e86a324fc1b78cf30b122534c52888f06a2305ca1c93e2982f16248c698a5190a2dea1a8c93f06de33cc1a881610b1225348c6888f287249243e589070e8e305c6429409184d305e60b8b2686a316244a6893f06a2313c1b78cf318ca1624c52918d190a2dec2438c850b1246341c484a90aca3284a0097c50e923102642c589314a4924483838924a531964a6918d164e629492487cb120e1d1c60f8c178ca64ba460b4c21a31a2c9cc5289071841313e1a8894d189e4892610cc8525d23082627c589314a49243e587cd120e1d1c333923b24d6313c6338c5124963082627c077183f313c60f924b18c949ae929966b00ee2c52929c6010f3e50041228c292d163112912c589129a46341a88b270f3e489433386bb0d862dec03b923b157a32841228a432d1548ee2c497faa457500462052258b121f328c6c6bf31b90d462c4894d111e0d442c4894d0f9936d611e86bb05125fbcb814d4b8b065ce46a54655a31a58aa100c2010caa5f3238bc233044a1c5a103d3eb322208a410383fb0ec21b3c31a8515198a04ac0a98e61239a120a6a5c5890b0a2dfc6a5924b16b9352e2c38589167d1ff602687fd1a952ab639981d51b6a358455683ad2fb621ca21ac435079d444e3b389aaa0b341648895221847a096290fc7510f0d3b967528ee509ca3b8290dc22d067d485e2d19326a41f0e54be251db886635b24e0c395246926ae07f971a934300ec01c89a1138226ac399829b302a474601d803d0e6618428e7c2c925ca096251fc2f32ed123f606b821111fa28fa72dd5ad0586215c4158a82802f005c72d463b802e18ea8e6c017253546ee00b95c8a373005cb414a43802e290a651c017194546d600b98fe9103005c44051a9802e594a8c5c0172315092e00b824aa30f005c9c85163802e62528aec0172a15456e00b974ca1d7005cbac50e3802e5bf2870c0172f4d437600b9224a107005cb7243f9802e0fe23a0c0170e8105e600b81788937005c24d5071802e4382836c0172dc5127e00b849e97a7005c5e95065802e4a2a82bc0172d41413600b9690a093005c94c5047802e59c2376c0170dd91c1600b8704a053005c8d45023802e54a27d5c01729c13e2e00b93c49eef005ca154f67802e500a7b1c017261d3d8600b93109d13005c9894e7f802e4c32739c017243d399e00b908299e3005c6784921802e2482731c01722b5398600b923a9cbb005c9104e57802e485a4a2c0171289395600b91cc8067005c0194089802e0222729c17d01d61cec0c08e531caa1fa4b4387510f0a1e0c2ee91b29cab06049fb83a11a4a12648d94e53802e1cec9fb8e5331fe0cf40ae902b1a4a1c741d087e90f0d) (ReplayFast.packedGroup 6 0x51540574fd7a622416c822821b212518fe31f864316e93d1e7ea8fd91fae3f6c10e8a8c8ac7158c2e888eb22e61ffc1a587ab1655158e5b88b6b16461cac9b1435386a61c94344856306ae62021a9c79b0e520d4c1ac971931013c4e589863916213bf67a38efc9d6b3ad45cd8f12a04342941d483b52041429685283ab2005521e1199222993b1aec64e50b1a1625e6263fd6172c2605ea5d3d42506e231fcb328ba6a90b1b5413c50b189f652aa825c1ed2c2a3102200c79b080263ea7bad0b1287e2a348254f6d9eea3db2a30c8172c6d515e0149460a89b1ac4a9d4e9d807200f401b8e9c9d23079ca42944c815f02bc7484d9b8606366c3944eff809e3bfa7abc0cd28ae1b8a77ecefd1e8a04f47ab50dbb0e20d3a7d9cfb3075a0ed486d5481a93a5c2aa37c5ad02f54c4682d9310a8cf00acb9a4ff9884225c2792d81132ca2b8a69ac0651a6a383c70d92f11bb13be677c8ff894f72bb45898b0515aa2c4431c8a7a9e4303640688f171e4a18247905461805a05eaa2fc10b1cad5166301975aa8af11e4251543b85122b8277dc04b1df53eb60258faca78752ac36a9739267d3dd61da83ad1ee93d1e0a08f4686a71e6c3e983530e510f76207860907ba4f0a82dc21f042e0874a23905aa6b30a245cd50b7807a202c40b80b1001a4d6277cceaf1ff63e848028ef91e1600dc09e840f287542c676289ef1fc142ae85590b1080e42da855c40f081642aa988d44720a107b698881ed289b18143945447841a550c7845051843208848285441873e0c6aa1fc03b0c12103cab2543d8816438aa1dc80b011a528a7d6c04f009a3eb277dc04d00923bea77cc04b1df1356602a82250111037606e8d58a8731c6cafc43dd87ba205aa16d3fb1fcd0f7645183dca8571a1c12193c09df3012477c4fa38da65cea77ec143028204e47d14323904a20ac40e962b1dfa3c9478e8f171e42103c19154279fce275c7654ed58daa5cea767ced51da63b3aa0ccae116e22c8c5b58cd1161d3af639598409d47401c84f83b121293a6e74d8ecb1d463af43bf8a3f1d81504679394551d953986730919ca8073c2c9ffd4551d5d1b8e3718f0b019e3aba7b6cf6d1ed515be2a0856e8027102c00953fd81a24b0a957c757255d4fe686185c3218d4fce7da85c31f6d429e8d498fb09453ece84983ab214d3ec67d883ab1f653db61d58f6c902b04ec40a4f47828e04ec7a340db80a2036c0444e93845608c417349f5823227d441546e381aa034474946e1a12a3dcc83d8a3f1f71199e37186670dc13aee21f904c88ff014423f84811d754fc615482ab209a0f3c1fb83f90b694f7e14093dea7c71b4431a53dfa6160ecc1d790109f4b05047d253d580ae104c04453cb81ee563a9e2c1c9236246f28e0c05523814f0e12780b4a77f093c5714eff80923bfa977c24f25dd4ee631c8ae4a753034c06b8e90824f03c409353a1881e438a9a1c251268547068268033038646f27d2c14502723e927a5c13b02923d2a769c04f23813b467688ecd0b861f647695399820204c29c9c289116d04beb21812ea7231ce48c850e3809600e43fd881f9062207c29e507d8db21fca83cc03d26b130e66398391187141ce8069003075e4062189d1f10e760c4a16bc73b05ae1ca2787c69304f13c267848f0f043e084483e4f0f9e1241cc10a90929e13084c110821d20f13ac6184982287e31394a3b94ad07e10b961e082e49d5b0ab48714ea1895230c274cc0312a750c4e27c831291073ab474c8ea11d623aac09c82f304260b0444140af9e163c1c7898f09015e3c3a91fc14310191ba637482949d770f3c8264e3f8b021f9499545e78bce3aec71f4805847a0dcc9648805153d0e9635e86a10ad253dc91783a5247d4e2e1bd823d0d5253741a451638b1262ec3a48923128d307e3f491628ec31cec300876129e1238e3a98c1e913b17d40ad80eb13f1011611e804485a71cec169459d85f22274471859d0ace57ea8e6c58d0f950cbe02891cc83bf0f0444e88a329360fb20eeca831056206442b81df03ba01841975387838a079a9bcc2210072050ca4c536f8142029c13d53438072520220cc057083237ea009c85d1156004a9a0c613205d4ce60789584a5c352fca95529389ca03c4a344c6582ba14f24bdd66b28120ab4122839f0eba1b5418e832504ee09fc4bd815101be31949944a6785360dc43978a6697db4a4c1dc813b029213ba105c5ff0c362fb401681c7287d07260e4820a88034c54970840097bb1a043db4bbf8f822ef45df4bc585360a745ee4bbf977e2f1a5decbc50b1216345de4bc5979616145e2530da5d64c345b9533580a6015418d532f8d9e4b92996c05504520222989d18131494c460e381ec992f16fc64b4baf895e12a45d74bbf8b262efa248c49109160222987c7310e6a303a986d80116bd4bce398860ea5971304965916ea5e3094c977c60915c5270e5fc8bbb13863182975d2eb16d216145ae52eb8b1a16245a8529f8d0e19fc94f4eb9807a00ec01b8eb885f71d2417d42cb8c720b2a972c7530c9e5e8a648d55b0b1e163459842bd99220af2970c02f00620ada64bcd5b0b122cca15ec2bd192e33e2404c609081e202296ecc2305322faa96ac26d260e1a6a3d1c66d0df61e8c2a252cd8e5e0de4c5052c78412525295ed495205e4a12957c73b066a))) (q (ReplayFast.packedGroup 6 0x3c367ce8f511fc63f8407895f09e0f50d47798f1d2bde3c5a778d025298e0a347b288070ff6209c40e8ef11e8e3f642678f4e9de350d47788f0d2bde3c1a893cf1528aa3ada86cc38b0fe53ca614483b517363ca2810d0ef224e43225dfd2251a052ef65df8bbd17a14036810909121b20eb480651d5a41a48440214eab8cfe1a1c13b425181d6065c7fc424d849a0944755435f86be0e82876d4d70dbd435e34f86a315c541de2f395a6a09703540584fad831e1f427bfc8271bee51940894baf8d42484cc6b47a5ae4e51cc3d246e3975e1b8a7a6c14102763d321b0c40f081644aa057c361015e4c9a7abc141028e3dfa1b0c36102b217646214e9ba70e1a6a1b0c5d908420d84370c15f0a790d863708e9b015e1b6421094a90b5e1d4436987dd08ae11443cd8fad06c21dd430d904b0c02529c33243618db202bc3708421295205fc3a886d30fba062c22a845730fa1e6c3c28711291e14f41b08f569f5b1d4421094a90da61f743cd8fad0f0a6484825c457291e0d84b9d4fad8e221ceca4794a7270d3c0e06880d51d2d3a6e36c80af084214f40af919f18ca529c3708e9b20ba0a540c79299015e3c0a74dc0af0db2467c370990f0b5e41749a6969f294e0a5449487510da61f741c784631f5a0dbc74d828928213eb6b478fac9fbf4ee45714ecd86b23b327bdc5572e013d5e8a98f0394e64c2a766c2cd071912fe25f87848dc317643704ebd878e12f2751cadf1af22b62165cadf15ee2c845b082cb16c520a682596a88dc302bc36c98f7294e467c3a884212c06643c29e8c652e5a1b4c0af81591052115422b987d0db21154c05838f0f3602e40d49363052a523c1aa8a3f057209ac494836f1d360a243704e9b95b62ba456e8ad715aa2ecc83148298ea202bc36c919f321e5cb4c0584210a7a056463281a50f3663dc23c9603193e10cc36981a708a61a6c1aa8565269a0e3c23194a7052a24a41b788289d1310dc9cf4829a8220a2456d8ae915ba2b548318ad68c970ca4414864a8cd31cb43344cfd8756425264fc7110e4a1c8c7444c339eae2ebe06c93a8947f0e340d447bb8cfe1eea3fec1bf0ff9002e069800a928b1e1407f82de91070ec487647d1a7be3a8a3b3c6d52db1196639d82db0f0916a639b838b135516768628f73099e42ca2b1d26702d110063948785059a4b9a191c659011102be0578159296102bea5186d30f361b642d480af084217b4191853d18ca1dfc22991530ece1dc49e8818f326215dcb9d43238bda10842d494a30da61e6c36c853d18ca1dfc8a99881080209b419181af3262523a191c6d90bda1084a5180af06461f943bd87710b52416c3cd86d3310210041368aaf2ed614f48a9877f086611d44e280a12e725e643b38c6531ee11ec23187c103160e346ed82b9209a1ca425294190ac60a245748add15b62b5464f8ad68ac728fc2b193f327f2170c78990772121158e7fe8fa11ff6400c274859c8803528c36985a90bda02bc1919881071e1b6421084330ece14f48a987e50efe1dec63298f720b611ec0b084630f3614842418a653122582413591d5155e523c34e86b3205e5ce410281af0e0a0dbc1c682b905ce0a5ca0c87d11f46158c0da88831ede3ed47ef8ec8864716a43b393d0815f16a4a5186d30f3610842f698f70a7a62040a98baf08a602bc064936325a902be36c85ed084252cc3f2877b0ee22ebc226976b08a61154a5186d30b52620429e8153026e529c14a876708665e6cc7b877f08c61e6cc7d8a650d3630ccb9c843f04d6090ca158f7b128a100415c94190fa202bc0da832311070a245748add15be2b5467e8ad686473a6c19194551e065d9c77940af910602bc14493fe98670d540d24baf884217b429e81532966528c36985a931025e6cc7b879b175e03241369363291e069a5d7d4a30b52510c36986d90fca17b4c4084210a7a054ca5994a7052a1dc4bcd877f0ef61e6cc7d8a651d7a3b34228948f2ed606a4b9c826b28560e347bd82b905ce0a5ca0c87d11f4628fc1448ae915ca2b745718adf175e1d2c6194fa38ada159c5b34ecda966522a75eca650f36069ca47835503511f465a68b4116862c745848ebd168d16a6a5184790b521dc4a5986d9294e0a5476687d10fb216bc369879b21ae09ec18b86931f45435e36c94a30b5252cc23c94a7052a1f6436992029fbf0c8c5414ecd8fb2528c2d485af0b061b4c231879b0db21f94a5998f7294e1dec3bf979b052a1dc423884792c061084bcc8eff1dfa435c22a844d034a5dac1b793851f6618fc7ef80d9043e0a2445b8ecc9fbf3d5ca5e83ab04423f7c4f78ec2a70b4e14a0150d79dfa069c0d480ad08a202e41b79363291e08e4a6794d905120eb41da8bb321ad53664428bb319721a8cb8186b929c9533ea679385a8760a245748add270a2b6aa67c885298f3f547fe8ffb2be63d52475cba511d552f676094551e3952ce3f5919ea96310842f6853ca9471faca5154ad8e760e32a52c28915b5528e36c919f321d28fe7b78a3f1f69522ebcd81a6a8bf0a245d95399887202aa8d8d1b103920b9a9b1c7250e46517a988c0f9306528fe8478a3f20e942968009017075e402a7d6d79b035d3bfe0258efe9e133c247d6880aa12710741e396a8a0b75b84a33504582a64e627edc88515220eb486b4ecd875a0ed476648839106) (q (ReplayFast.packedGroup 6 0xe84a0c85c320410d6e36c8f471f6e460cbdf89fd1f462cba1acc079032600642dc846308f208de7839410803301e40ce807903261b643b885370ef6061c3aa836f1fae3eec3f9879b2ffe444c7ec82e105aa452cbb587bb0e5247643f184f7071e18bc00c843331f60cbc4e4823680331b647a38eff21ae1b643f98359003250ec1448ed11fbe3ad21acc6e31d722ecc65c82890d723c2c36f90ab123e200c1db814720a259149fc8fa31ee90b2e2e1962e83f710fc9b140a9a7da61fa03cc5370a6a1b64a7481fb00f21124a54818b08ae02a4388873b018b35b451f40a983f6031436c853500f252a498d844908a20fd405c845701ce02b429b94e90eaa1e1405495511ad902a61b7838d06b20224826923a80f314dca7481a7018a3eec03c80a90e1e1cec786816f06b60d5c788832f2d3e11d4237970503fa3aaa054c0c500f24c6c244917b0a6e53a40d387550a6a1e1499680a906b60d5cb8940a989121e147dd86d918fe519c1178fb12e4e1eec3418f9d29120b9c152817b06be4dba03ccfbb03f6031429b94e90152534ca9984ff295a069cbd894d309661e743aa84df2e9e0e3442f82d306be26e48298f4f00f24252054c6d91e8e14dca7481a703f60314054873b071a0d6c1ab82cb0d1a09ea165c6d91e8e0b2c18b846085971b647a3853729d21d548b292310b7233f2054c6d91e8e14dca7481a703f603143aa860b01520b2a305cfbb034e1d5478f835709ea13dcc848bb305123d92165c755018a1e1436c8f471f7607ec26f82cb0f36182c3dd87dd071a532c15c8fb728be3d3a305c53729d2069c7dd87550f36113c76a42cb8a6e53a40d394570eaa03143c285350db2128c0368f4703f616e416584610f763eac34398d3071a0b9c942835f04f50b2ea3387550f0a58eca3987b507fe0e3417392850556369a0fdd32b018b14dca7487550a6a1b643bd8771018a039c22884492952062c22b80b92ed60fd48bd93eb03f61fcc2d882cb0e4663d472b82b12bee506454b993319723e8c31c8b4685971fcc36985b12c621e6c3b8853729d21d5429a92d50d36429c241835500e213dc51f904d0e5107ee29b877b0db214d406294a927d645ec3b884512ed602e422b818b0892039c05694e906de1e641c583890fca07ec29b853506b24d8c72b84ff05620b2a1acc07106b107ee9f5917b07ea14dca74860b03f51ebe29b91ee83f71d5429b853506b201c416582b12316456c01984f903f60c82165c3a12b82403416587af28760a242c48aea8f5f5cac442460b9e524fac231853729d21d5429a84f509f613fc23b847903da1a6c77e8eff06b208dccb1826b2b82182c778901e8c173ecc7ef82891de6428a1acd61d0112258c6da8956818b3eec36c87af0fe61e6c29b94e9034e1dc43aa80c506b247649e840c58a6e53a40d386d90ee21d543d787f30f3652243bd853509be0314231917b091258c42d886d328ce31fc1c7988f31f65cec371850309ee3e843598efd0e523e7415294190c163c84a0185c31e2d031636c87af0fe614dca7481a70ee21d5429a84df1e8e52740629533071a452ca748efd0dc61b643f9879b0ef65ce436a93c32e760e3c359844f2832182c7908f170b863be2305c28917663b4430540c58db214d425187550fe61e6ca4487d90faa0314a3747af8ee21dec1b787af07160e243f2853729d2069c3aa8799291214d436c84df23e612cc8bd95332e9e10dc7a3949d0b0613ec27f8c3308c24da44149205052e1b64a4e8f4729d2069c0b08ec12422455c64e4ec1a2ae3b3c7608ec2a423435c1c791571d9e1b7c48b891522e645841a598a516593b3e1448fdf1d9d47ce3aa85350db202a4a2b94672e761184b5481e70dae52728f7c05330fe13e48c5514b8f3614dcc3f84f919b93f8634886891fc2327a893c4f5231216e2863c79907193e767ce838ca15f0cec3bf932b0719403e267943ea00b0c0c13a4fe38efe4caa7f0c503090520a6a2c88288b5316a45eec71117b916a63cc85a89fb31074ab8877b0ee2444c17082d521b2424c71446958eea1a523b5d1f109f21cec17082d50e523a1c9588bb28d2b1dac16a89aa8d071a0c34a84609faf1e643aa85a91f775afc6ed4fb79e7e43149ac8eea9f631ce432f87849ee34a8c4eb4f6d8eaa3db43c2865f15023dc27d0cd652d5207941c64f7d946a2964550856b14fd3b3e77e8eb5076a3eec7678f7c8e1b1c34bdc4f9d88421ad44b84f719aca147a788c46313725042783cf07224d19567888f5d1f4e3acc32a89269edb1d5438991650a3d3d96864914b28213d468548fb905de42527a7cfb9308a3dca67ec9b91e1633f48544ef9a01e3be27a3c0e1321d3ca6a238fd69e3f1e7c9e44ed1876a3ca47684f1d831625c2761cefd201e40147d08f55287a3ff2681c5671a053b0613a8f1f04060c7c7d88f6d2c0a205c76183ab1d8258dc78e460b9eba3acc788860b1f4d3c867648fb51e46182c7b74f0b9e16400c7fe846528053c7e13a936b267e47cc8f787bb00625aa2761cec32c6e3c7a767c927007220cc41b8df705160a241da93d71d9d3c5e8488fb7218e3dc485782212741006676490c11e46006485a4c4f8126313a786d34d07193c1eaa783b528aa3b5a779ceff1eca42ac7868f0701a23c84ad78ef31e3a0b0478b4f07900e1fec413881d1e0d) (ReplayFast.packedGroup 6 0x460a051c019089a1b6400384550342063c22384530eea1e043bd822f04525274390846f0a0613fc3d780a32d2e02aa237ce0b1b72361471b8def2562075a051c46f01461eba390c0070ef61b64a4e8463003211540d0858108a61e0411b949d00e21dd43aa8c3308ea147c390872708de48ec7b0838c8dc7161ca9244d3800e1dec32f87810032338c3aa87750d66113430d84d309ea4764169936889a700640d180070ef6197c29b87810dc615dc26946e3865e118c11b4223809e088a269d18326462f12172d62b1e4d001e00c819b000d077e49389e7106d001e65c85370a6a006417284ff0a06001c0d08455089a134c8128eb7208240fc818902d1e2a11940ef946089a70cbc10686d91e8e118c81289cd1d6e3d7c8209007206240b406b81df050a205c0a19011016a08b47fb40698282051c7b54013809e201c03488a1116a004a1ecc04f1d3a46bc40382851bee02c47624285809e3942003c6d90a6a006422a8cb90342113474e82e50a0613fc29b80071ee63b2c85c90b32156050406a804f1eca3d1c1978463041a134a003c1a1089a140c29b80071dde3e6c89f91350282013c20383d9041a0a141978b9b1e850f6606c9392844705041458658800f114c22693910342063c00340138782526c1f740079d3a140c00381411eae3d4c6c28e9f1f1e3e446fc89d7078224c440b8f6911460f62003c21f0a060d8406c85370a6a137c003804f29321fec40b83b505120eb400980b51d7e351c76b8edf1bf2584472a400786c23fb4770912b13ae196440b804d000e016c4519085065e0f64111906685cb00640c780191972068426f82e51f521b6422a88231d5e3f547aa8927106620dc6fb88af2c660334371990f089a118c23a8ffb05f23ff2411cfdd1d6e035c75b8da71ebd0b9665c86d90032115426f8823019a035406c86e3321e3a94753846308ea113407b8ec705ca3b12411c019034211544114ea9908a211c4188df728ca0492411c5370a6a137c75a8ea51d963aa409d86d901ee561441b882305163a7c77790e313aa102c74b8eab1dc13ad629b853509be3ad475d8ea11fcd3aee26f8ebb02761b6414582891fe23d4c8718b9b08163c147558fec9d7703dcac288331bee0a24ad44eb59f3e3d344eb8813103a205c01b86d91fa63ee410f94991f9621c47808eab88ea3d1a750c13b01ee3dc40924dff9bee275a6d3c927254658ca6aac0f72b0932e600c84550ee21ec40c78cb90f3635542d886d32c62114c223844d0d360fd496a83552d2e015c27b8e291d760e326aaccb90032068436c87710efe1d54a4e8f4708a6111c6aa90b11b4e452c8ee91b104e9369e00c87b12f660e323d7c4f90a060f3c3d74d558db200640d0844d0ee2114c8c88577088e527465c879b0efe1ec43aa856506de14841c787d70fb21a6c11c83551aaa5ce4135942b0c620b9c14b90d7260250646d387ab126a24fc8cd88010692172459085871635369e9688b3d16ce2ddc5748b7d0d7a10ac31c96f89aab0d5400c87b1071933f697c8b84997300643d8907c993b01941e894a91bb530ce23c8f46984f3d1ca549398863f456c18f4bc593fa5efc64b8b3e94af1aec6ff4a538e4e295a2d4c5730b5128662b38ea0940f1e54bbe46e984661ba2471cbc525b91ab635688e293df015450c49db8d4261724e4c59513b526e61ba96ea824f04e4093496b82823d2a442c22d1aa91eee3928a52887701448dd43f588760fd23dad335140d1dae39e939c8d2b10844b5468380724e520bcc39902f1196606a89ee8c171e7487545a98f3a41c225fc79f208d100634c906486bf012431f93a6818b265c4bc896f130e1d149bf407986b62dc45af856b1689006603c80190f021dfc29b85350db253a41af80e7295239548bd93eb080203147428f7d197206740c580b9083e140c9b144018f3e3a1c7be8089033a062c19d8a3e818b01e400c877f0db214d41af94a922f61e0422884570892039c29b94e909be067430580c5207a3e5c86291511f9e44cc7a68039043e103c99c883101b2012c3fd40c59efa02240c5833b01890d7e00c87790f021dfc3aa86d906be1e74259917b1e8e52747dd8401097e4014ba7435f9f7600643bf86d906be4c6ca4e80190efe4c9c3cd877f0ef21e043aa84f5125210021afc0190ef21d541af82db13561e7c863435f86be14dca7480190a6a16a43cf81a7091231fc19d90c68b530d7c29b94e900321e043bf85350c1616a4775903d1f2e43148a880d50282087c7e78fb721c611d4205913c8c171de429b8df9060a61fa2d4c5370a6a00641af84891caa16a4a7480790ef21d547be8e670112069caf2822d2912182c23a80a10a3e369c0bd8f63048a0732305c53729d201e40d3853506be122400c8f7d011242bc1ab8c268b5301e400c853729d2641c76681a686bf1b647a3807900321dfc7db836f06b65efc5b88b3516be2d143508d7886b73e8c5a18569169901e67f1801980f2061c00c83598966462200cc75500f2006436c83590e221a04b5f8785328e06747fc435980f2067400c8359264e1d5403c879b003216a40c384f50d2a1e1432c8715280e0e321acc0790032064cbdb8079032600643aa85a906b21dac1ad848908c614dc29a8f7d01123ec47b68683046e11d45d9851f0e261c9c3c289ab265a08bc1c283211fee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x250e5a7836f07122da45b98b8519e624d4926979314f524be0b8836f125e250c6938c27968a30965a18079163a266c5a64943925e05c4693820184a22d7c29b836f040213f603c882316e109461b7825109fa2d9c5998b2119e649fc1c9893512862d8a27ec6c31ab601e45b384fd1641094629086e30a42121c128492f969e05c46938171125e29ee2438b3e925f0dbc5b9892f16d25e4c46e893f27c22e123d1c7ab0f461ea251fc569104527f63a4920e8e1f14842c490c1229e1dfc38749e78ad6208a4e6c7930e8a4d4c93643d98fda0f624cdc7010726162461498d5128e15143ff899a8403121c64d8c95189a1cb42b593e1072600fc49a8c2522c248d464c806b040212748d4425186de24c41288c509263159c2c4839325520d4227ec72d19e60e4c27e492f8ada340a371c5670dc522d619d808891431a946b74829a36a1bda411d2290f5224d49269161125d1f4e9b988e88c7f0e4cc749175185105c63aa8535000e0dbc31f87710ef61fcc86c877f0f621e641c486b50fa612cca6884372e9e05840c58171052e11844148b8316520e4c1a59281129e48d4a498b7a8fa7001c29087af16de2d945c185890fa64fac5bd85fb0e8a49b44a48b2915fe0a6c6f447d38ace16e486090e9076a466459d47af99a632ec62e8bb717ea0e4cc749281129e48d49248b7b27d6322a387d0e9076a0ea4387463f800e0dbc9a6863f29a61c865c08b4b17062dbc6798935249a2d942c498891dba1d240b0940916291c3e2e5880106a119561ca87ce8c7f4d34003836f0c7e01a4a68858302c22e045c19171165118fe9a68007169613de5c0863f17022d945c18b2916de0e4c2c484f68c7f15ac2b68cf489fb381489444f7974a107e4a38c2887b361b41b0c49d23690ac69b28cf2851f1a9457142858b122d92128c5690b12094414288e90df61be49b942858ad25ff4128c5890ad2172200cc56d3019001e36c8007084225441428c85000e03b421080190e321c8c36c8951050a16c4c7a904900ca0f44c9687250d020a3c4b882510316067417395f7147d0a3e00380190db2108438c872312a20a142d898f52c621c7c0c781a1034609947f04285800e0064c9683610db210844a884630cc203b403283d10bfe1a0414080b70fe61aec8a9858121ae5c2c4b8825131b61b7c038820d0316067472b891526c60ac48b0828f050a17fc30096fb1e250a161428dd086c3198403283d1326e19842ff86010e221ebc269805706bf107c55540a5814a09a2133d63728b621c212fcd7916bd097638a873b32a507e625997ea80d312cc21b97ea80331b64003842112a203b4219801922a6356491980690d6a0974b1887370f320a041b7858107120e2c94a95772e1609a4b5687550ef61b5c13f831b00e207e49028239048e3d8c86b945907c611840568a7b00261b7c48b891510ce4584b8196fb15d509763cc825d04ce1a6a00cc6d9000e10844a8835f2c6201a4076836f3126097c2c184fd00f20a042908019132e2e145b8904926260e541c98b17282a2caa12fc6d9000e10844a8989329d60d7cb1880ed06c20f641b7825e89a71d5429b869487b3098c9194361b12658c4219800706de5f8c12fc0130db21fcc140852100f2097c111899719fa412481f83ab21dd0d7e1b086d9000e10844a8989301da098491980690866118c26f96ad0ee21fcc3bf877b0fa61e6c3eb85b1052a09749e8944104ca467410694eb0d36523c1c68efb09ee5964229844f057238a475c82d51dfa01e4a0c8655036a0f6431f835f100e3a547bf8ef487b33cf4a2a8ee886c31b64003842112a24c6cc49826124660e3c140836f0a42097e03c8013044633f45c2931316e1088e350921312c101a636c80070842254421984ff0a0601a43cc86b5302501a636c80070842254403496310fe603b40a98d5900a6412428184ff0a0a10cca7582230dae467412f895d0e1e1c5439d948f23e20c74af281a6844753ac36c80070842254421984ff00d258c43f980530a0603b422998132092375472c8e3680d3140c27f86d9000e10844a8843304ca467200cc6a10f5624f449f88f710021b7c2e486bb16e5004e35d86b916fd001e00c818f00320d8436c87b10fe6001c38c87230e4a0684009810b09a616c4c7a8720802700641b086d9000e06840cd853508aa14dc3bf96bf0ef6019401e84df051e208c7a3832f08c608340348dbf1a5e37446b590251b92370406b8143002501a60328285081e36a403483b51ae638ac1118d3680d3025c03483d91c250a1604b8065007a360473781410509208e00386d900321154344871909fe014c0d086010d261c7c3028fe11cfe5274158941e8f5f108438c87110a6e005c3c244d388421a4c2518c272f1d0d8600c800708aa066c1b0818f09be36dc6a28dd31d42367a1b0c00709a600640cd8065007a5afc26f828f0342387c7468dd31b0639c406c91a706c2050400944d38032063c26947218e321c8c38f851f0342068c1a28c9e89a71b6400c80072a921094ca3932d0bfe1a249b087810342068c71a8e091bda36dc6c1994503ad001e00c819b000d11be1e0840707dd08de74793388147207443840078146134c00380190aee111c22984550a6e0cbc3bd878119c61b642128665046e118c23784fb0b724a243668ce704d61a6a237d37d13fa) (ReplayFast.packedGroup 6 0x15e412841ed818a01a4003852107120e2c0f68bdd098a1dec3f287af016e22045b741ed8b0203120a1c7812aa103160f680c50a6a01a4ab887230bfe1d541b7814315422964c7a8a950b061a942438a4f1af2134c53f414383da031429a80692ae2050c65182d30fd202dc1008a7b2372121c8938065090e376cbdf819d1d02133c6bf429180ca00f402c8d99009613da0a1c0690522068c0c7819b034207b4062853500d2019430086030a6e0b4c3bf87e9093a121c04483ff041a16e4bdf8d411afe39b46d98e311b9e050c02784070cb107b629a80692ae207b4269c57704a349a40c58dda83db031412881ed0fd21bd434b41ed80d21c8c12887550bfe1c7c388838503da019429b85350bb6134c029805500ae01b47be982900b25e6c6f38e011b9a36647358d7d041e04ec20390e289a7094482e825100d21c44269869780d202dc062836f14f61c3c36445db80d21c940c794070bb5094606280690d2e1fa412880b68d2f080498d80690bfe0b4c4bc896712de260c4508996840301a405b80c506de080461345db818a01a4391875505a6121c2dc98f489ef04f407b933285a7031403486890d021c4429b849d09a620a2062c00716de0314a6980c500d21d5429a800706de1c8416984f727a213fc27d85b10bb61eec34b8a6089ef4c6c64e42d3818a01a41b780070e421c940c79406852738641da8e30818b01a406285350d2207e42d5857719390a462bb8ca2818b001c5b7800706de2d2c49784f680d301a4062931f05210316034829102e2534c06241718b5a5a1a062c0c5168a0314034838d10be1c5c396817112c6283401f8aa682e30dbc3aa80c505220e3439d806910be5d3c14b871709661e7416988f302e213ec035878f16460a4c37b478f98f62f44149c9b1303d01a61498389018a2d14062897d00d214dc062829305221d544ae87e90f1e5a1c94d8c1f09f658649a2806b24fa09845708b6d161e2dac8218af892bb03145af80c505222dcc1b787170ad61f9e41189fc8e2f03145b846f795c62e645e6839514d10d4e3a4839505322b0a149c0c50eaa0a4403485370a6a0a4c39b87ed12fa2572149c0c512fa0a4403486f5071a1cec269429186a6031606283890ded031637b94d30fce1bdc3b887e7090e01a429a85370fce1c5c148829301122f14062961c8e2f14dc3aa87170d8a291c6fe4931a27a535484547e78dee0e2437b94d30dee001c3f395f70d2e2d2a3f3c6f7000e0dbc39046f78dee24c43f386f70eaa24c43f4878f00d214dcb4386c7071e5eb43cd853506de0e3439d91d9052e0a44149808912c63df44b789971812255a498c6f71c7e1bdc3aa89310b5a33340b849318dee001c1b7892f16951bde37b8d2712612576149895c92631bdc4988755071a09443ce84b310be0b4c4798c990eaa1bdc498838d0e760944ba7829710be0dbc4bf856d19e624d4ae091611336607c9398ad49337258c5828a7d02e125fe4cb81710b56322a128c36f04a23092498c6f700d214dc29a82910526587237bc007169601a437b8535126215e48bd89509263001c2908b8311032ca44988b648def001c5a5836f000e2e0427b872d0dee2ca4c508b1510be0e3237bc00717050f662b4899a82e312cc440838c80d301a40b8853712fe1bdc363897d07b11bde0b8897f0fd21b1c03485370d5e1bdc4be849d299125fe0348353800e2dba034c069071201a40b883530ee31fa482e435380d205c4003835312fe2d2a1a9c755096616b4bd7877106a525fe0348171000e57dc34bc2b117022d9459d92f523ee25fa158cb650b0e2cea034c1710a6e01a415886970d8e25bc1ec46978562001c5a542b182e201a43f2966702e201a464285370eaa148415886c70d2e25e41ec46978d8e13142b294a10b061a5cbc9896707b10ac60b880690eaa32143f2800716522d9436a87dd071e2cecbc9838b11be2bfc57392812d9d01a60b88537000e01a41588b4b0d8e1fa435786f712de0d82034c1710b5a01a2158c1710a6e0dbc2908cb90d8e1fa4b4385830d5e32ec2b682b099771bdc4cb8360997305c4003836f125d250e1cf94da925f4c045c08cf3126a4934594892f162a5ce42d88b3b2f262d92497ccf3126a24ec5b2829d249a1cb42549793275a2cec5bd931b0ef64faa440c88103f113f6396977882e305c427e931f09fa534c49789431689326658e8b4d1612358c5a3494389fa624c4978b4f163a2d3459783930b1e49244a391730ffe4e2c56d492f89fa05c498f84fd29a6250c0b8892f09fa12cc3ce875506de01a42c184fb00d62c8c5b88b6d07261c0439685fb14d227345b582971881250e5b9892f928613f40b88521090e534c1b7892f19172cac59e83930b1e49244a3917329a205849c68ae8925f15b4679893f100224ba4a1c36f170a15b49f0893f100213f4290892f80d2160c2e444fd82e224bc4a184fd071229ee5a18b4506de2d3451f8487165d13f6497838902e224bc4a184fd0d922d7a4bfc36f27c250bc5d946c98a6e14d41b78b6719e624d48b0897f16661b2493f8b6324da48d41c78395161a09149018277018e07f40ec497f9ab649b4c5d8b6312fe2c3227ec171125e250c1b7870f09fa27f62438b348e1f27f424385670b722cf438798890e92500458349fd8ace12a42318a3f13fa16e458b94010e1d)) (q (ReplayFast.packedGroup 6 0x1efe3df85c11101319e4b58fa51eb5318e78180cf1e29317e4b093e1169531668a9838d28124d1262bd153178d31468118560821304247bd4c3795ae0e4456a4c31845a079a613d70b2aee309611987888e1f509438743a7ae62428c1d3900097332e6480a901d07464022105ce9904153026878905f277e3b62602c3732b4d2fee04780931d2d2fde02981511cce04ca5f8ce552c112f3e07591b2979b091c9cc4881910243025e4c13f028a3d225e3d169211a40741da90a097875904015964c977f0ecc1d890909773103c203913697631da43b981512c4d2e7ebb9909f074e42a25cecc4f2a6250d25cccb9921e60eac8664b99874e0ec486a4b938b8e39e2561c0f11b412a9e7c38f85098e13247c14a918e5e0a6c88e4a7da25a451c304906a94f745147e784e52279220685e85c720051efe86090bb0b8a40023ddcee71dc61714759476f8ede1d94394431b84120c6a37bc73b29e11a5e266929288d71b2c30543cf883610541e7428f83c20b8a100c6a9051d02de1008a4314fa1eec10087110d021efc05b80650dee3904721846b098e331c34b8c588f77080452182010e221a043df8a9114fa296453d806507a21eec4cd8881090e1bd42d996770766373a548c7f314b129f6651820094f7390472185c71b8529667428e7d0b8e374a506c74731d61f2a450c29b06e25eaa44dc7972455080644d82008f1f1e3c4504a01b1e20a9419a93db0eae60621a8c39316510806100918706a127f639698d68ddf18dca91435186a21bbc5b98b7116462dbc57089b18d421aeca2543518402461c37787f314e60d424cdcbb906e6317a387cb2b06e22c021a8c70f2229096e12d83508ddf08048c386ee92ff1afc4aec6a928951a5e34b8caa8ddf1bbc591895d0dde08045708b7316e21aa41c9944b0d862cd4a21816112362d124aec6ef1646160c3778b7115c22dcc5a98393125f49744a388e5a2e61ffc9c546ef8402461c37748b5867a22d2404c33d06761c82377c6ef101229cc450d10b202e171488848098dde29cc80b91150dea426c2dd83ad076a123424990f51012433a414c7130e361e0a404ce6707411ebe8da87828ddf08048c386ef14e61e3e4ae88a08e43127424b80888ddf121c2dd46c9843620221a8d03d228a17148a7425b8d920d42100c20104b61fcc169c5b7261a453a12dc201261a096c665911084b7080498682d30b6e096a169c4870b66453a12dd03907661bd486042018f1e08043f9930d0f5d0806986820104b61e3c16986af10521c8466b8cf9178e1d1c37786a90e5a54bc36191db19291c863c7882905a615ac12d878f0e4232ac377c5b70db2406488681490dea1bbc84e9117075a087c208925d0a62251c46887ff11ca256432642d384b6080468882d319ed20a624385b322310b4e67084af0b260b4c64d842b242a251c913854d02c252dc20098988f5f16dc88c478f8f5e1e3c3f9825b19c233dc6888d0d0d764b7c4a588f71a222f3cbe18d530e7618dc3c5878306760cf43a98d090c72341435983e128fa022416e98388f1f1e3c3d7c38117651e3e12d8ce11a221d1c7b38cf7095e0804be182d3317e326a12dc20104b61c3c3f982d3057a16cc450425b84b60e042b685691761096e3c78881105222043d7820104b6220465e852305a616cc81a83b30dea42f212dc25b110220a63f985b706a11ebe6658351a07e171c8a4425b8ace096c66a434386fa2f6a12dc2011102159c12d8bf706fa2eca12dd7d5054e12bc2b3835111ba0b4c646842b04b61534667816111f20d9c135836a85a71abc8ed420185a60d0c100882919121ebc3f98c670e8e31c462f917f090e31421a1c20105a622044148343222216cc88a84870fe52206912888119dd0d0e5e48bc30f5e1fccc9d84af06e60dc41c9874706a230c446e81610686244c0d581a90ce65f4c5c9811b023a02e41b08bb90e821cc4571482985a608044148c710ace317a414c201105224bc4aec5c10b864052497c20110521c3c3f98ccb114340642e3910c910316145df482986e62eca3c7ccdb0ace32c2364c5c10b8640da169c2010f1e1b243dd8e452216405c88a85c50fe644442d98d570dde1bd4236806b21360b4c59383ad20b209ac87a47bb8d920e045d086c907022ea41c08b9f07025f3c5ce47afa07a45142e285b7229d1b263c783752216405c2e286c88f1f15a42b68c570ada15a465f856d0ad232a42c687ae8e1f443c2e3901a8cd70344955943484031bdc100878f08d72dc4235866b0e1e318a335c7bb19ae1c0465a872d0cd630dc94693dd06660d843f947af87261eba3ddc56b19560e4c2c987afa4ba251c8b987ff27162eca100c2010dee1e3e98686c98b6e4442100c6f7040231e4635856b18b108061008ce1180a33dc6888747095e0a6c1c995090e6a331a100c6c90ad61c8410085931955080665583930e8e0802364c6c917f51c862b58cc88e2f27a4797470f98d65f3c62c46f7af6a318c63d8c7918d65f3c1ba8c588d93335c5338cf88d2f299c5f842d38dca0b4a2edca911fb6402a27bc6b32a75134e0708a0085a71bac34d42519f963f4c3108fae84031f2c4a391730ffe08041288a6b27162e3a128cc052d9e2f3a100d82d18f107b60f6900101ae3aca0f6c0d901aa3b22062c065081e101c73740698a6a01a4ab880c503da) (q (ReplayFast.packedGroup 6 0x6921b6c3b31c99012638c8711009219842ad42e98dea309a024c1a3057a361408580650e4615fc3be8a93271201246e58da3159a3744697840d2c66469c72540498efa01941e882e92b962b448d3836d0b8a36bc69f8659009238e41a28d5c86db01946bf8e791b66127c6a042e98efa1a4c39286010c0a1fbc1b6838d05720cd416c954714660ba4032803d1c72340c4038df713ea02d432c8d2c93eb01941e88d31158234a469e89f51a852a4e04b8dbf01ae34ba24fc4cd24890af608582bd19c2069c24f8681149a2f743f687e50e2201941e887190d121a4c61292b331b64d8c647827706120e8224fd26900f10af622a81a5057a1ec46b842bd88aa0694085857f093e07d439193890e3217fc15e93d1071a0cd4a0c42bd8fe6121cb3e82bc83eb07d46d9449f821611542bf877d174e025c6c28065007a127c076992d1b161bd48e18a331526340cb224ba7974e019224fc723021611540d2857f27121a2434987250c02181424f87ef8fb21fcc24385b88aff042c38c86890e4617fc30087110f064a9411a934b2712397c24388871b4a15fc99282bd1d1515fe08585b489435b0c8de449f86da0e3419a954704ed07ce03283d10d02181411693c082171c9408581f31b2a35a4041822f093e3de40c382e2893f07cc6ca8d6900e21c4438c87870bd21fbc0858725247646e424f809b071a06ba24fc1f31b2a35a438887190f0e17a4114820d0b7e01646d289d314ca340c24f41f38e321c440f98661260a1fc461341f383e6042c3498c3f0d12180430281571ef20cd4aa3827883e736e43f8957703e5127e6c28da883e715f46dc877d0fde361403283d1021616fc2ff86010c0a07cc0d7849f071a0cf419a82d92a8e3c9451991d300ca00f402c8da514ca38e4062964483e736e43be85df0fde15f46c2810b0b7e019401e87190e461c7c2ff86010c0a1c4404d80591b4a299471c80c503e612841168e912b8a0ae4aa39159100e59244138d7b1506365a250c10b0136369453281f3018a062c10d899b12ea290a24fcd8f1b3d042e2df806507a21c6434886810e22042c25087871b2a35a43f785df0bd208bc94e872505c6127a250c06507a21a443408db90bd211846dc85e90bbe1fc43f7810b0b7e55dc349819d0d121804302849f066a046caa38c3d04f1127e349872506d601948f8870f1c8236ac6c88e471c86103426393ca89170b6cc14410b8e321a24349871102161e1c6ca8d690bd2198411481a7090a514c13c41f580ca39e4ac88d7e82171c6434486930bfe1804388810b067a0cec24581a70bd21e0c952866126964acc24f410b9b0a1c8c03285bf007a1c6439285ff0d02180430287112ab2122c0d385d50afe17a43c192a50cc208d49a5848f094207d4b3e88871c72016408581f317ee0144cb495471a8e5e2473e4bf792ea39fa245c7190d121a4c3888db90fe230942458a65068a36946478278891736e438c85e90efa177c07387230e4a14546db810b1b9e514c2458bf69b9f36e43be87230e4a1fc42f48db70216323c38c8711184a1a247874db7818a38e42df806507a2181430198db0066014c02a91591b6d36e638c85ff0c021c443c192a509324d2a681cd0300c936de02c8d571b5132b66e181491c812fa66ee88891be9086e02c806507a239246ba8ddd1b222a9c10d8cac974f372c6b595911b45266e39291bd0bfe50945f4899b174e0ecc5664d9b80ca39049608d749ae301949678e7c9a8f01946a38e1524de35c2183c3071b35355e71d8d569b53019401e964524ca372c6e688cf1b4f131c95d4d9f870a46e4038806f067d363e38c872523720d5c8fa4d8b8e321c7c02a8263191e327a6c2d5ab2b752b3603283d11599358e6dd8dc31a5e4bc46e848a79b2a173c4538d689ab717cc3c1889d0f0d355e6e5813f1b0d274e026804b1b15085eacb821f042e274cae28dea9a8f085c1088dd69a8b64dcca28ae29a6f34dc6e0813d1b0d34de09d81471b1d34363b186f70a124772684c5b906b216ea682c0eb2385340e203840d1cd133f600380ae99ef4e1c90381ee99df08547694ce78442086c82a4c67906a269a4b5c96b18cd339628b80571eed338e7ca9143099a44c2670c0651afa36c4ac88e76984b5b0461280e48a03140496b4c679f4a319c09f8f4486470c8cb914cdb8a6e14d404443238cae0c8a66bd10d09ca3f12667c07f2515332ea7f822f0d663a6a18bd347062d33260ea86a704b1331e3a58ce48d5b1fb436286ac8cbb12bc2c28aba87c31ce432e83e0997f13842748fc0803b1d3c00e48fb91f64872105c739041532f636896a491431d1c1c997a51142251a4e6c5fb139932ee1c9926a99371cec45a878698370544a604c17872a306a4d1c1f1292924e68ab8c9b23591c063808393134624e48fb8c16997318dc9574403882a100a65ad1072206138c7df4c5b8e5a1cac62d4cab8512088a60bcc172e9132a636797228e3b1c743c34c9b8242508a64cc4430882139c0194c958c6e4bca646d10f1f8e138c88c48a1894e228217dc29d30ae0bea312c3e90c49322e4ac87a70d522b8a642c7530e7253ea450c73511411f361c995610f9931e6940894112c129be53790fa9103220483945758aea5b9a638c5f90e624682604c68914ca120a5dfcc09212d22065df90d1076a427218fd335063d) (ReplayFast.packedGroup 6 0x300400c8be4842f0a7c6e28dc10746370a0fdc0490bda050a0ebd6c305c5050e08d87190e22005c3308784802f046c02487190e221dfc0af87810462050cacd842101da005c34a91a900ca0f442ff8601326e0d7a0a1c11b0bfe181408587250942046c024815f268a5124085877f0f0259ac34087110f7201941e885ff1c9a360c6f69937252e0b0c606411b8092046c085877f3261046e08582171ba5042e08d810b009201a403283d10e321c446ed80ed0cc2050c3c286f50bda529c14a414388421b8424c96c08237050c0248069023638420a1c0490216108408d806931ee14f40a9806507a2376c0c598db26c5046e02487190e22075c2f681430f0a0674acd811a828701242f6814283af01242f6810b0c0601941e886910bfe1a0474291a531b6062c2df86030c0a075c029803301de374c03280972d2a360a0ebc6890d264acc9b1410b8342042a034c53300d1042e02487190e22042c2f2842100d2075c33087850dea11544a8818f31ee14f40a981fa83af180430180490bca01a4c4884210216019401e824d0ef603140c781a3152608d405794a731ee14f40eb82c7026e054c706958126c63c2404588170162086a11ac0490bca01a411a94a7058d08d612680490bca1a4439182352fd6068c3bd8069021601941e885ff1e4a4c3414942358346063c12680490bca01a421082350fd230cc0eb42358346063c21085e5046a075a126c10b2aa108d62f284790aee16ca10dcd310d92350a0fac141028e35ca0ebc7190e3e14f4c7b8153193d046e03283d10bfe3512085c0490bca108403486e08093012415e811b0092042c0c78d9500ca0f443408d690b9e108c03f8f1c823701246ca86613262042c0248d95043635a42e7806507a21a0403f842312e2046c0ce80491b2a35a41178229041a1984032872505ce07d411a8dcb1ad6368c6e095551b7636fc6de840d03ae0a1c12642359b2a19842e3823483eb01246ca866104362a5a08dc06507a2086c340810b0092173c6ca8d6900fe108c4b8819d021601246ca821b1ad2173c114866124d21c4438c87870d121c8c349811b0fca09e4453834503ea1454986421b8092365438886930e4a093c1b58d690cc21154114822f04360b8c8ca870e849f06841278049057b64c40248d950e221c6443c8786849b372c6b58da3159a0932127c0491b2a1c4438c87870f6235a42e7811a849b278434142359c5a0ed470a411b80921c4438c87871b2a1c9491d810b071a501c3f94049821617fc024959b0236061c11a8185049a4c140f9824f10fe0ecc69a424d8092055c08d8f79066a18043029547187e1a24349866104f108d602481890237093403283d10d221a0423080492b3601941e885ff033a08d43be887f023636ecc08996b15c5046e3008605049a01240ce86930e4a0dac11a810b0efa0af419a9547023630f4acd8a330572093c43f806507a20ba42ad836531b618ea1b2c06507a22b4404b9599007a355c40383b3236e37646f8995d2bc10ba603285ff0766376470b8e151c3618242638cc0857b042c024959b0efa093c3408a490e1d093e03285ff1b8639047218ddd1c92131c2e395d0846b09343408049033a2924073926902ae042c38c87110f064a9452c823513f210644438acf14e23df455f424d809206840cf959b049a1df42ff82bc849b01240cf959b03421a4c392836b02ae1c6434087110f064a943dc8661002e387c10d8e09049a093c08d870e849b0134032803d00a6015c6ab8d030766368c697824d11f90af60f9887f06d9093e4fc80e11cfd086e032803d1c8236ac6568d391bba383c6fa840d049e013447e41f380ca17fc6b1404980ca361402483dd0efa07cc6e58d6b159a3744206821b0136323c21d8d2f1b7a353cacc8215019e42da10dc0651b9610346d28d8714ca4a4c6e441f3857a012417481af07ba1df40f983dd043608c437a80e48437042c02482bd07ba0ba404d8da50e4a46f45328d030efa086c32683650d0229244cd43658d221a4c392817714860d942bf807300a21fa43ec8c09193919363408a492f8515fe98685b717263a022adce830b8e39ea1eec2bd00920ba415e8a590092042c0d785ff0e321c443c1868130fa181404d83dd31a61c948de97c285d31a0403283d10d22062c23042bd857a156c38c871105d10af62ad877d057a01240c6806507a217fc0f98f248ab70af46e9436d9a6a0ecc03285ff1a7237749778e48857b0af438c871105d20db21eecd751b3603c46c8436d80920af40c7877d03e606342ff8d35012e0ecc0328e411aea34e46ee8e49099a0f7215ec7190e221e0c3308049031e085e1b68e1e809301240d482bd009229643be8d8500ca0f442ff8605042e1fb444295770ab6372c6b58da3159a37446df9811081a03cc7f98a5b15c60a1c406455b80ca0f442ff80970afe171c7328d7b1b5e39ec6f284cf01e62b44304855a842f0af40248a590efa49a4085806507a218144fa87ef1b9635ac6d18dd11b9a36fc2069433042e20ac5d9888511620a24c08864c93eb1c6438886f5184a069a3f7c2bd009229643be92691b0a01941e886050c0622142bf8a350b86171cc6d8d7b1b5e39e4af9936328da39a22bfc09700ca0f442ff8e771afa36c470b8e83081a133407982173236156e52d986a80931604024849f88aa)))) (q (q (ReplayFast.packedGroup 6 0x1bdc8f84c3f881a102485990b9078651b261ec0cd08f2032a182ce230292051c09d8141217e42547dc8f73276603e4b628311060a32dc27c843a986706348624c278fa2306e86f8b9e982f170cbfa49e18d522782606c06925f9241648295470f113026264852a980b018c0db4c01980a059a5fbc56d15b52fce5bb856d168d2fa678d82f31e011f6e369972d0fb658a25eec5ff23c52ee629980ae976315f42fa4ba7a5da1fba30bc0ff295e185a5c9c0f1099e0452568c383098121be35487a710de0952567c05325ed2b3627a80ae959307944794ac1ad6e15dc684454d8eaa1b221a3c3470a9927f61ba89fc957f1a8c1448a5b90d623dc52d4a9ba13e488c0728f2f04ce3b6a4fcc6bb2411136626c86fd06910e1e1c48386826b04d408189f8952f1aec1448a938d4649ec91e41d78e7618643ab928d03ae4f6226cc585095e490429185672ed213623d3c6a90f4d2a461ca8ad4921b1af44864a65aeee2c9a52dca9f039e1daa52cc44f088a11fa529c48523d1290e2b2918900f128ce09f80f1124e1324a354a09ad8a06924ffc59315e927268fe8cc692a30e444a8492d8eae1cec3f794da84fb09f4496827d1392164c59849f9a766546c81549f587022b4a4f6c29906fe19a24f1c393182d27861c08d7893b30e5458649d3828259124e2c3851a4916462c88d8893571cbc57949a38eaa3d8c330499b87260dc4935497198923b2a105c7990d62082a4a8c37520c5251665a8cbf19ad180e1228602925b272459948fd81c24ca2459cde31195229e2ca8b3c8007000c6864887800633da442c00319951406001850090ff000c60d487980062ec216bc00305ad217e001989e8edf000c3b746f780061bda406c0032a711ff60018f1e8153000c05447ef8006589a3dfc00312890c4e0018312825f000c09747b980064b823dac00313551ca60018a088e4b000c6b6472380061ed238fc0033131134e00184d28e3b000ca3c4719800638a2388c00313c51c06001885e8de3000cc8346e78006462a364c0032e9d1a6e001987e8d2f000cb9d469380064952348c00328411a2600196928d07000cbd946818006472233ec0032d1519860018d228cb3000cb0c409f8006027a134c00304d11936001960e8c77000ca44430b80060c2a16fc00305bd18c600196508c0b000cb30460380061b9a300c0032aa517fe00194be8be3000c66e45cf80064fb22d9c0032989112e001844a8aff000ca4740ff800603fa2adc00323d5128600191c488ff000c34d443b80061ca220cc6a130a50fc63aa8c9a87df1afc33e43dd960e0a6457843d9825633921d2c93522c224f4480970d074748d4496838f13450de690098a486db0f041f7436588221bc21afd27331650d16152832081bf2d8c9298b0c814b000c06f80a485fb0e4c59042e98d1a110c82b8630858f030465942bdadf62c1a14fcadd0b2e2b62149c7150e390a461bc8a9084f314843df424f86ea1c02126cc5124b1025e38d8096846b02b4631421b86ea45c210bc37507b107ee1b98db483eb1c6c52941f3881a2ee20ebc713212506ce39393f082f311fc06541438f2a458a08dc5870749042e0a482fc818b1b4c4e24097897605e2032c40907e10116354804480b300ec3fe40479d5206da00bc0ed08424122001c06507a21a44340805908c2016434080171492025c02a804702161dfc3bd81f300ae031400185f100a601cc0bf926918ca3df426f8db1052238ba085c0590d2201941e88d3b008e000c2f7801700b21a04c3e809700a601cc2ff819102fe49a46328f7d09be390c6cc8d7d308a0ae416192571bcd026e1bd8bf2808f025c02b805300060194681809b008e042c0c8817f329a49a47be8e771cd6366434b8d7c8217011c0d9409b813617cc001409b800601941e887190d261c9434087110f0e042cc3e8ddb032e06440bf809a82171c64388878700061a4c39286810336060c0ca87b901370dac392809700e218142ff81e9237a01bc0298065237e1c3c1758e411aea2a6c6c840978006242400180eb012e026c6ca98611ad1026e04b8bcf0005025e02c80030e321c442f08d5a80b3000c2f594eb008d01262c0870e808f011c00185eb1b2a35a404194e8808f000c2f58bce802f000c03283d10d221a040cb92d280071c94085811b002e27fc085811b002e01240a1877b000601540f98057018a019401e804700a6016469b8807104e60a4ae1805700aa014c39285ff0c0264b417395a313b227b44f888b3159238cc7248ceb1b01000e00b811b02161c942ff860503ae042c34080971492012400181fb0286046c03283d11946108407686f512e20614349872506d61c3c03c8e42812f000c00b810b0312067c04b8d21013639fa0f9c1f3044208546f941f39c66084c703409b8236042c00b8265042d025e2c08003009247c408d801728a234644e9944902861dec5198d370216067c0f986930e4a06241b5870f00ca392469c8dab081e1962001c04902861dec00b811b021601941e887250d0264b417380031492376c52181a90136016469b94511a3228cc4e9870f00ca35d46ee8e49201e390a001c581002e046cc96804902861dec085845503e61bd40fd8a43034a05840fa8097325a568c39282e700ca17fc387970b1aea38946ee8e4919ce34e411283ab081e18240018be9181a) (q (ReplayFast.packedGroup 6 0x11164938f7285ab0b5421d4367827650da15fc08f1aed09b6027803d080e59120ffd0cb081e14320a5c47909a504de0088fb901ee03c40ff8fe681bb1d543c391651255032e0348c648023003c06e8f27029e003c0dd80cd01c63b2c046949f2c6d003e0088fb9001e09b485f81451ee603e40a590950292401c06581370afa047c0c9873f05a2597c84f836714e509b600780111f72388c2f79007028e050484a8f7301f209b400785ef200e051c84a80111f7205047b980f91d6247c416d8b9e81970afc0659006857f0c14007426d8a0a08be27c82de8197003c0be8f73028a08ba007c0111f72003c85f80cb1fce581c864826d200e16fc15f8f272fea211440e88ab0202054c9fd94bb09be42e4232962b05f2143476542bf81c2121499440cb801e42fc0088fb90b7e09b4803857d057e19ac79381611c46121406542bf8afa431400790bf0bb243242a0816104da401c0088fb90b7e388c23180cb1e4e024cbfa8465108a42e441e94bb01de05a2065c15301c2514c06580272e22478c8ef81a709f23122136c00f045f17bc85f400f80223ee40078f732d8a15f40088fb9001e3dcc29084be801f14842be90c500223ee42df84c9045e054400790070bea318c61f91e5254203cc222400f845e15f486284c90a4200447dc80530b7e1784864889d2196104413684df2bd230247f388d1119604044318827269e29dc175907b042a003c08a426da1961044075857d218a00447dc85bf01863f9caf484e1217210540a8952b026600bc1888bf0845f15f486284c9212a08bca198fe704da046415f8181213d09b62be90c5099214840088fb90b7e401c2fa8c63187e06dcc738848845f14842be85bf104e211c11790070bea318c0db422fa12a08bc765857d218a13242df882f11a65a6c865882b00223ee40a780e304da108c5e9932d041a41ec02695d90a1b1144859426d80223ee42be90c5099216fc41788d311c2018c60484df01863f9c2be90c50b7e1784136422f8afa431426485bf105e234cb4d8827108e23844158857045e018c06a80cf1812401c79384df0bc22f0c86484e1217108be865857d218a02b40088fb90b7e06dc80385e1045e43242b78fe6845f108c0a780eb17a64cb4117907b20a60b04a1481810bcd111626f942c8827088476940a18312067c4b88fe6802300442be80a085cb06347f34273810e08341fe83bf20f109b62b790c883ff05f47b9417ba8ea58da008c5bf0bc217bc2f590c9217e431409f84e302f642cc263840d1b420044b1e417b8bc243242f790bf09c617ac862817b14663dca0bdc1ff078617bc85f85e1219217ac07585bf02aa4f54136817d1bc259347f3817b279610446b28651219509b62f090c90bde42fc271813f0bd64314793817d1fce1504c2c41ff8bc243242f790bf0bd643142df90b9081207fc7b9817d0bc243242f790bf0bd64314090851709c63f9c2a084450abe2d420ffc4e30825028680380a10bb207fc85f8ca1216507fe0509007027643142df85d9217e131c0ff8f2701a206dc42488cd257507fe05085d9217e401cb4f84791fce0b94a298eca8143401c09d804b218a16fc86485f504da09cc79380e103fe42cc01e80a11ee605640c28187065e3b2c10680d5143a5914423840f080e37dc86590b927ae587c2f340a1814204ec5c988251062249c2748237ac8242e20ffc2731e4e144486281ff0a1a08dc7b9451189be13a485c83c32c99143650e8c9c83ff09cc793813b218a05640c2832f1d96035450e81ff217213a475441ff94a6359432881fe84e704ec8628c17108e37dc13996371d9509ce86280d1030a3dccb6584510b3909b67f380f7200e43142ec90c90a8209b47658a1d011e158a136d0c51fce17648648541200e09b42b88499090a2d94057827c84db176486485bf1c46137c6aa8cc3106620ec793883f112605ac2cd8393215209b4139857e82f7431426f90bf098e42cc25f8fb902f643242fa817d08a23f9c76585078a82023cc76417b82f642fa25fce2301f205348f8873b097e4ecc1528604897f47c439f873b029a03e402985f502fa4e5c0c991df054a427c7c58a72889f0f8c0f2859888271324561417b8b4a167c26f85bf218a388c2f090070826018c2088409187e432c85c8fb9078614342838a332586189c2278f731fce1a2407d84bf02f5104e2f09007218a104c76594530a223c9c7b980d12541104e2f08413200d14462df8e23030a514c7f38f2701a24b0c2888fb89943104c64ec4511d95104e86285c702920b9464e8fe685cb43140a485c701aa06dc42382e52166209c422883128663dcc2098fb901ee4b0ca3b84df2172314623893668a234ecc07c814d2d8a14242888ca2808f431476581490b8e03540db884705ca42cc0238fb908274eccb6287630a123142172c40d098e586a023c1491d9603540db8849119a328485c8845103a104c1e1804709be4d9caf1846305c9011e0a48ecb01aa011a085d0c5217e0524864810b1f72138c5198f73030a3b2c64fc0d51d522872085d0c5217e171c7118101193e3dcc0c293b32d8a0534765876309be035408584092172142c651c6f7023d327e0d885f5218a42fc647c5c7191d327606a81b7108e37dcb4f96471e4d207e40f8844991f13245a24c6381aa034476595751e4d314671193b31893) (ReplayFast.packedGroup 6 0x3e00a900700223ee402390bf027e04dc0248f73014243142648115104a20f404c84e52172137c04990c9001e11c42da853f02d2313c04597f91e4d028600a900700223ee402390bf0132139485c8093219211c400a900703323b2c0c18fe7011e00447dc8047217e026427290b909be024c86480491ee604dc09f800f0b6a4d9c29f987902d2598c08a409980923dcc00a9007026e011c85f80111f72003c4939845146620cc86281831bee209c41f819b03323f9c84f8ecb09ba059c84a8377141e33a4793409380923dcc02390bf002a401c0088fb9001e138c4938a3310664314413818303363f9c84f84dd179e4252024c00f002a401c0aa94e8808f0054803815d001e53a200ac0151fce06c40498fad008e02847dc4047808e42fc00a8fe7012606247b9842100923b2c06a83050362003c05c909f0fa2057c40f81b70132432406d84df09d2162c85c9455097d036e0788125308a20cc1be995e8133011c85f8421013102e600a8fe7031e024e02390bf0842431404985c321920266711800f02963c9c02482671d95024e00a8fe7008e42fc21080491d960354182800f1c4606dc0498f7302b2061c5cf80991f7251ec754409982b2579423d935f0625024e02480151fce431402390bf084206c408681af01263ee4034847a81270dbc0248ecb01aa03d418281b7108e209c4228831002a3f9c02390bf001e388470e812101e2588c40f81232b0a2a0c268815f0e9e0a6484a8f510e160eac1ab928106962c8a024c049002a3f9c0c5909f02ee4c645394049802a3f9c024818b218a003c984807880930b9400ac049002a02847dc80f70096011c85f815f01260264182800f0f02432c0ff80b90dc2137c9618125106e26b4829822d01b63c9cc2c86e32b8d028602390bf1c46042a00ac093002a068c2224093808e42fc0078e231d9602840ac82cb1f7202e4049853c8173011c21090be81433b2c02390bf01723ee40508421008e42fc00780930dc1028684a8f731d96026405c8fb92c66205c050883506cd02e67b98161008e42fc0d8800f1c46054c0859095017202640b08047217e109420b90cb2172509c9bc88168217054c3b68779174e1a6c27c871c817314f403481a48143192c40b409381ee011c85f830509be01a4092810b213d005604c804902c2011c85f83050362388c86280151d96069c1658fb901ee023c05888132c9e20f42b38168802b4cac0508f270126016c86280990092058402390bf060a003c03c8a430a7e0d6405c84bb09725c44c7b80331f7206f407b9859173a313c2318843107e589442390b9036e0f9c2b68991002902868628161001e514c219932b00f211e42af409982c2003c06a80d118c63b2c79390c9260e11540504049860a012406a80d11d963c9ca2984510132115423a90b31ee64314af990b88093058402390bf009205640d090c5008e42fc0078b450b864324210853d09ea01a49848a42834301240cf8e23008e42fc02482cb1f7203dc76581a1046e427a165c1592d8a4ecc07c91f123be13e437b410b821620ca11bc9d71026160441e8b4d06ea059a04cc047217e05640b0800f1c461084197814b09a6026486440a1a18a157c1654099a94e2d148b69179169e16245a140499ee603cca3891e5104a207402490c508aa49147654049808e42fc0078e230b861084864814b13aa3c9a023c049008e02640d880a108a20692050c0491fce15bc0238f7301e6158c0508c630a4242ccc3c840d28d2137ca1885111f72022c04984e5046e3c9a024c0491866158c0238f730142318c04c85c70992588c22e40498ac6011c04c81b1035e02842a880471ee6148402485711f721384a3145718132306a22ecc1b1f71012600784df21fe16d47dc847109ca42e2023c0a1008e16647f340478142318c04c8521060a003c0b08049218a011c2e38a1112fa212498488cd1b4e42cc52180bb08ba1c6cb3f8829150218546fd40498132427c18281b1001e01240cf8ecb2b1a179c2b882dd0fa115c6ac6837d15f1012604c81b1033e01243e88ecb0ade02642b882dd1f72179c07b95a915b6205c2918c668093067c765856f01320c140d887d102ae15c47dc80f700920d040b38841108620d440c81232b520bac90d85e68093012484f459983120614023410b9bee20fc085457181f2597a2b7c099173d158e04c844583621f42085c0d51801026605084450216034479380991879042e2b1844502163f9c0d1819d218a3dcc2e391d68ac711140ce8f730992068c86245118142003c0799471104a207441e81690a7e15ba222cecb01aa042c7f3808f0142003c22281a11ee603cc2889471104a20bc40e8831107a234c0b4853f0ac6137c2b7c5b508c611e4a1a8f268ac70284182852d024a30fc7dc45118a4213862269878888b02840d88047034d042e007818f030e43146478f728143028426f90c909c63ee42e285210362138476584451fce43fc7d6810a89c343242e283050142137c27090b90a2206dc423882709c63ee4b628f730a42158c7f39471286661e422d90c48ac70634085451181a212fe5e18f268143148486485c5001e2d4c25f8305036214340508fb90a223f9c0c78c268a23111422a8eca888b0c14b2740a181421112286c83b1062234c4228c050a5d12fe864800f218a042c0b6962f1fcd))) (q (ReplayFast.packedGroup 6 0x2dc45a2872d00f62c8c0598929017102ce5b88b450e5a01ec59180b316da02d405ccb0f2ef22b8205ac39f258d02ce03d8b2316e22d143f48b6f13fa24f447b86b901662daca868ae0816701ec5918b71168a1fa45b789fd126a466c49e88f70f361cb41ba8ae1287608f4964921d10de2c3c31b81cf03ad01ee03d8e3f017202cc3b88b6e80f72dcc03d8b6f186a02d203dc6af00f602e45b880cb296e25f42008692819705dc5af8b73168a1e842b58b7101960e0457040cb82ee1f9c5af40b996e22d14396897d06de0e1457080b916e602d45b7942f127624d443a924d01b603d40bb80cb090e5efa07acae115f2042c4798b6b03aa03d2085caf9039e03d6a229409161d036e3cf856500f205dc731867d158102e605c856500f205dc21b9709280d02e63a88ae1070a2be41b78b71168a1cb43c89337127621d405c8b0f05320ca4a228d8d039e2dacb8e873911e62db45b785fb0e9a505cbbd92471bd212945a9838f16be1ff4bf340b986de2dc45708b45266e24d49268751073650240b0817701962d7c2c197412bf22cd2059c0b516e62dc45a2872d12fa02ccc158935249a02e4a81940f0b06032a05ccb71073a1cb4c158935249a02e45b694ab0b0645f4065c16102ee4f4c5af40b9961e1d34927917d2676160c0bb8af913da2d7a05ac6bb16e22d14396968115c102ce2b2918700f10286300851c8127105c2e9948c811703e409896ab045d012603880531e02028479580491e5e024c05a8f1501163bdc481819d030e0bac782836717f603dcbba408b816a3c540508f2b0166022a05ac0a11e5601b48d980571e6a012479781971d2e060478280531e02064c77b813903363cfc15f85e11e81024e0248f2f016a065c74b80531e02064c77b8139036202e4175809301ae18b44ab40b980ae3cd40248f2f032e3a5c0c08f0500a63c040c98ef70272066c79f82bf1e8201ccada84c91e72177406540b580923cbc0508f2b1e2a02cc045848b1ded02ce78180d9036a003cb60849912f9022e0298f0101e200e409d809305d656d4bb481230572022c41b40938072028479580571e6a015478d80531e0201bc038833f05722a0cc22882b09ca33bc79c87811e850126059837501660e0404980b51e2a01240bf9383135d02ce05a8f150092024c0cc873f02fe02cc9c18a3a81670dcc05a8f150092024c0cc873f139d024e05a8f150092064477b80551e36014c78080931cb63c64038802303cd024e05a8f150092064477b836f01423cac0118c311e324c64161838113f5012605a8f15009205f47828bfb1d2e028479580551e36024c15c82dd01663c62049d82900933a5c1b780a11e56015c79a80551e36014c780806f00463bdc05c8f190092024c92b81eb23563d0c310921b2e9627c41bf8abc8127009403983e31dee014c78082b9150620ac45880551e3602e478c8139016a3c5402b8f3500e2016c30386131e860854310840b195e191c00786d901d1012674b80b51e2a012415c80928093014c78080551e3602e478c804924ad024e02b8f351e66101c0298f0102722a0c412882f1156234c0498f3909ca1334296409380ae3cd40298f01027203c42f794b500ae3cd420380a11e56015478d809331ee3d0c26f862106d902e61298e5a8093014c780802300e2181c024810a816b008c03880b5021602e4799845100aa3c6c05a80531e023a5c1298e5b01e902e602a8f1b041e014c780813b00ae3cd402d840701723a5c7818253116d02e605c8ef7016a60a205cc0531e02015c06d8f34816b015c79a80531e0202d477b80b9024e3c0a06dc45501b5049e22884551e66036e5178f3e81730ae40298f01016a3bdc541882b114a00e409d80a11e56015c79a80551e3600946778f4301723c64a398f3301b6181c04983da81b7008c55a40b98572014c78080b51dee2a0c4158857007204ec02b8f3500aa3c6c02d820f11aa499474b840708a23cca05ac2b901423cac02a8f1b05ba3c6405c80db1d2e094c46a8855102e02d206dc0b900aa3c6c0508f2b05ba3c64107803b0572014c780813b00ae3cd402d819f030a3cfc78284511e66101c546826d1112202c2b38373108205aa05ccd671e0603640cf800f0e7e01b40388449052a180c539408b80a63c0409c80a11e56015c79a80551e36008c6778f4301161e041078f391e3213340ae408b80aa3c6c02b8f3500a63c0409c8cef1e860284795805b24ca102404540a180aa014c7808be901b6049c05c80a11ded02e609b8e97006e036c02b8f35004a059c78a823502f6102c2038f431e6651ccb1d8f190c0e02e20bdc0db00aa014c78d8f01027a026407b83b11e0a061c79741679d2e014c780813d00ae3cd4037819302fa06547978f051e7e0afc7a083af001e178447841378322067409b8f1482bb07ac799413787623cba093c2b9004601c4c148ef70582042e0f38f1881eb60a477b40db80ae3cd40298f0109ca3ce4039806f09be13a44e88f408173015478d81bf00a63c045f480b91dee60a415c95e110a2217430640b985820286a0d81268133084c179899281271334045c7811e71012612982c303b9011e1be837f15d10056026933c802354fc0d2400f802a401c0088fb9008e42fc09f813700923dcc04990c90132139485c80a1218a13240078fe702fe3294765817b1e4d) (q (ReplayFast.packedGroup 6 0x605c54341d9804a45cc3ff98d903b2242a0ddc00b270501de3928a37051226ba005c00b00ee258a005c1bb0016159435a8a4c8377002c0dd825102ee3df2128c0770376002c0ecca25147501de13c8025072606ec0b0806d00ae015403982512502253c03b84a3246a0d5c55c8a97138d01de03b81d884f35a140ecc02502c207641c9805700aa255c02286b70d7e4edc4c341d98726015c4e7938d152e4a04562894f246a0cfa0ddc57b0376002c02b805304f20764b4e8a7883b307642b5831314a90766242805700a65a740b0802514da05dc28c81d884f3121413c817709be058401287c104fa265c14982e514950a4e01292151296251c47b9227052654dc4bc4293804a1b0c336842b09322a2c36f8289137509e6242899709be009428c816106090946a05938d134906ee0dd800a83b3289c10d8a788377177c037806d00e201cc0dd8c7f12f21ef44cb856b12dd002e00581bb12f2002c0ec85d90baa177c2c18161004a01bc036807100e631fc3cf844512ea16944b3854911ba007c9fa8387132d007e02b805314560e3c1ca801f12bd01de262818f00ed07ce243825083b3002c2c18161004a1f04037806d00aa01c403981bb18fe25e413c898724da23bc61a89968377160c0b080250aa205dc4b183930436265c0dd9281129e629451841bba71a255a005c06f00da015c029800b030624240dd85170be611144ba400b804a1f04036805500a201c4005838f06b22242005c161004a1f04037806d00ae0154028805300e201cc0f9897902ee258c2bb829307420bac8ab81d9130e086c8448fcd1e7644ec81c918d0c42265c09d800b128e453486091730dd2502ca48895a8527015c028805322463f2488f8f3109d211944ba917b12cd07ce0b0802503e601ec50c896e83e7015c02981f32d3a25d20f9c0250e8e12bc48e97c50d76259c247898e804b009416e41bdb01e245a012c0250fd61fa40368073094606f43ec8250804b009416e8367269a1264494806d00e20a540f98ac5075e273a0f9c06d00e20a543ac83ab1572285c51b89cb0d5208f4964888d0daa2164c808967140e2a2a0b5c16b03e60dc451d428fa1020bcc869425180aa0144038970b04e907ce1bf816a826f1d5c09b402580da01cc16e879b07ce159401284a30d8e1abc2bb84470b02113423f823912f21d64036807309461a2c147879503e6298c52f8a4514ba4e04360842b0d4a48b20f9c06d00e6128c34586c7264a160c0f982510ea20dec02b80532f261b8c46e924d0a4224fc4748a2b0b9a1e0c4f5800f132e0ecc9f041f3954207cc52742518d8e16d499241f394fe2a546c98b44804b121c02b80511a664c6c36983e70eb21e6c010802508aa06f42238581089a114c2c198f7097a11fc0f9879b0042008c3a88c410e721f741ae82930c360c2c16782b683e763dc039805700aa01c4332848b03e62a7415f9087157107cec7b81f3153229c422e8a9483e725d4028804900ae014c7728037019e58dc40b81f3150e297c475919283e7015c02a80530f1a0944843836d03e61904b53448bb1ee015c02a8aa1157a29e45318523210d0f9e02b805107ce122c98d8d3309224d345508ac514f202bc51a844489230f9c262899689170f9c4cb806d00e6131425143e787ce01ea22ec63906d90f9e1f389750eb201b4039931b199a1d6c25192610b0625e43d08a3500ae01544b3896f130e364c498865b13050f9e26f83e712dd111602b805314f5026609e809887cf148c2b698f722890f6e1618abc875f0a2400743ab801e0a244ab437b8b62259a1b6c05700aa014c89f908709ca09421b3c39d09ce4a7c341435980de01b403880732c3a139c94f86930726258a147c5f90bf62aaa09bc05500a60a3a00fc01f004a17dc09b43578d9e4eda1a5d27b122a354a1a2c99712de4dc44bc433f80d62af2189c05700a65a72182c21b12c50b96be78a4485bb01bc036807100e65872161c75327c50b064d2828913ed0afe53a852314c10a3e19a834484f316e491985b684db1b0c4ae425fa6ca1eaa129c6bd0dbd08de2c3922e846b06acc1b81ae84531d7c367863527d610949198229046a33140a98236846b4fac212923304521d7c3678635046a08de2448088846b13e4971422fa7d648cc1148acf02521242107c279217642f42e18ffe83ff0e44a7a41eb8e5a15b4679893b117e507446281ddaed249020ebc73b209a10ea0dfc029209a22d414741bd80a2015cc7d41a1847a0dec63c8348833b14943fd419b8ea24fac0578788832f15a432e41938e6a5c820bdc6c70d0105ae4fd837513b9059e219872482bb1054a5441378ec6288437340e3835206b407181ba824f0e44594410b90b61eda07ac26f0155036e3f287e081972f7428293a281671b541ce988080f702cc03d8d2716dd01ee059807b1c7e2dca03dc6bb00f62c8c570943b152502ce5b88b450e5a01ec591837501662be414d80cb15c208f43549779161e0e7c06d87c916de1e9ca1d893b10de5dec0ea8b6d12aa2daa06dd7390b062d4cb3a97e904bd032e03d8b2301662be414d8b7106ea2d143968b732f8200fc53396b9161e2d4c3a28b6d25d259e49258b6f16d6295c4dc85832f7e02e60b096b6816701ec5918b71168a1cb40598b732f822b8401f8b0f06ea1aa402292d90d762db49748b6e8167) (ReplayFast.packedGroup 6 0x26f435a85810c6e044412a8d6110d221b419388e710ea20042bd8737149245bc1648d0f181a133426884cf0b9504464de823d06e20a6c25485f90f2a0a0c1438563259613041ea83d310ee21cc0e0886b233620440888cc925920d3c2b8854902c6205c43081f70ff1158e1438283137a1a9c1d4832d2d9e070444683d52cd910c61a08607261e1a942b597850f5a24f4435843118262f64551829b047a363404d843987520952218c56b06825e143d0838d086215f40609114886315ac1a097850c0e4c3c35287ad127622fc3d0838d09521fccb8f82338c0e003c54d927d046608c4830911b0c121354290878a86ef1c7c6a4824528121b2c1cc843902de600c01942f1885e10c43fa42c58ac633520fbc1f7101d070611e83770536075435384a90e66202c3fd881710ba15c4087857504b221a443288e710ea226c8cd82c5069e5b3c0b282f103ee18440e083d30fe907de30f81f68aeb15240584571847a0ddc14d81d50d4e1ccc55491cf02ca02c22a4c377011e10c42a4456f8ace244a2b1cc351385152ec628c148a9312a411e829b15520d3c446888f258a23748b784cf0a9514765a49253161114664ff8af6850b145c1428cf48a2f162403d437b89260dea1c3c3e7010a0e1a28ac72d16391446c80807a89ef15a43d144e7a4964c32271d7932b62094a18dd4930efa0c6a188c2a50e765b143f78311205513863b186f689bb231466344d18b7e3364680858519d912fe0a794e889470e141a2449b873e1f22248c06b0ea6194c39d8c930f0a13eca53919f067a46a21a5c6bb0695079632f81e528f9122e35c88fb0c4511de36a839f2db111b637e86f906e653f2117c3fb0b4a11b4117851688db1694114c3fb04510d9e0a9836688d7073c54f445fae2211ec25d984e88bb01a4097c153025d111e14e8348888b0a2412941d781fe5e32005c00b03ad06fe00581be8803002c4d140178016005a1f8c00b07e10f9e0058c9a8647002c19143db8016336a126c00b04990ebe005846a8757002c404438780161eba1bdc00b116902de00580b686db002c390436180160d820d9c00b0365092e005824a86cf002c6fe435d80162a121acc00b0d290d5e00586f2868b002c8c3433f80164572189c00b183d0c16005915a85cb002c30542dd80163ab2167c00b21c10b0e00590dc8583002c84142bf80161d0204bc00b012d0aee005849a8527002c2d44279801641b2128c00b121d07ce005840083d7002c37641d980161c120ddc00b205105ae0059022826f002c6ef40b980163eaa044c00b1ec501de0058f6080e7002c73940718016399a037c00b19e1015e005892080ab002c72e4033801600ca029c00b011101460288e3f162d01463d086d310b201ec3a8805500a66204992805100da015c585406d801648cc9f583fb04de08143bd8515096e398202bc85900f6014c35086d30f420154c40839d160a641449a919b06ea0e3c02b8585161a01b405c834c80af216403d80530da61e8402a9881073a2c141c7805700db08f456a40578d42641449a919b06ea0d246d6870303d62c2202ac5af161a16c45858b1710b201ec0298ad507020a244858935249a244c339822280a715b458440518da662041ce8b0506ea2b541448b130d72088a024c6c708fd009635d90ec80471a7cc2d40218b12007e3e985c88017008c4ba805500420094036800b0b0617642ea85a50b3e25bc4bc8967132e10acc58856b1d0e007a005c051004201b402480230b7e002c02b80530a2e17bc2f2951112de25e44cb856b1fde40f49fe8fce80db17b42ef8ace80ab15ec0104023804a008c90a89470ffe008402a85df0baa118c26f800b0f8216f40369321132d01b64b7872d26f6255a02ac02500461d1c010800b0af65adc1a2402392ce1214010c1370b0204dc61a8023004200943e083a08047002c09b918f12c6015409b800b0042008c03789b3004a5a1403789bf134a1f3c1b8926b00da26ec8bc89b680df00943e092c906e6609c94086b70d7e253c94385830aea4c34523898680ab04dc005918f0042009450184c5142e2a5c4d44023804a0e3c1ca8393231e280a010c07b001604dc03794e9037600940ec87450d7e00844b789790ace16240b585210a462b3c4ba4021826e160401281bb0b0649b44a39173026e002c03794e903b21f042db87370b7211dc23686bf0f32015c02a8021004601c40399685023e06a40d3836f08a2115c2bf848703e613dc11c838f08be01a44ef832700ed076601286bf0f321f0403780550042014c2bc9685023e06a40d3836f08ae1124b5b8ac12712160c23b84870e4e1c6c2fb926d0afe0c841c7894704720c9c8b9807785760b049568076837706ec4c3416ba3021f1a036c06d00e6349c2514137932e05ac0128057026e1cbc1bf895f0e920e54b5d898f00d6261c35f97bb12ad04de09b895a82d705ac005940912c505ae0dd8137068205ac012895b0e5e0a6c4c38745306106ee036805700aa01ccb58806b0d9e128a09bc13703761b2c03680730dae128a0ddc1d9037600943e0805500a22ac20ecc1bb004a076451d89cf14360dccc1386bf07b507660dd8025058609440ec8a03135225fc5094251945a26fc4bf8a9883b31a6411c81bb00160094128894722e607644d7837523f509461ca874906be48d43e585650ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x16c80d8e4f028e0504869808b1f110046008805b01b200145d840118022046406c8463000a446428185e522121194797945311fa06b208cc0d900b600145d8801100b6036423d8118829f016c0d440d981b2004402d901b000a446403d85c30b8a4454887845508f6069206cc05b2036001488c80d9221e05162e2807a81b3118c00291191c9e140c88484651e5e108426940d19c9e036406a80d1213e3b6c1348f2e8023016c80d80052232393c00885c50596443a008ce4f2d8a118c0029119028a3cbc23291090a1600420a2c05b28a623f40d5857d00f5030eb1b8f2e80b712fc06184df1212443c0a785eb222a05b47f5817d1f1205fc01c814509923b6c2f591150b7e0aec2428495041a59a402d8f2f2c6e033c40b8a05063244042088409065a0f8c88d91090ca20ffa0b6c0052232242488780c30bd644541098f8902c205b42a0814f1c9e0aec24a91f11686131c00893b322020f1c198844e8433064476d421382c205b410940c39212443c002911901863faca9596c5020a3e2425f85eb222a1574109c4c9262d0046b6284452765001600285e1097d001610c901b0022084c88785c7222a0014b62849e8433406c0088213221e171c88a85bf000a490c2a889290b6d084e00885bf000a054cb038a152bce24a49c485b6811b105c3c0876d10fe0c3438e83cb2c110046002901b011a442400890ff1fd608641098f2f13d205047c482832621086680d8005002243fc7f5808d2212443c0a487170902514c5044011811a44240028bc3011a442410c910f062a406c002844900b65b140084219a036434c0a3808d22120014b038feb0e2e084e20b95e3005e57b20a6c3b5001d0236b0180052d8a443c204901b0292013c00284491f12004487f8feb01e606dc423882723ca50ccbde911508b60692008cf89221e0044bde808d017f434c10c83fa811b443c7c4803920360524b224011a03600e486983b5213e052495390d3042642041308a6e800b406c22484df09fe143c8879109029210240a68f890022434c0468edb017e0014195911487f70fec830432b9f12443c204832b089a5ef2195c149116614aa05fd10f2036393c2e391150fa20294797844d2c6e4404bde881711460caa008c011011b05347c484ff221e143c88484092036137c22492a108aa4452008cedb1c9e1ca40088151029a3e2401c84ff221e143c88484092036052422490df26a25a7c87d830d1e5e420404680bf075a208484f80150376446a224c0d501a23b6caba8f2e829b053407c85091c9e04b4222c4e123e10c56196946c84c74404315804b22364404272813f08160c54222909f081600dc23786210c7a4204a028263019e3cba222c40b006e035c10f940484d3112422b82688863406c86981470072201c41387fb1062054c7e380f115063f1c80d90d3028e0ca409143fba1a6084c11090812682446a04cc13d0096086401d81cf0bba05f40c88feb1db603dc1ea8099100e42046fb822520ed0f5672780cf02963cba1e1c4df223205f47f58195032203dc88a8edb0a82023cafe4383898e0d0e0ca9114865b1024206910907864402195c3c1080e0f5a037c22b00dd0c2621085ef18c90a563aa853c823317940d440058072132460492bf1196233c002882724ca0cac08c42878842520a112c22500dd0a0e184830d292a47c212ace930529029623c84530149000e19a80028477198437b83a0846712cca8c87290a3507de36b847e83df19ec55f41c18d66059a088c4bb0065025600e8499003a121c59f81c1169e0074088853f178a025491b41c19a4e0072088c5650ad6159c2628d10821f2c0c0ea8aea812b237449f854b012a0dfc1a140959c7a2e1200ec01d186a00743cc8b030222181c5a7930f190e2ea408782390af631ecb8a8b2714a2314c04a979e821f07541be8a9f10d2239c43a928327d2511464140958d3e23dc222401d960604445a781ef190e0254644856b0d3e12a43ca8ba932824ebc4c5887b127618dc31c842b164e314ca4993eb184600746344095991215ac643869f148228f42548607261e17e43ca8ba9328207549d7898b1a9a24ec49a86370c720f4c43a8b270ea61b44a49862f1846238c00e82c918d2043c1fd8c530382025411d84c283df2e140f78b03169e08cc0b0825517b207dc5d6425582c215ac3528383275e21ec49e867b085621ac97d8289194d08ce5818b4f170a2bac303930f0ad60dfc0ea86a50f5a24ec43a9409288a2c620fbc56b2e82237449f949683df2e140f78b03169e12a4303930f0f2a15ac57593af131624f449d8637258a07dc9419417188d07de58c8b7f003a4fac5ae41ef82ce1a745818607169e4c3ca04966b02c20dbc0f7856b0f5a21ec49e867b10d62bacb35836f1706075454f41ef930a2c0c3038d1f17b65c5c9f488e71232347c4c28d1d0d725c5c90e8bda83831e54215890c82232d3c088971f16062bac1b8829b169e044434f83410952181c98781d515662ab44de8d61100a21a443686430c72191419688e7117e21d440091d122de0b2426784cd03ee07bc06681c1154a287c6a585ca83ef15f4060906e83df181c0f78233230a1fca0f7c38d0b0207bc0fb8007294d07de85d927d20d107be0f78295209d04462188607261e14fc6098bd91546347c5658ac705360dc4353823d155a) (q (ReplayFast.packedGroup 6 0x16e02d8009000a3f1c02f910f134e51dc646806f98a2442202fc5ef1841017600481911db6023c0ca9115007a00147e380f700b6017c409883d02d2150488c805d001217840c88edb032a4454075805b02aa00147e3804b027e51dc20684c722121054238805307aa09ca02fc05b000a3f1c058963700be035c7978123213e01bc887947717864422037c009000a3f1c2108017044a0a3a01ec05b001200f402ec309221d00f60048343106620fc0028fc7027e0174797806f2202103441d88d3098e00f420a910909ca14b201ec833107e00147e3813f00ba3cbc0379101081a131c046803d106e002407581550096014c045820d24c9023600480051f8e16fc2f093cb2231022e41f8009043200147e380f7011e0f540b48541223101be0028fc701ee0024727841b03223b6c047844d222a05a42a091190bc2052a02ec0093092033c10c405b801205f402e910100b6443c20680051f8e3fac0379119011a022c9e5408d80b6443c0379119001217041a1406f801217840028fc71fd603dc02d84df001201bc88481911db6023c88780051f8e269c4198df7082a0f54058408b80b6443c02e910107060022037cfeb00ba440402d910f00120e0c002805b00ba44041e08fc701ee443c26f89a72b0626d202dc535001205f47f5805d220200f426f80051f8e012c7278195222a064476d808b22321774388805b07aa434c04c9633027a418440b880b00de0874007408b811e03dc2a095fc80bb002402e85ef1c9e002402e841d032a44540be8155000a3f1c4f2829526120f0c0c884f5011600bc1e2971b0ac21cec16b87bf06ba179c5d9408b883a5c9c3d287391f620944b54405d80120864002805d2232443c26f80091f8e05f47f585070685017600485e100ba3b6c88784df0012022420d80051f8e393c07b89a7106637dc0a580c2811305f47f5405d8322002202dc40d080e443c27d9108802331448804009801200147e3901b02760044887805b1fd601742df80d1258606dc26f84e5109244242be88cd222a31446d3910080bb406c004801100b63fac02e9115033e3b6c88780051f8e393c04484df09ca44244998471082a1d4c1fe802f07960b7c869878b076a27ac84f4089800a3a847e3405d800a3f1c887813b0b8e2d14263910100ba14346aa405da21e00147e384df09ca0374884405b8022443c80d805b031244542e3807a80b7406c2df8009000a3f1cb4f8f2f030a205476d4011801217640ac80091c9e108429e829509ea004431882de802305640088421052a016c11a873b06b21f4202dc00902b2108429e930909ea44540c28a4280230564143901b000a3f1c0c480108013406c0028fc7223200242df85c30b8a445488784210312056429e80119fd6137c6aa819f106637fc76d400d87b61d54386851f0f6a12d40df80888013406c06880051f8e04ec0db8845108e20c46fb800d2bd60024091400d801a004426f9119000a3f1c274910900b6406c09d80d1036e212c025805d2c8a00147e3804b1c9e005488d8221135a434c8308631295d016e0ac803d00b501760ac80152236103c02dca892201005617580051f8e1e048e3828e802300147e3901b027603440db88471bee211441892c32b0a00267f58009030a02c476d400d800a3234887901b223200147e3813b0a1a35547f58189030a445464f8eda800b003402d8005176200540088b44809b034480d400d801a4e8c00a8011009a14e45a2404d802a003402d901b1c9e0174186878100e21de419a90812236033404691f1009a08548848f89081600e44e9405d8eae0054008800d00b6406c86983b5213e017439d91f11f1203448f280f308f63faa02ec15306b10056006805b2036001400a91188023003402d901b000a446400880158b86171488a910f02a60a1a008c00d0022443c0a98c430022443c0808011221e016c80d80d1002a017495791f11f1205040db8847104e52ec02d901b1f1205049578757082e0034727802f01de040c082960902263104065808a80bb054c006805b2036393c98890450262337c02e8f891fd600bc0138103020a16cc36787531952552c62094c30016022e8f392fe802b442402d901b01a2004488785e50202446c20580150282022c7c492af23e104060a9805b028e406a00ac011221e003402d901b036e212400a9311208a053a00ac15300b6406c0a3911b255e47c47c4803926f20054869830d21010046290800d002203e67c480edaf7a1324226911481bb4d9c8af916528ba55146544011a6224f748f8400d9c9e03b400691090a26142c00880dd2f7a47c407c873b05be1e1a06ec0052232016c80d80ed221e171408c8b4480230034884850b0a26001402d80ed1c9e114422681ab035e040416f80dc801b016c80d80ed221e052400291190b8a137c00884090a5e232446588ab1bee0be41f59101001a406c228904b1db5051e3c081bb220903b602d901b000a44640a385c3222a393c16580ed2bca127a076ce4f09f2054c02d901b0842032c86982cb0a0a140c88484e1029a1dd488d83b5213e0d9c0768d592a8208ac84092ff0c422bf20a6c15300b6406c1ac814c81971de438e80ca828f01ec08cc05b000a2ec426f85032212016c80d8e4f05963e240a085e501a216fc00881b7035e211445582f901b31144880408b82a6) (ReplayFast.packedGroup 6 0x8f414d87b106fa08cc35c8191111a2264956834f071e0584ae083e105721cdc1ef86b50af61e643ab8159041a03cca26855b0066114402a83c9179908363ab83e1064e1df40388617041a02ecbd041598d6a1cdc3cc815884670ae44aa8b7e82b31d5c24486d700e20562118c73705723c3498e41ff865207fa112d2c52eee4fa20e3c7550e6e1e64327821d240a128427d81c71862321210ec64f0c6658049024219872e5af48ba8906842b1e4c8b0939b1021084e61a8c60841b0df414483bc83ef52945a541df8c6e0d2a060c0c10fd62d3a0dfc6bb129606ee47b9208836f60f4a82820507f106b625488d683330e4c41c40a1854a1d848ab8209014207d20caca9717c90646351836f14b505e63f28bfe82ab0554695902709923d620b6cb67114e2e120b4c38f0495057e1c08caa82b303cc2ad8723048e00ca0abc3f50065055669584c7099e3d6a0a9cce302a644bc2678f9282a713242638f8c829f1af4904414d8daa480a0a5c73b05a9051e0c1905a82831cec166843a827b195c04280810da232f419183f3040a00ca09ac6d52b8104ce1298bd730b903ee07d82de82631c04188412d843e00dc06b836510e104962218032807304e401c411784ca5bca076d3070d25022e9e091bc80ff05f46a8822d205500360068017867a0474692400d86da0914331800d06761e2c3f484991a4a021c03f808b054e47841b58e5301d90036153800d205646f40af8017045a0cbc9fb87810efe64344f79846801b056421082a70e761e7c1658245269205cc08b86590a02127400641178842126429e4115846222ea01cc04b007230ea082c7510fd244e204bc0970b9d040649d894926ed03e645e88bf22c224ec9bb40f3855e601a077c15b243503b60c48173080202da06ec0f10c9103660ab8f7880931e6c02440d5b1e62e0a069c16b0cc10346013802d0ec60f62067c311026903365758adf0b262b72065c43303ed02c6c6080b104b1030e1cb829d0e9249c205fc7492416252c47b86de81530e343878004800f001c12d409b853a026a052c79d0465028e39d838681331d24bf6408d89ce2f12045c031037d02261ba98b880c71d24031406f8452545a033c30f060d018e1cb82fa80c31ecc12e405f8e4e05e202ec79f0151016e0b98032809b02545bc403d825a04cc25b81030e3100562c48c4a80231d5403487868013069c16d81aa800b00440268011019a005488780051f8e016c64684e52212002479795df2c9600f2004c015221e00147e3805b09ca442464684df0022018c03080091f1204e406780d31db6427c2f08c5108e234144998199220227ac36c861d222a2e4c416911a807b00440048e4f1db606b406b80a5213d00460088015221e00147e380091f12017c02e8f2f0022005488780051f8e00247c480f100de019c80d85c72d8e445441284550079019e00885bf00ce01bc0449109082a005488780051f8e00247c480f10272012c72780eb1a0a016c26f852526ce0ff4499847d22020efc362827320f20f5c02988a902b620bc869811704420ae497f88852235022600a910f000a3f1c272805b80b601be00a910f001203e2033c05d1e5e005488780051f8e00247c4846300ce01bc88484e503bd01be0088015221e00147e380091f1211c402fd119191a170402f40678022005488780091f1200140338fc680bb0054887801100ba446407085c5203600146468fc700123e2407881390072012c4d38833106e209c044926500de5ef408a406f883601ba044c015221e00147e380091f1203c409c85270229019e292852728c50176008805d00ce4422037c20d017e056c0294067802a443c0028fc70b7e0024727847928a6052c76d841b08465ef4131405fa22a1134bde946280bb00442df8e4f082a052a008c015221e00247c4801101da016e0028fc70012518c7c44011802a443c0028fc700123e2407881390096137c64684e52212016c08a882b00ba5764008405d800a3f1c0048f8901e204e402d8115105e234c00a910f00ce14c202dc015221e00147e384e52212137c00480dd2f79005600a805b203603442df80051f8e00247c480f1027206dc4228831124e17642f284df22324454274969522124404242936680b717bc00a403d81463b6a00ac009002a00f402d81b1093d016e484901a807b005400489090351005601e8183007a05fc76d9319002a137c0028fc700123e240788139222a04944198df72c6e3cbcb4f953300f100f600a84df00123e240028fc72036518c01e8edb031a114488a84cf220100f60028fc700123e240788139024a20c44228837115e20cc6fb96371e5e5a7c0709119143a445422691012652118c23a82f92211005600a803d01d6371a01ec4210a7a1b8401e911b06ae1f4201ed0d3203603440048f89000a3f1c025822100ba10c4880840b00dd005601e818d1db644640c1805b22121134880818d1db6406c06a842100123e240028fc71c9e0a1ca5386e100ba446c00a853b2ed210cc23982b9110e4bfa02ed0d300123e240028fc70096103c110843080b7406c06a80051f8e10840048f8901e204e401c84e92b0a20dc37090d30fa2104c1ab911a807b4464184911500123e240028fc7203606bc2e1803d01a2588a01ec0091f12133c06c4009801202240028fc701ee00f402d805d2201))) (q (ReplayFast.packedGroup 6 0x465494a8be7170e2f841b786bb3116159c4a581ef26b9007eb4280150e7a020c1c9801f095e46541b780411336079a020c73d232a0dbc94a83df0e8e16341c987cb128e45cc3e084df0f320104c7492ad0472349c10583e104c607d45d586d7155d01065c58d27152e2fd200fc0db1686020cb4280db133601046938bfc802b30d400f80830e8e1634027801531161f2c9368b270d5a0d4200ad685129623dc39b8b8717ca16048ca84c517ce543400a404f8e6e007c04187470b1a1e641c987cb129625244a3894f117223dc46291731006050c25786b50b025a148ca84c506de2fb413980b1009e49d49649751047219d433d89a1172202fc146812301962e22091c46908ce04ccb2d404f809e1aec57f40b195c60654605404f87261d1c2c687cb128e45cc91384af0cf21e4c4a4894b11ee08944928265069a09cc3838543085e10ac0b282a10546079c462894f10062fb4027894d100221ac96280b113f2268417887f7113e22b4419812324c613cc29289b529be0fb2058c42f095e013c4f98b9105e21fdcb598813106602c409181d3033a498a139d0d730962e42132c67b068d08962368ad283cf1d1c2c687cb128e45cc9138949118a22fc2b7867b0ce6544c26c41438e6e089402080db2d0a2ff2020c7470b1a0e4c3e5894b11ee036c4fc96851719007e04187470b1a1e4c06d801f00820dc414d83930dfe1f2c4a3917331d22b8c4b284af1685010604181e70b02007c61a84af098a09940a182730082252c47b828321ae482401186db14ca2e5a141c4c518b909ce26286bb18b90996571825118f9007e3a3858d0a46129c4cd81e70ace007a0f3c5810d6a036c61a84c514922e846368c6f037b5c5400ac015164d020e2bd8737168a5a1471f808303ce06f4112c7ed252906f60de857b0e6e036c8ca8c3506de32ec63a8c6b174631dc139971530362c9c112894a83cf036c2bd8cf9012a341a041ce3f2d0a15ec5a287371a4e4d340de9195186a0f7c0418c7b12aa0992041c36f0af62d1426f80db0f3232ec6358ba318ee09ccc0d82890d461aec3ab8083129623dc3b5936903ce4a4421d41bd8af6301c61a81bc84cb0dc439a84df0af6036cc128797053632ec5e88d0b047a17ec3a5884d1a1e1a8c13242738af631ec5d18be318ee5b6c60e420b81b6082c3b2933084cb15ec5e8828910d623dc54f98830c6e193c13286dc84bb1d3c125c7332a59013e027804b09e5080e2db903e83eb0e4c2c687471222251c8b9894911424ab444d867b15c653e44aa8bb4837b2f8c5c78a971805020e3ab80870106197c19b8789181a14f206dd51d01b5042e11e83730f2e1af414492090d46245c48f917310ce1c1c401938d06925c0c214842d07760a8c15093e713ad036e0fa838b0af21a1406d824b098a042c0de81c796362cec54b8ad8837b15ec03d824b01b61a140fa838b02160dbc2c79249128e45cc0de8ae716522bfc14d94ec837b036c125868503ea0e2c085857b00f6163c924894b11ee60d41b7920915ae2b4c14d87cd04ba0584a68410b967e2bac5968b8316061af40de920881b715ec06d824b021616ec34282030e6e153414b8799071e57043b1827303ea0dbc2bc9673098a05840e3839317062cfc57586bd047a436c90441c78af601ec2dd8583165a2ca456b82890d4600943a28b27038e0052085c38f0e6e1f943a885790215080e06d824b0af616ec38095c083eb1cdcbeb40db83ea0e3c125868501b657042bc8279149200a410182430cfe5c1a06dc38f01b5049e0938b1483eb1e64125838f0e6e15ec06d83892b821d5c139807b05060e4c58d858f2fd61c9c25981f5156e2c7c0f88625164d0a0e2bd807b0e6e1e641c780db071257043ab824b04e62d3cbf58b3f0e4e12cc0fa8ab716ba07c45bf858b0a4627248ff42738d321a34221844130060c1464c84bb087509a6ae094db2b7d092e2bc824a84b72034815424b84b61a14125968515dd096eb42825b04962b4a12dc25b098a092c1348a972d0a2c0a134c24b22f60dcc2bd8aff17060354514838b0432280458a424b8af6092c342857922f6131412d8b29170603545ac8ae706a22832131cbd9178249ac5db424b8af2096c21e857922f6092c36b826284cb1ae4685426384c60a6c1b887970af22bac5ae8289047a07fc58c8b4f04ca5b3c1a7838f02c2158417281f50d6208245bc971516fd099657582b9111a222c435819325f62dfc9728b7884c72a5c12ec39306e22b749358ada84b71f943ed424b84961a1471f8b2c849715e48bd857b049601ec35182890d0a2c7c2c687470049092e3428ad6846b4634c528b7a8467278c61c40918eae1e7439d8701174e536a00ac389046a0054119404385121a8c35d823d03f60d2c44a944f2a265b740488645076e206c1dd401586de15ec35d8737002a010c11e95132dba0e2c5764043960a5b6c1c58aee802b0a2435194930c6e0d2c02191d5123224543a388e722c22c7c9f498a52496163c00a4235871208cc14486a30f820e4c1c595c115de524c31b804311ea4fa200ac7c1046a31345ef8701002908d6348808c8467092c11a966b0465094639b9195046b08d41b782890d762ebc3968b4684972c440df96fa846b2ddc1c48ae304672a5c592420d841a30d4640420d868206461188e3f02b238fc5bc41598512) (q (ReplayFast.packedGroup 6 0x29ca083c0152e65040e00a8bb281ff005497c40fd802a4c02077c015132903ae00a899081cf00543f940e3802a2d6a070c0151679037600a8b1681b300545b340b7802a2d32052c0151655027e00a8b7c810f00541c64081802a2c02038c01515d1019e00a8b7680bb035c95c4057802a2c745958b29163624dc58f402b802a015c1c6879d0ee600ac43c815109660172015c17700ae1dfc3be9409048a333c29480670fd249446899407073a1b542d7807104f609dc6178227039200ac1fe8cbc80e3005462c4067802a019c3f985df2f91019e122885e80af029402b87eb0aee019c03891b304f25bb46674071802a15dc03396e10ee61da43ce81d700ae1fac052809f0e1e1dfc3be878f168a2a9cb5497390a51019e3b980570f3a16bc3ec85770ed2075c3f5806701c605d42ab8559101a01c40ad966911e246cc8028cce80e306bca5483cf060a14a202bc0150ee61da43ce81d700ce2f543f980570352178cb734057802a019c3f980a50f3a1dcc02b8081010e14a403885570b424ca4406830b06062242038d6ed0581015e00a80670fe6029404f870f0ee61df405b85e3028e05fc0dc80572d5201c430c95c107422efa05bc01501b2019c5ea81af002a019c5ea80a5013e1c3c3ce87690ee61dfc3be8185016e203436484b90aae21e4b548aa701ce01c4ae083a121e643e47c090f71f7a104406e40b7802a019c3f98727251e005403385df0fe502961169369002a1dfc033822d014a1fcc5ea80b70f3a20342ab87690ee618eca57877d013e1c3c36484b910f2311407083390575038629495c10742582487990f51f02132407040a58ed21e743b980b70c76027c05285550aa22034b9c9614814b02dc3ce822d01d6155c05240eb802a1dfc04f870f0fd603ac3c7807a81d75ce407740b780ce1da43b980b701d603fc07e85a301c706a40ad80e281ff1e7407f94ae81fb00543f985e3035103ae05b96e681c300544a28325058e32c45f78c55259a30b205bc015045a019c3ce8bd5016e4da4406855329de1f5c44340b7845a1e742a780a5a6d2203204fc345002a019c5ea817722f9019e00a86eb086e019c349870e80cf1fc43bf809f0fd22f3c05b80670f3a1bac372843708fe0294ae083a121e6404c070880d0a9e051487b40e18396115407040a58dd610dc349409f80ce1bac3ce86e5086e11fc3f887e90a7e1da43b9877f09be153405281cb021203ac04f964101fa0d8ca6840fdab820adc1d08f2d21e603f4083810317923fa4c2c8fbc81d72f3c0754109802a12cc9c7870e81d7072c259938f01c30adc07e81070349019e08486f50ee601c407080670a9a0c0c180827480cf042403880eb01c2039c19c86e50dea1fc43f4879d0ee61dfc05b81250616019c13a412589761554c3b41098fe21fa400a84970fe503ee15293e52d8a5d1a06dc3cd0976049205fc2af2ab902c600a8b80815313fc09740a38eb61fac2d387de812b1facb784083835606bc08480fa809f00540544043802a2d9c5b48b2101862c32020c5ff2e21009600a8b84803f1eec7e69141025a3cea00ec75500d2028a00ace3f003e007400a8adc803f007456d801d01b62b7c00f801d0af601ec25485170e6e5a1461a919515a62b5c1b787350caa0a6cc6a8ad5139a5e4c572924b15b1007e575801dad0a007400f8e3f04260d043d082c517f21cf4693823119a605648ca401f803a009400f96850082036c5a1839300864a044a78c290aca13145a54043b1d2349c5fa4041986a349c62e4025803a15ec5a2801d004a30d458e4025804a0dcc1c9804304a1009611e86bb06e649ec1a588650c6e010200fc01d0af62d1200ed34d0af601ec61a96850fda1f9406d801d004a2ffc00f80b0804b036c5908a9716c9007639b9195186a5a143f687e5003a159c3f6802515fe18fc59440258b121a8c54b828915de138c58d8025037a0942012c6a3265e2c9c3a28024803b1cdc8ca8c352d0a00745818b2d03222e0a00fc04f003d01062359204802b349c39b8083002a02fc71f8133057201042578795186a46541b78143012a05e20cac5f904b905e61068ae282872f646438d17053608f44de85f90e6618dcbab8c472926346c3a59743102221a4445887325f65b3c1d484c082670ae402084af0f2a137c39e96b5186a0f7c1f091950266082c0bc83d119a6321c68d85670e6a62a414d814282f3137c15c820b07a205e41098159177505e62c285230ace1cd4c5488bf11da17220a1d7611179048e23593da817f160409193572d0a1cf41ef801509be38fc1f081331822082c5fc83d1017d04ce997875307fa087205fc58102464d5c0418523002a010451c968517d6159c5ca823d017e1ddc1b784af0b0a1d2c35c8abf111a230446392c91a2a135a091d685002a048c71f8c0e82475a1400a80411c7e0252065c8f70ccd02feb428581002a38fc2628c128083036c0209685016238fc5ff40b18b02036c61a934d098a1f946808bcb19f631ccb8a96dd137a33fcbbb82328083007c020804f86821cf430380db232a4a543f28bcb0fda064468040418e7a036cb4281792529007e39e80db0b024a5451c87e518e5005604180db002a5a1400f80410b0228e459040418e7a137c0208581252a28e410583d1163a12bc3a3858d0ace1cd49b988bd31510106693873d186a) (ReplayFast.packedGroup 6 0x1a6c0b682a702d60dfc1c08001030a0394692919704b61df43bf81cf12d600dc1d98f6f1f6a430c85d8a8301e21044960882f215a234c75e84df0a5d00de1bf8fa720023d7481d9033150603c410f8411258220ac01c81db11624d52000c79f0e760dbc00b869b2e1607b403f83b31f4e3acc852804b006e1df43bf801f207640cc7fa8ff3082204fc403805d236e000203fc1ed074e3b248008fb5076204ec84788150efa1dfc00f8f23218642ec827826f0822222483a405386de04240bc800d02ea0dfc1c080530afa056c81e833b0766003c08b80e502b1014e1b7800d002e0a9c39d879f03720914b3593490d3605cc0b7818302fa05fc03f8fcf1f2e09547758053009604e40078405027a035c9a193c50422422a0c5d0a507625cba0bcc37f13e905d60b5837f070205d45c6856b171505d60ba836f02120e040b580cda70605cc00b82a702f22714171817d057607841158401019a22020bac10906de005c0ba81791a4905d6084836f002e05d40bcc33b057505d6084836f270605f400b82a705c60aec11585df0fa105b60b796de82d704241b781ea82bb0de4c4d415b910640f20accf3f17363baa098c79d066604c20aac7a90f561be49ba40938fb21a1c04987272775024e34387d50fb21d443308459031e05cc08893bd2a7a046c0498ccf2bbe0c5a049d3bd0e2a063ca9e815522a6024c3c494870c5209fa0aac18f2a7a4ef490189772bbe18a403e80932f0500ae0159276810b021403e853707e1054e2b593e0810745dc49e893b126a21ac43a919b01065b3a0a8c1d511ce21d49f4916f09820b24110840f247d05262d79439313905063e480568267489c3ff84f682572c540588b4b16b2049c83140578ece01ecc408583026605042bb81332dae1d9c03d81492a3e0024057815100ae03845988b2f0f22148c3a784a70e5a15b4c4d90e7224239d449a82ed1021015eb6b988102660524004876700f6547c0a8805700e2053c48b9173259204aa02bd51f0b061d9c03d86a102a625a44b681f704a6245c3ff949715e64f3402b839102162b6a0a9c6a10ada626c49e893f11ee200412985cd050206c42ed415196122c1c585893701b9052609998810b061d9c0a4414b81d603bc0858070829301ec0a0c14101c202dc06c80710d460a242714141824a05045978b3315b2626c49a924d22ce19cc0af41418d42049435e815f15be35bc56d4133b102160c58a80b116762d2c0998b6513c22b9a099c0b10ece01ec5a5856d2a3e2d644a8812b80ae05ac9c7411f834e06ac0a5811e82371c9c15a843500650446a0497392d3e25ec0fe86d52e164c0a07ed1f100065b12062c7510fd648c205dd243280d027647b86732411026e354872d04b26304308808f2c660f4c9f3408b8e72196c4ef4083847a1aa41bf84391abd00be9868202804f00bc013812b063d017e158807a80ab1cec1f3935b0f0d00f629186e2806308f41b9834e805b1c9c25e968d237900ae2eb802d01ce002401585b8805b175c5e787730fb21e6c19d80090ed21df40168031070a1c9c8f093ab2a7a04dc343863b03123af404540318fd21dcc19a877d0efe1da400485d70fb21f540168031064e160c1b782d901fa12942b2807b28fe015486b803d2c62014402f8083053a026c05b807101c6019c964874f18e1026e14e81a115b6254456e4083814a2b5c62d924680bf020c1c880a5163a2c7c5d285230e9e230c27782f50cd100f602a805f007a020c04d8b1b07222c1a04dc11b09c602da02fc1f705123a8c038403d876e226444b88f70ffe094c62f80e08063129419e8335007a1e6c2c1833b0aca0c9c03d80310212015402f80a500e2037411e828907225cfa02fc05502121a8462f893d126a250447b924d1006017c61b828901065dc42a24083961a0e44590405f876e0ee47de90f31fd207dc146828b0512052402580f70a4e148c4a9933280ab2c545a580b116522b9c093872d013500c639394570d2e06248de86b303d100b63b983350faa1f643f4879b0bae0cec00487690cc220340a082d1005a00c40d284530d2d00c6072844b013a02ec22d81b300be4cfa016c2a905560152004c577001100ae246837a801300ac1d5877f02a200ac073879d067a0cd43b9876900621a6c689833b0efa00243ec87d50b5e020c0729453267e057465e40098f3a0cf419a869b1a260cec13c94b900121b4c12180290afe007a014c243087a1e74b9e81cd018a105498a401f85b260ea004c33d067609e4a5c8111003e23f4004401f84f200b4014879d00f603a43c7948105b60b6410782bf03ee1b541218a5902aa054c099801f0f7617141338f368267171c09985c314f9044613c802d00525b8407294532dce062c0c291bd23820714a42400b8f3a0444005415180560cec19e82ba81d3128c08440838f3a5e0404182db0282155c0d34031886e2f3c015815102b2056c19e833b297200c4014802d0fe2178c0dc855f030205f46a891c1038a03a4b89415b82a20564015833d067652e419a84a307421fac3ec824311e2283c2af9485038635420acc769005600c43ce8029001615542a796b682a315dc5e785e304f1051e3968c8a828b1e449da4015802a05b20a1c015322504ce00a8bf2808f0054023412f802a290a096c0150e1d01e600a8078824b00541ad4109802a)))) (q (q (ReplayFast.packedGroup 6 0x18740038b2f011a054c49e8935249a50240b08c2b09322cec04e801a808b010c02286bf0e8a00042b58b1d00361aa40258b2f0b2a54bc39793cf15e5011635f8393008a006a02cc043000e017402c8b4700fe031a02cc05d07260004534805880bb012c02e8b1a80b3012c0008959127a4b1439586a500860bac0038b2f167201742b58b1b049e05940b182092926455c31b8d9d0c1e0f4c02c857d1c0641fc043873b054a180419a9746818f2cdc1178b7481870004061408d80020234061c8230ad62c74136801a811b2c6c5978b3900ff1d141f7405d8086001c9298499306a00043a1805d12b21a94395893d2a5e23dc2ca8b3b1672543400d405d968e4dc459b404b890a001a021c04b00860bf403f805d16c101fe0258b430e5a010c17e800700021264b3c8b6516c61d14be3405d80022564534893d16c623dc104949311f218dc20c8b6480974db40034043800e0bfc0038b430e5a0bac06f86bf00361264b408b64800f1f0403d80430f3e01fc03c806f126a458402582eb00ba023404a8583048a5024a00966b030219f403d80e7000e2d9204ad26d01bd023603d804300fe01e40378935249a012c2c4976f243101761758c9724da147406f937f24a61d0a025c07b00fe01e4037893522c24934021804b192e49b4c5d98cb0a39012e03d807f00f201bc49a9161249a010c046801b012a162402e926d31761474589804b162a1cb437793ea812b2764586953516c90236037893522c2025493f808c812b01bc49a91610b1249b4c5d927f162502365b189c1161901fea69804280df0004679890b15b5010e03d80010086251c8b987ff012a33cc58e8393042e4fbc5a1816109661c0409780c31611010e03d80010f8201bc03c807f008602349258155126a466c0448b2110462c6a021c7c12b8230a4021406f80f61f0403795c107261c0404a8917018e624c58d40c78b1e49b4593949325d218dc4ed8b2880df000491a9843018e1cb4679856d126a466c0378b1b31422c1c3808af131d22b62037c4b30b5645e40378161164e0d7ca058b130e022bf2063cb49040e2cba04ac0010ffe33cc58e8af3072629aa03fc07f00022d0c17e8b63247233ca03fc0010b1204cc10b894731f101760008133083d014e9298b56809719cc35f87c522ce147201cc3850009007e00f8ada806b06d42e6401f809600d456e801b15d6007c000856b0e5a08043d68935249a0da401c404b80362bac00f872d006a2b74000831315ce1a84c6b8591007324fc56c880110b201ec2c29192806b006c57580350d4208041898ae6806b006c5758035012a01ea01acadb0002006c575801f0ad21eac49d875b0f221cb42548d6f15b24c6c2d89631006a2b5401c806d15c900e69d680b3053a2b5a01ac01b2e722baa00dc03900362b64c498adf006a121428b40358072006c56c989315be00d40258ae50e8a4dfc56d404b933e00e201ac03900020804571872b12b200d449a86bf22c22b94c5d924b15a9006e01c8001003601ec9b68adf104615ac56d403580720004a978749006a2b5200dc7c10002006c51f8ade80732b74025803915bd012e3e0801b00f6012c242829e80971f0400d807b00962b4c19f8ad7072615dc21b8add0002086c92e8161128e1ffc56d814713fa1acc1d78ae680971f0400d807b15ba299c56b98ef15b21b0c3e0800100722b7c00d807b0e8e126457386a115b61cb4a9798c32f8e160c0b48ad680735f3c56d4035806a2b943a2803915be2b6c9b8988915b2121403d40398f82006c9b6807a806b1d5c00080390a6600d456f879d0e0212cc2cf93b10ae60b0417f91a3010e0344b70811902520abc3b782e8806b00e424c8ae70d4208bc56c8001006a2b6a01cc7c1000201ec00d8adf042e28fc56b898515b1006e575801b15aa2a4401c8ad315b64b3456b82990e5e1d242b68671094a4e3a01ccaeb00362b54bc58ad717ee49ca00dc5bf15d6000401c80e715ce001400d85830b1e163456c8add087a07e200dcadb0e5a05742b6801b07261d1456b925315c900e65758001009660242c1803880972bac0008add0b1a00e69748ae524da251c3ff8cf315b5007e56f8039003e126c573401f95b6012c56e8039003e24dc56c85af2e71012ebf480398096602401c404b8b5a00e656a8037003e2b5c56e8adb0ada254201bc177005f1d4436a93d128120e742d78140803f1b54288400182f20dbc0848001006e00e4073801f002e1e7c3ab833527ee4f6c9ee92af0596109405f853d058605cc200401f82120dbcb798109006e0dbc9c1817307020dfc0b580010072039c3cf80170e761a6c1538103005e10043aa824504761294025818902fa06140ad903d003e0ecc0e68261001d012e084803706de4e0c0b9838106fe05ac000803901ce1e7c00b873b0d360a9c0b08103005e10043aa816f282634948cb833b039e078c571938130ea24d431b924d22c21e0c0db83db0de214040258bc50dae10cc06384828097151c11a8b68805f2ef42db914f1fa2060c0c68189005e3bb47cc813b27ae03c4a06811280730dbc084800d02f100b6692833b005900de1bf838115a64cec0844001821203141b7810902d605e400681750b7e0e0402985e90002178c066400182120a9c01b87c300024e0a01bc36f067604540c5400182121e7c39d836f002e) (q (ReplayFast.packedGroup 6 0x455c18d83e5024213b2022d73912521e6c4a180a9008900c6058809d0ada01bc49a919b22c200bc2df8b8300360354044402f81620004018816100b2017c0178b2880bf2ca402c803102c202c4a04940724a20e7436a8b65052e160c3348b1502821d3cafb8b5880b302c404e856d0e5a1ea449d8935017602742df805900bd02ee92d80b1013a15b439687a9126a24ec02fc8c501762e0a018c05f24b602c404e856d1652317c49d8935118a02ec5c18751073a1b54bee8030817702c4396801b16b2129c05d405f96ca02c404e856d0b7e2ca462f8935249a55cc76e8b5900be57dc02c40c38732500489240bba2c21d1c058925d042a62ec936838f052e2c5449c8b7a813b01ec05d87eb013a5bc45ac409d813a02ec0628b290fd602c400084df125204aa05dc09d016200043968b8300364f845ac89352f9e1d1c8b0919b16ca48542b98007052663bcbae869d16520d440b0980531850276058872d0aca15ac5b2936d086e2d6405d80c5013a63bc5c1838f306a007c3a397ba817702c42b58b6501761fac90b40bb965202c42b58b6526da2d642b2872d17061d1c1a8801f2f76246cbaf9834813b05dc12640998b6243f2046d4e70175017e92d805e80ff1f04000802480db1b4c8aa405d920a09fa02cc2851705012e03d8b4f0ada0092024c2b30235010e0648156804b00a4012403d803e01c2014c0290fd6031436a925f0ea2010c05880af00e2013c144873b001e55dc3c340298052038c01e80a50092037414e87970eb6010c058804b000e4c6c2d898932c6201b406c8071013e02dc96488050bf61ae43a684a9111a222c0e7892511ee1cc490e977f00cd012e02480dd0052038c01e80a50722010c0a580b0809300a4071803d014a01ec02180b12e725fa41cf85b101b2001c21586bd0096027c2fd80b72f26236cc268070807b1b54021839d2bee00c60888056805300f406c807109be010c05880eb01de15dc01b80a500621c4c393871b009203741c888050216073c00385af005209e2024c03d01b201ec05b8523006e10dc02180b109be02bc36a8929073e01140244031807a03640388037014a15dc36a93892c52058402180b1000e03ac077810b029e0e3c48b805722e617c4018829b010100f603d853f09be02dc03c852300b2037401e800700ba01c4040807f11be4a04964933b014901fe02180b1007a001c03882890d46017404084af122655cc339867702c25d8c05288052eae4b240e78731111a019c47b96f528fd01762578795008602c40388289032a07fc03381c10149016602180b1015e1b54b9c8929073e3a2402281110093020402180b100e20a243cd80a5020e021c84c915311e240545cc8aad066e1df4033888728fd01161cf87510f361cec19a8943125a1ee462b40438086011424c9687090e16d2022d6870b62001c3b880a50086036424c83130fd2019c02280810936037414e879500f602dc24884a92f261cc4427809e808b5a1c2d880070086036424c807b016e5e4c46c887509361dc4052837105360c4c03380dd0652130403840438ee21fa424c807b016e05c40718523014a24a403880dd017a4b24b438105013e222c2c184dd000d00fe12182470015001e0038045167d001e0708001007e01ec0248b2f313624d48b080071922010c15e404581c2000459780490db2011401f807b00ba2cc40578523022201641c298c7166616d42c2910c80b32cbc253805915b10176022805d0b5a02ca02ecb2f166612a456c804500921b64088933b00b32c1c0708001007e01ec0248b2f313624ec43a856d00b22bc41ee8329288a36340a281cf166e5c7459c4049808a00fc03d80e116760174597856d003600040378b3f126a05c43e487e92d0e493459980050b06459c1aa84270d5e012202ecb3b16622cbc253803f00f6148c02e8b3f0e8e324402c80e10ada040446284eb07ca03e4c5483d10d1601ac59b84cb1671017601f80e1008a00043e487e92d0e00142da835502f5016602c80e0808b0384000803f00f62cbc679893b118a22fc2b6872d008a2cfc3cd805d15e21cec03f82eb073e5ce4050858316720234598941d0e960772046c79b073e000cb9c407f81c22cbc396807f163501760708b2f0e5a011459f8b1b00ba01fe583977915b1017659780e1007e01ec2b6849b1676017459c86b902be007a02ed4932cf218dc59b89bd15b1012e49482092d5e0c6a022cb1b07260384000803f00f62cbc0038cf31662324449a87472b7900fe0708045160e012c58d805d167e016401f405d808a2c1c0258b1b053a038400087eb0ece619c8e58b31264a1d3cc808583166619a4597404b965e011458380e10002126459d872d31ae24d48b096fb018a2cfa022c0e10002126459d86a1008a012c59f983524a650243a18b2f00361cb4a97817704f901663968b2e80970e6c3b34045808a11dc59f40458932071a021d161233649b4c5c8b3924a62c6a00dc00700864db4025804500b22c241ca8b2f003662aa02cc00700864db40258045000215ac0a98823126a2c1c9269161151e0e541a9874924162c6c5788673317a30aa022cb0d16862ccc396809915bd006e24c8b4b037e006a021c04b0086000402280591672279c5a44059808a010c175805d2cf2016202ec0011046030c2b5851c808b000402180451046) (ReplayFast.packedGroup 6 0x31414489b116fe2d3c060872d001e5de458c835729250086062800b12fe187400980c10682002c0278b4f0e5a5de4a918cb916310056005801b0181002e01083410052021c0148021002a1e7401180250e020cd4038800b0122536ca4a962108ba40bc94681df0115002e00a802500420e4c0158577001500ae010802900e208f40118757002a02dc3ce86f709720cd4380873b06de05840ec834d2dda02fc0f1888d039e010403392c5251a1a9c64a400b802a008c3ab879d0dee12e401f82a5066a1c04014802b005a0b9cb7696c501b6002c07a8320805b1e7437b84b9007e12ec152870105c2069ca958321017e09bc06d80ab001500ae0108071002a009405681fb017100a601080150f3a008c3ab8025005202043808335054a1bdc098902b27b60c8425c91dd039e02fc0ec800b071e036c07d809f04e209bc135923508fe02ac4a5869d015a067c43580e9244201c2014c02106820ae40968005005600a40108015004a02249b680e3133602da015c02100460094053809f033200f2010c0a5002a05dca048022802b009400a80c501fe008c053809f24da251c8b9922700e201ec06c8021014a0e4cc66870900f208dc01b8006804301840b380ea802b00bc01286bb00520364011807100420e4c01580a5002a494c3a194090f8e02dc0b081ac804301c401080d9004a00b400381bf315500be01080d90856001c038802b005b008c012924b013e06fc91a402b804600941c980a524a6059c04f86b300ce5434b8a86391232245404088ff22c20e8a010c02501b2038c01584af0e8e02dc016807b0a460082016c02501b2038c015988d005900ae07180d9004a01e406286bb3036252c47b920900e1008e06e8063005e019c2fc8023016e1cc402280e3094e00941ca87490f2601840238949118a2494062807b0a4616348fc84ef07ca0bdc035809f1c4e00aa022c0b70046018c3cf80dd008a1cec1538061008e251c913805b00f61d542a6807701b202c4bc9800680b7008c0624045816e00bc033806301ba020402284a509524e3c06c4045804a1d243c980450079008e05b80dd005e019c0128749072a48344a38793004602044918299129217e40318de9094e0364a6980e28047009406e8749072a48344a588f7005e019c011809f00b618dc6a9803c80b7018c9c1879f0ea61cec31d82a708761b4465e97230796081402d402f81ba00943a48395005e48344a580710d7606ea017c06301ba017c0178081019a078c05d8063070a07ca023c025072a543c48386c3000e02ec21e807f01fd00be15c8047005e5804066407f805200941ca890701da0052017c24500be0094046809f0d7e57d414080e7005d018e06e8025072a1d24031920d129623dc4fc803c80c7009406e80a50212018c04f86bf304e00f2031c0250e920a741ca86ff10fa031403f808d0ea601ec0f88063256e0c9c040873b0f1201c4c1382190d86160c2c680070452038a017d847005d007e36c801e81db123c017408b811600ba075c377005d007600e802e801b003401740e781da00ba072c49b005d038636c825481bf2b2401740d78db2050a06ac85f005d034e1d5802e81a30d8401740bd817a00ba066c8f3005d0326429802e80d701ac01740c7862600ba062c499005d02ee349802e81730b3c01740b3ad0e00ba058c67d005d029e974802e81271a2c017408d91f200ba044c6d901cd01fe329802e80cb1fa401740618d5e00ba02fc6ab005d017636c915280af12740174049892600ba01bc487005d00c60bb86d9003e2da43508161169e15aca668935249a5d04016c485000d007e36a933b02220e7400f836f0166160c01b80c500ae1f04017802500f6050402f803d12c2059c028893b126a24fc3598875249a200401a802d02c200c4ab9854727a625cc5aa8af50df61c24258815080632bdc5b08329006100b63a8839d0daa02cc062801f005e33f40888141005a00f4144805f011a118c02b879f280e092438a8727056a017404489771fca42ec7da8481120a03dc85a861d00c900b60b38245031e01849de81a308b2092415a843f009200b4019407384a6001a02bc03700ae216403c405da2a63094478811e80af03141ce80b30b6a0444b1886d500ad01663979786805b12041fb805c803f45f436a87510f8200bc3ee87e3003e159404980250d42016401e893d051223dc129802b82ce001a00fc1770ea21f8c01587670f8200bcb35802500fe017c2da8079003e43d4046805105123f0c84d82ef22a64d14867402baa7a1d443cf873b0cc204dc8f093ab0c7601cc343868f014e1f743f1803301a60f1c0158461030a005c05c802c8153088c01240a180024b6a04ec00125b1026639d80a0804f1d8c0134017870a005a044c39d029901660008960808b17e4125403185322b42017cb4b016202742b6806f126a466c49d80011312263401783410e5a1e4402c8127162a4e94223829d047e09040188b7b275a12a425684ab2d9900c601880450daa016402f80b1013a15b4037893523362c5401780010682049c223866f274a058404c80071ade30645b2405fac62015a02cc045006202c404e856d00de24d492697e9073e2d94b1884a9046e001a022c031016202742b6806f12762314000802f06822d6409584a70a465d94494839f008a2bfc14d977b16f6))) (q (ReplayFast.packedGroup 6 0x2bb4a49801b15fa146431c80970e722bea00ac00b0d420024001800115de1cbc00a807b004e2cb435d80750039009e004800315de002c3a886d500562c1401e8059004e47b2015d739007a009e001801500f6002c0048aef292e24d4926893d11ee21ac39786a100020a2412980070b5e16c45908b1f0ad2244c33d8673153e4beca9181cf2efe2c9200ac00b0012000c5779497126a458400a8b052df62cb43f5804e802b000c23b8b2d00160024577800d807a1aec39796808013000c0068015004e2cb400485f1066a00ac03d87eb177259fa015c003001a002419a8027165a17c415287510f36005439d89432e720e7c2ff864d2bce142458e80fd2a5601f458f852301c22f1a004c03d00160004001800d00562c944ac893d11ee009c59680150e76543459386cd005e18dcb529723001201ec3f58bb92a890026001800d004e2cb40158b25002a002c0008959127a23dca868b270d9a5c8cb5282890d421cec12980070bfa066c0579545001200b42b48b20805f0a240008959019624f2016c00b002a1a841448001000600340158b2512b224f447b8253000e009c596950d164e1b3449d88c50e562c1439d96a50bfa066c1f28b1f064e00243a780a1164212bc2c28abb05ea13ca015c003001a009c59680150016000401587eb00f600b431b803d051251fc58e81cf0e5a15b44378675015100b6001800d005a2c9c327803d002a0a24001800d00160004a3f8b1d039e1cb4a91867510dd00b6001800d002a002c58e872d005900ae001800d004e2cb43a8800b002a000400286b3163a1cb401586370c9e2c9c016d943007900ae39d878505b251f2013c7c1002a0034001800b0002009c58295c10a2a5aea013c003001a009458f87470f82005415c800b00022c743968a232f9e635cbe38a0b00f62c841c785970f3a09a404c800708be0e9459340158006003400a8b2d0016005c00ec01b163d005e00b893522c2031403d80030b1a49b4c5d8b27014e2c1200bc00b018a01ec001800119e62c7200ac00d0006002c000806501ca02cc0638751000a2c142c18b2512b224f449d8901118a005458f80bd006e1d3c5938403000e034c02b805507d247fc29090e505e613c200ac061003a021406880c8801b009c0058001070a00140608015001a5e2c3cf8017019e00ac5a18b510e5a1d1cbe3838f29b62762015c00b00020e14002800d002e009c0608015005625640a98b470d66079415d402b8d7624d48b092df2df659ac585402980a62c2a013c00b0002003400f8089007100361c2800c804b006c005402380161e445bf8b5d03262d3a001c0030079008600580198e5a26aa001c0030016008403d8341003257044728947004a006c011872d303e5de438191cd161500960058b4f09fa2c6200cc0030016008403d823d0002009400d899d13322d3c679893d126a4b14435924d00521c040138b69071e5e4cc0f8019000e0a8c15083350056073c54f809b16f2037c045804907b500ae19a873b27b64a140088c0d023a022406840298006002c0108341009e2c0c044808303aa073c0668b78804f002c000807b00362d3c6798935249a24ec45f893d10d61cb4025870116d25e4c2548007004e0f4426a84db0a42043494692850c264af2013c335004e1d8c07986d70d520fd40218033048e09ec140886f04ae073c05693db250a061c21f40258006002c010807b047a0d04000802319e615b449f8801004a0e4c5ae85230ba2002c000807b19e624ec45f856d0e5a2d74c5483d1071e0eb443781cf2c42013c087808901262de2012c00b0002008403d8003004633cc49d88c5117e15b439682eb047a1aa4c0f80191b5a1c243818161004a2d74a0e85231a2a000c010807b0b065adc9754025804201ec00580030046607c38186a90ada1cb44d8897f278e16340538b568047002c5a78b41072616344974003804a008c014802b161217c4b9c8acd000500ae005823d00025de493a88050e5622340e78b4711ee5c745a486b92411000e3a8879b054a4a3419a839f2e7202d431b831d00062d240f8848b168100a600580e5018e2c246688b46804b002c000802100f633cc49a924d127a23dc39697790d520d040148025264e160c015852316165fc498d98ca8057002c2b6825e805300a401080230016000403d8cf3127a23dc072828919fa4a3431b86668053002c000802100f633cc49e88f710d61cb4bbc8023047a0014012812300c9009600586a900ca0a240288072804700840118af3068201ec027808700ca002c396977915da1d740008cf3127622fc49e88f710d615b411e86a905125c0c12980ad000e0e7cb9c96312fba160c57a8af72ff649e4bca941c80470d04005802100f6013c11e86a90e5e45dc041829b05220754bbc893d127624d449f816111ee466c40096cf071e008c032828904a6001c03696310292160c03c8035004a00a45b09679005500a600586a9047a0a440009177127a21ac1449703011e24d49268083007607540e8816322ce00a4b19842f13024f9a015d869001500a60059177127a24d492688f70106073c8b386732efe4872012c00b16822d0c5a3819712aa1d2c5a44023871e0d0409a814100a20192010c0c500421d9c1c787eb0682002c00082891252013c47280a30e76225c05783b7064e487a010c00b0042) (q (ReplayFast.packedGroup 4 0x3400280c500062cb4004c177006e2b02003c00b000a003400d8003165a000412280d4800300340048021000a002c062807b00060004092806f127624d445f8875249a00445968b03169e2da4007879f2f26024c0668739000e0f440e798a9288a2d7458c82dd016100460058005018a01ec092806f126a458400680090042000c00d930d317649b4008801722d60252008c029163d003e0068009009a2da2006c00500120194027800500ca4172002c015003e003400280c1011100160058009002a007c0068b030e5e0004a4b893b10ea004c58c9445039e0a64002803d021e0a245bc800f0e725c7402e8023268a0042009c013002a007c0068b4f001600745b4856b01ae0ab4061838f277a502401882d2802700340048015003e00745b4804d001600045a780d7000a2c0c397876300d21ce43c186370c9e004c00c401daf960052006c6bb0016002400680210033548c01e400d802a002c000800d00320e5400e872f14161d1c3a2801b0051007600c8395001a0054005800900022bb49298743004e282a00cc00d0012002c000801914ad003600a8009004a003400e802b0e8e2bd200ec00b0d42000439797c72d7602743a38028801b0074006800a80571aec00586a10012000400e92b5004f1cb4579401d8c6e0054004800b072a) (ReplayFast.packedGroup 0 0x28003000e002c0008017163d0006000800d000a0314004400b8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39627 : (runProg 6 (evenMask 217) (s39627,get4 s39627 0) p39627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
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
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39627 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3337,Z7430,(R u1 Z4 1)⟩,⟨Z952,Z4314,Z952,Z952⟩,⟨Z1815,Z5397,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6434,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z170 68),Z3583,(R Z7596 u64 64),(R u68 Z170 68)⟩,⟨Z1182,Z4626,Z1182,Z1182⟩,⟨Z2021,Z5576,Z2021,Z2021⟩,⟨(R u117 Z2738 117),Z6690,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3789,(R Z7747 u64 64),(R u65 Z424 65)⟩,⟨Z1368,(R (R Z4950 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2223,Z5834,Z2223,Z2223⟩,⟨(R u57 Z2921 57),(R Z6916 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4099 u15 15) u79 79),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1515 32),(R (R Z5052 u15 15) u79 79),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u102 (R u78 Z2394 78) 102),Z6162,(R u102 (R u78 Z2394 78) 102),(R u102 (R u78 Z2394 78) 102)⟩,⟨(R u124 Z3098 124),Z7128,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3385,Z7458,(R u65 Z25 65)⟩,⟨(R u4 Z990 4),Z4368,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5429,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨Z2623,(R Z6491 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z212 65),Z3633,Z7655,(R u65 Z212 65)⟩,⟨(R u57 Z1253 57),Z4668,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u104 Z2076 104),Z5745,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u53 Z2755 53),Z6749,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z493,Z3833,Z7787,Z493⟩,⟨Z1391,(R (R Z4971 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2242,Z5915,Z2242,Z2242⟩,⟨(R u121 Z2940 121),Z6974,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z697 78),(R Z4125 u86 86),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5107 u86 86),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2429,(R Z6232 u64 64),Z2429,Z2429⟩,⟨Z3158,Z7190,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3445,(R Z7488 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),Z4419,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1914 117),Z5501,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2673,Z6550,Z2673,Z2673⟩⟩,⟨⟨(R Z303 u15 15),Z3712,Z7682,(R Z303 u15 15)⟩,⟨Z1302,Z4708,Z1302,Z1302⟩,⟨Z2141,(R Z5768 u106 106),Z2141,Z2141⟩,⟨(R u53 Z2818 53),Z6818,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3879,Z7843,(R u4 Z557 4)⟩,⟨Z1447,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1447,Z1447⟩,⟨Z2299,Z6018,Z2299,Z2299⟩,⟨(R u121 Z2981 121),(R Z7035 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z833,(R Z4165 u86 86),Z833,Z833⟩,⟨(R u1 Z1663 1),(R Z5161 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2455,Z6306,Z2455,Z2455⟩,⟨Z3211,Z7252,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3501,(R Z7530 u64 64),(R u4 Z153 4)⟩,⟨(R u87 Z1160 87),(R Z4576 u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u102 Z1975 102),(R Z5550 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u124 Z2709 124),Z6618,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3749,Z7708,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1331,(R (R (R Z4914 u15 15) u79 79) u86 86),Z1331,Z1331⟩,⟨Z2194,Z5800,Z2194,Z2194⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z6868 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4066 u15 15) u79 79),Z599,Z599⟩,⟨Z1487,(R (R Z5030 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2346,Z6090,Z2346,Z2346⟩,⟨(R u121 Z3040 121),Z7083,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z892,(R Z4275 u106 106),Z892,Z892⟩,⟨(R u102 Z1750 102),(R Z5330 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u104 Z2489 104),Z6370,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3261,Z7335,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,Z7439,(R u1 Z12 1)⟩,⟨(R u87 Z961 87),Z4338,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1827 4),Z5403,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2576,(R Z6446 u64 64),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z174 68),Z3591,Z7627,(R u68 Z174 68)⟩,⟨(R u32 Z1197 32),Z4634,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5586,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u117 Z2742 117),Z6702,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3799,(R Z7753 u64 64),(R u65 Z431 65)⟩,⟨Z1373,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1373,Z1373⟩,⟨Z2228,Z5845,Z2228,Z2228⟩,⟨(R u57 Z2928 57),Z6933,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4105 u15 15) u79 79),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1536 78),(R Z5077 u86 86),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2404,Z6178,Z2404,Z2404⟩,⟨(R u124 Z3102 124),(R Z7136 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3415,Z7464,(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),Z4390,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1883 53),Z5462,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2649,Z6502,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z219 65),Z3641,(R Z7659 u64 64),(R u65 Z219 65)⟩,⟨(R u121 Z1270 121),Z4674,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z5753 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2762 53),(R Z6778 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z529,Z3840,(R Z7796 u64 64),Z529⟩,⟨(R u32 Z1395 32),(R (R Z4975 u15 15) u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2255,Z5958,Z2255,Z2255⟩,⟨(R u121 Z2945 121),Z6988,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4132 u86 86),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1611 32),(R Z5114 u86 86),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2435,Z6250,Z2435,Z2435⟩,⟨(R Z3181 u64 64),(R Z7201 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3471,Z7504,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),Z4522,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5508,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2690 u60 60),Z6562,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u87 Z323 87),Z3725,(R Z7686 u64 64),(R u87 Z323 87)⟩,⟨Z1313,Z4718,Z1313,Z1313⟩,⟨Z2149,(R Z5773 u106 106),Z2149,Z2149⟩,⟨(R u117 Z2835 117),Z6825,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3883,(R Z7847 u64 64),(R u4 Z564 4)⟩,⟨Z1469,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1469,Z1469⟩,⟨Z2319,Z6030,Z2319,Z2319⟩,⟨(R u57 Z3012 57),Z7044,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4174 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R Z5170 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6322,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨(R Z3233 u64 64),Z7261,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3530,Z7557,(R u4 Z158 4)⟩,⟨(R u87 Z1165 87),(R Z4588 u106 106),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2001 u40 40),Z5558,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u53 Z2722 53),Z6634,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3758,Z7727,(R u68 Z377 68)⟩,⟨Z1339,(R (R (R Z4919 u15 15) u79 79) u86 86),Z1339,Z1339⟩,⟨Z2207,Z5809,Z2207,Z2207⟩,⟨Z2898,Z6879,Z2898,Z2898⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4081 u15 15) u79 79) u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1497,(R (R Z5035 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2351,Z6102,Z2351,Z2351⟩,⟨(R u124 Z3085 124),(R Z7094 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z913 u86 86),Z4290,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1782,Z5338,Z1782,Z1782⟩,⟨(R u104 Z2494 104),Z6390,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u124 Z3295 124),Z7353,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3359,(R Z7443 u64 64),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),Z4350,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1838 4),Z5411,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2585,Z6462,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z182 1),Z3596,Z7640,(R u1 Z182 1)⟩,⟨(R u87 Z1215 87),Z4650,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u104 Z2065 104),Z5718,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u117 Z2747 117),Z6716,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z456,Z3806,Z7763,Z456⟩,⟨Z1377,(R (R Z4960 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2234,Z5852,Z2234,Z2234⟩,⟨(R u121 Z2932 121),Z6942,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4113 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1554 32),(R Z5084 u86 86),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2412,Z6194,Z2412,Z2412⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7157 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3422,(R Z7473 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z4402,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),(R Z5469 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2661,Z6522,Z2661,Z2661⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3647,Z7665,(R (R Z250 u14 14) u38 38)⟩,⟨(R u121 Z1277 121),Z4690,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2102 57),(R Z5759 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2784 117),Z6782,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z543,Z3866,Z7813,Z543⟩,⟨Z1422,(R (R Z5003 u15 15) u79 79),Z1422,Z1422⟩,⟨(R Z2268 u60 60),Z5974,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z2954 57),Z7005,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z758,(R Z4146 u86 86),Z758,Z758⟩,⟨(R u32 Z1618 32),(R (R Z5149 u86 86) u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2444,Z6278,Z2444,Z2444⟩,⟨Z3200,Z7227,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3488,Z7510,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,Z4530,Z1090,Z1090⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5540,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2696,Z6570,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z339 4),Z3730,Z7694,(R u4 Z339 4)⟩,⟨Z1317,Z4732,Z1317,Z1317⟩,⟨Z2155,(R Z5782 u106 106),Z2155,Z2155⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6835,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3935 u106 106),(R Z7851 u64 64),(R u68 Z580 68)⟩,⟨Z1473,(R (R Z5021 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2325,Z6046,Z2325,Z2325⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7056,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z869,(R Z4186 u86 86),Z869,Z869⟩,⟨Z1712,(R Z5177 u86 86),Z1712,Z1712⟩,⟨(R (R Z2480 u40 40) u64 64),Z6342,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3243,(R Z7291 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3546,(R Z7565 u64 64),(R u68 Z162 68)⟩,⟨(R u87 Z1173 87),Z4596,(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨(R u104 Z2008 104),Z5564,(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u53 Z2726 53),(R Z6650 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3763,Z7733,(R u1 Z389 1)⟩,⟨Z1348,(R (R Z4941 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2214,Z5817,Z2214,Z2214⟩,⟨Z2903,Z6886,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4086 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1501 32),(R (R Z5040 u15 15) u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u102 Z2376 102),Z6122,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u124 Z3090 124),Z7115,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z917,Z4296,Z917,Z917⟩,⟨Z1790,(R Z5375 u106 106),Z1790,Z1790⟩,⟨Z2499,Z6402,Z2499,Z2499⟩,⟨(R u124 Z3307 124),(R Z7397 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3376,Z7450,(R u65 Z21 65)⟩,⟨(R u4 Z984 4),Z4362,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1854 68),Z5422,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2610,Z6482,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z202 65),Z3617,Z7647,(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),Z4656,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5733,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u117 Z2751 117),Z6733,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3828,(R Z7767 u64 64),(R Z466 u14 14)⟩,⟨Z1387,(R (R Z4965 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2238,Z5862,Z2238,Z2238⟩,⟨(R u121 Z2936 121),(R Z6958 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4117 u15 15) u79 79),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u87 Z1590 87),(R Z5095 u86 86),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2423 u15 15),Z6218,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7171 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3428,Z7483,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z4414,Z1023,Z1023⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5487,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z2667,Z6534,Z2667,Z2667⟩⟩,⟨⟨(R u102 (R u78 Z263 78) 102),Z3684,(R Z7672 u64 64),(R u102 (R u78 Z263 78) 102)⟩,⟨Z1288,Z4696,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z5763 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2807 53),Z6798,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3875,(R Z7826 u64 64),(R u4 Z548 4)⟩,⟨(R u124 Z1430 124),(R (R Z5007 u15 15) u79 79),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u124 Z2285 124),Z5990,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7030 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z799 78),(R Z4158 u86 86),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5155 u86 86) u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2451 u79 79),(R Z6292 u64 64),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3206,(R Z7237 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3495,Z7515,(R u4 Z144 4)⟩,⟨Z1101,(R Z4564 u106 106),Z1101,Z1101⟩,⟨(R u102 Z1967 102),(R Z5544 u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u124 Z2701 124),(R Z6600 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3737,Z7702,(R u4 Z351 4)⟩,⟨Z1325,(R (R (R Z4910 u15 15) u79 79) u86 86),Z1325,Z1325⟩,⟨Z2159,Z5792,Z2159,Z2159⟩,⟨Z2859,Z6839,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4058 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1479,(R (R Z5025 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2336,Z6070,Z2336,Z2336⟩,⟨(R u121 Z3036 121),Z7074,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z887,Z4256,Z887,Z887⟩,⟨(R Z1735 u38 38),(R Z5189 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u104 Z2485 104),Z6354,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3247,Z7299,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3570,Z7576,(R u68 Z166 68)⟩,⟨(R u87 Z1178 87),Z4616,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u104 Z2012 104),Z5570,(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u53 Z2732 53),Z6678,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3780,Z7739,(R u65 Z415 65)⟩,⟨Z1358,(R (R Z4945 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2219,Z5822,Z2219,Z2219⟩,⟨(R u57 Z2914 57),Z6902,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z645,(R (R Z4092 u15 15) u79 79),Z645,Z645⟩,⟨Z1507,(R (R Z5046 u15 15) u79 79),Z1507,Z1507⟩,⟨(R u78 Z2384 78),Z6142,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u124 Z3094 124),Z7123,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u87 Z944 87),Z4306,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1805,(R Z5381 u106 106),Z1805,Z1805⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6414,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3321,Z7423,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3339,Z7431,(R u1 Z8 1)⟩,⟨(R u87 Z954 87),Z4316,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1816,Z5399,Z1816,Z1816⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6436,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z171 68),Z3585,(R Z7611 u64 64),(R u68 Z171 68)⟩,⟨(R u32 Z1193 32),Z4628,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2029,Z5580,Z2029,Z2029⟩,⟨(R u117 Z2739 117),Z6694,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3793,Z7749,(R u65 Z427 65)⟩,⟨Z1369,(R (R Z4951 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2224,Z5837,Z2224,Z2224⟩,⟨(R u57 Z2922 57),Z6920,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4100 u15 15) u79 79),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1518,(R (R Z5053 u15 15) u79 79),Z1518,Z1518⟩,⟨Z2401,(R Z6166 u64 64),Z2401,Z2401⟩,⟨(R u124 Z3099 124),Z7129,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3386,(R Z7460 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),Z4378,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5430,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨Z2635,(R Z6492 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z213 65),Z3635,Z7656,(R u65 Z213 65)⟩,⟨(R u57 Z1254 57),Z4670,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u104 Z2081 104),Z5746,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u53 Z2757 53),Z6752,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3835,Z7791,(R Z514 u15 15)⟩,⟨Z1392,(R (R Z4972 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2243,Z5935,Z2243,Z2243⟩,⟨(R u121 Z2942 121),Z6978,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4126 u86 86),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1607 32),(R Z5108 u86 86),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2430,Z6234,Z2430,Z2430⟩,⟨Z3175,Z7191,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3446,Z7490,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4420,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1917 117),Z5502,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2678,Z6554,Z2678,Z2678⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3718,Z7683,(R (R Z306 u15 15) u23 23)⟩,⟨Z1305,Z4714,Z1305,Z1305⟩,⟨Z2143,(R Z5769 u106 106),Z2143,Z2143⟩,⟨(R u53 Z2820 53),Z6820,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3880,Z7844,(R u4 Z560 4)⟩,⟨Z1453,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1453,Z1453⟩,⟨Z2304,Z6022,Z2304,Z2304⟩,⟨Z2999,(R Z7036 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z840 65),(R Z4166 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R Z5163 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2458,Z6310,Z2458,Z2458⟩,⟨Z3230,Z7253,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3505,(R Z7538 u64 64),(R u4 Z154 4)⟩,⟨(R u87 Z1161 87),(R Z4584 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1977,Z5552,Z1977,Z1977⟩,⟨(R u124 Z2710 124),Z6622,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3753,Z7710,(R u68 Z371 68)⟩,⟨Z1336,(R (R (R Z4915 u15 15) u79 79) u86 86),Z1336,Z1336⟩,⟨Z2196,Z5801,Z2196,Z2196⟩,⟨(R (R Z2885 u40 40) u64 64),Z6874,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4068 u15 15) u79 79),Z618,Z618⟩,⟨Z1490,(R (R Z5031 u15 15) u79 79),Z1490,Z1490⟩,⟨Z2347,Z6094,Z2347,Z2347⟩,⟨(R u121 Z3041 121),Z7084,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z899,(R Z4276 u106 106),Z899,Z899⟩,⟨(R Z1762 u106 106),Z5333,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2490,Z6374,Z2490,Z2490⟩,⟨Z3263,Z7336,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3353,Z7440,(R u1 Z13 1)⟩,⟨Z967,Z4342,Z967,Z967⟩,⟨(R u4 Z1828 4),Z5404,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2580,(R Z6448 u64 64),Z2580,Z2580⟩⟩,⟨⟨Z175,Z3593,(R Z7629 u64 64),Z175⟩,⟨(R u32 Z1200 32),Z4636,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u104 Z2061 104),(R Z5713 u106 106),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u117 Z2743 117),(R Z6706 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z436,Z3800,Z7759,Z436⟩,⟨Z1374,(R (R Z4957 u15 15) u79 79),Z1374,Z1374⟩,⟨Z2230,Z5846,Z2230,Z2230⟩,⟨(R u57 Z2929 57),Z6934,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4106 u15 15) u79 79),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1545 78),(R (R Z5078 u86 86) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2406,Z6182,Z2406,Z2406⟩,⟨(R u124 Z3103 124),Z7141,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,Z7466,(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z4394,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1885 53),Z5463,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2658,Z6506,Z2658,Z2658⟩⟩,⟨⟨Z225,Z3642,Z7660,Z225⟩,⟨(R u121 Z1271 121),Z4676,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2091 57),(R Z5754 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2780 117),Z6779,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z535,Z3841,(R Z7802 u64 64),Z535⟩,⟨(R u32 Z1405 32),(R (R Z4977 u15 15) u79 79),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2264,Z5962,Z2264,Z2264⟩,⟨(R u57 Z2951 57),(R Z6991 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4133 u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1612 32),(R (R Z5138 u86 86) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2438,Z6254,Z2438,Z2438⟩,⟨(R Z3182 u64 64),(R Z7214 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3472,Z7505,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),Z4524,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u102 Z1959 102),Z5534,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2691 u60 60),Z6564,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R Z329 u79 79),Z3726,(R Z7687 u64 64),(R Z329 u79 79)⟩,⟨Z1314,Z4719,Z1314,Z1314⟩,⟨Z2150,(R Z5774 u106 106),Z2150,Z2150⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z6828 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3884,(R Z7848 u64 64),(R u4 Z566 4)⟩,⟨Z1470,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1470,Z1470⟩,⟨Z2320,Z6034,Z2320,Z2320⟩,⟨(R u57 Z3013 57),Z7048,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4176 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1700 65),(R Z5171 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2477 u64 64),Z6330,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R Z3234 u64 64),(R Z7277 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3531,Z7558,(R u68 Z159 68)⟩,⟨(R u87 Z1166 87),Z4590,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u104 Z2004 104),Z5559,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u53 Z2723 53),Z6638,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3759,Z7728,(R u104 (R u68 Z378 68) 104)⟩,⟨Z1341,(R (R (R Z4920 u15 15) u79 79) u86 86),Z1341,Z1341⟩,⟨Z2210,Z5812,Z2210,Z2210⟩,⟨(R u104 Z2899 104),(R Z6880 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4082 u15 15) u79 79) u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1498,(R (R Z5036 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2354,Z6110,Z2354,Z2354⟩,⟨(R u124 Z3086 124),Z7107,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z914,Z4291,Z914,Z914⟩,⟨Z1787,Z5339,Z1787,Z1787⟩,⟨(R u104 Z2495 104),Z6394,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u124 Z3296 124),(R Z7361 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3372,Z7444,(R u1 Z17 1)⟩,⟨(R u4 Z978 4),Z4352,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1848 68),Z5414,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2602,Z6466,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z186 1),Z3613,Z7641,(R u1 Z186 1)⟩,⟨(R u87 Z1218 87),Z4651,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u104 Z2066 104),Z5724,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2748 117),Z6719,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3823,Z7764,(R Z461 u14 14)⟩,⟨Z1379,(R (R Z4961 u15 15) u79 79),Z1379,Z1379⟩,⟨Z2235,Z5855,Z2235,Z2235⟩,⟨(R u121 Z2933 121),Z6944,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4114 u15 15) u79 79),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1557 32),(R Z5086 u86 86),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2413,Z6202,Z2413,Z2413⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7165,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3424,Z7479,(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z4404,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5472 u106 106),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨Z2663,Z6526,Z2663,Z2663⟩⟩,⟨⟨(R (R Z253 u14 14) u38 38),Z3649,(R Z7666 u64 64),(R (R Z253 u14 14) u38 38)⟩,⟨(R u121 Z1279 121),Z4691,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),(R Z5760 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6789,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3868,(R Z7814 u64 64),(R Z544 u79 79)⟩,⟨Z1423,(R (R Z5004 u15 15) u79 79),Z1423,Z1423⟩,⟨(R u124 Z2274 124),Z5978,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z2955 57),(R Z7015 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u32 Z777 32),(R (R Z4152 u86 86) u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1620 32),(R (R Z5150 u86 86) u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2448,Z6282,Z2448,Z2448⟩,⟨Z3203,Z7229,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3489,(R Z7511 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1093,Z4546,Z1093,Z1093⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5541,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u124 Z2697 124),Z6574,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z340 4),Z3732,(R Z7696 u64 64),(R u4 Z340 4)⟩,⟨Z1319,(R (R (R Z4905 u15 15) u79 79) u86 86),Z1319,Z1319⟩,⟨Z2156,(R Z5785 u106 106),Z2156,Z2156⟩,⟨(R u117 Z2846 117),Z6836,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4049 u15 15) u79 79) u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1474,(R (R Z5022 u15 15) u79 79),Z1474,Z1474⟩,⟨Z2326,Z6050,Z2326,Z2326⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7067 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z877,(R Z4187 u86 86),Z877,Z877⟩,⟨Z1720,(R Z5181 u86 86),Z1720,Z1720⟩,⟨Z2481,(R Z6346 u64 64),Z2481,Z2481⟩,⟨Z3244,(R Z7292 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3563,Z7567,(R u68 Z163 68)⟩,⟨(R u87 Z1175 87),Z4598,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u104 Z2009 104),Z5565,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u53 Z2728 53),(R Z6652 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3775,Z7736,(R u1 Z392 1)⟩,⟨Z1349,(R (R (R Z4942 u15 15) u79 79) u106 106),Z1349,Z1349⟩,⟨Z2215,Z5818,Z2215,Z2215⟩,⟨(R u104 Z2904 104),Z6889,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4087 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1502 32),(R (R Z5041 u15 15) u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u78 Z2378 78),Z6126,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u124 Z3091 124),(R Z7117 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z938 u23 23),Z4297,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1794,(R Z5376 u106 106),Z1794,Z1794⟩,⟨(R u104 Z2500 104),Z6406,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R Z3314 u96 96),Z7399,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R Z7452 u64 64),(R u65 Z22 65)⟩,⟨(R u4 Z986 4),Z4364,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5423,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨Z2611,Z6486,Z2611,Z2611⟩⟩,⟨⟨(R u65 Z206 65),Z3619,Z7648,(R u65 Z206 65)⟩,⟨(R u57 Z1242 57),Z4659,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5736,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u117 Z2752 117),Z6736,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3829,(R Z7768 u64 64),(R u78 Z472 78)⟩,⟨Z1388,(R (R Z4968 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2239,Z5865,Z2239,Z2239⟩,⟨(R u121 Z2937 121),(R Z6970 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4118 u15 15) u79 79),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1592,(R Z5101 u86 86),Z1592,Z1592⟩,⟨(R Z2424 u15 15),Z6222,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7172 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3430,Z7484,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),Z4416,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1909 117),Z5493,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2669,Z6538,Z2669,Z2669⟩⟩,⟨⟨(R u102 (R u78 Z269 78) 102),Z3686,Z7678,(R u102 (R u78 Z269 78) 102)⟩,⟨Z1290,Z4702,Z1290,Z1290⟩,⟨(R u121 Z2128 121),(R Z5764 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2808 53),(R Z6805 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3876,Z7827,(R u4 Z551 4)⟩,⟨(R u124 Z1435 124),(R (R Z5008 u15 15) u79 79),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u124 Z2287 124),Z5998,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7031,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4160 u86 86),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5156 u86 86) u106 106),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2452 u79 79),Z6294,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3207,Z7246,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3496,Z7520,(R u4 Z145 4)⟩,⟨(R u87 Z1156 87),(R Z4567 u106 106),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u102 Z1968 102),(R Z5545 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u124 Z2703 124),Z6602,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3738,Z7703,(R u68 Z361 68)⟩,⟨Z1326,(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),Z1326,Z1326⟩,⟨Z2161,Z5794,Z2161,Z2161⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z6847 u64 64),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4060 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1481,(R (R Z5027 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2342,Z6074,Z2342,Z2342⟩,⟨(R u121 Z3037 121),Z7077,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z888,Z4258,Z888,Z888⟩,⟨Z1736,(R Z5192 u86 86),Z1736,Z1736⟩,⟨Z2486,Z6358,Z2486,Z2486⟩,⟨Z3258,Z7300,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3574,(R Z7577 u64 64),(R u68 Z167 68)⟩,⟨(R u87 Z1179 87),Z4618,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u104 Z2013 104),Z5571,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2735 53),Z6682,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3784,(R Z7740 u64 64),(R u65 Z418 65)⟩,⟨Z1363,(R (R Z4946 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2220,Z5827,Z2220,Z2220⟩,⟨(R u57 Z2917 57),Z6904,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4094 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1509,(R (R Z5047 u15 15) u79 79),Z1509,Z1509⟩,⟨(R u102 Z2388 102),Z6150,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u124 Z3095 124),Z7124,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z945,Z4308,Z945,Z945⟩,⟨Z1808,Z5390,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6418,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3323,Z7426,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,Z7432,(R u1 Z9 1)⟩,⟨(R u87 Z956 87),Z4326,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1818,Z5401,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6438,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z172 68),Z3586,(R Z7617 u64 64),(R u68 Z172 68)⟩,⟨Z1195,Z4630,Z1195,Z1195⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5582,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u117 Z2740 117),(R Z6698 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3794,Z7750,(R u65 Z428 65)⟩,⟨Z1370,(R (R Z4952 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2225,Z5841,Z2225,Z2225⟩,⟨(R u57 Z2926 57),(R Z6931 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4102 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1532 78),(R (R Z5056 u15 15) u79 79),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2402,(R Z6168 u64 64),Z2402,Z2402⟩,⟨(R u124 Z3100 124),Z7132,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3412,Z7461,(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z4384 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z5457,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2639,Z6494,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z214 65),Z3637,Z7657,(R u65 Z214 65)⟩,⟨(R u121 Z1265 121),Z4671,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,Z5748,Z2083,Z2083⟩,⟨(R u53 Z2758 53),(R Z6763 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3837,(R Z7793 u64 64),(R Z515 u15 15)⟩,⟨Z1393,(R (R Z4973 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2247,Z5947,Z2247,Z2247⟩,⟨(R u121 Z2943 121),Z6980,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4128 u86 86),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1608 32),(R Z5109 u86 86),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2432,Z6238,Z2432,Z2432⟩,⟨(R Z3179 u64 64),Z7197,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3469,Z7501,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4516 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5504,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2679,Z6556,Z2679,Z2679⟩⟩,⟨⟨(R u87 Z310 87),Z3719,(R Z7684 u64 64),(R u87 Z310 87)⟩,⟨Z1310,Z4716,Z1310,Z1310⟩,⟨Z2145,(R Z5770 u106 106),Z2145,Z2145⟩,⟨(R u117 Z2833 117),Z6821,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3881,(R Z7845 u64 64),(R u4 Z561 4)⟩,⟨Z1459,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1459,Z1459⟩,⟨Z2316,(R Z6026 u64 64),Z2316,Z2316⟩,⟨(R u57 Z3010 57),Z7038,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4170 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z5164 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z6314,Z2461,Z2461⟩,⟨Z3231,Z7254,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3527,(R Z7545 u64 64),(R u4 Z156 4)⟩,⟨(R u87 Z1163 87),(R Z4586 u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1995,Z5555,Z1995,Z1995⟩,⟨Z2715,(R Z6626 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z372 68),Z3756,(R Z7717 u64 64),(R u68 Z372 68)⟩,⟨Z1337,(R (R (R Z4916 u15 15) u79 79) u86 86),Z1337,Z1337⟩,⟨Z2198,Z5802,Z2198,Z2198⟩,⟨(R u104 Z2893 104),(R Z6877 u64 64),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z619,(R (R Z4078 u15 15) u79 79),Z619,Z619⟩,⟨Z1495,(R (R Z5032 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2348,(R Z6098 u64 64),Z2348,Z2348⟩,⟨(R u124 Z3083 124),Z7087,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z905,Z4282,Z905,Z905⟩,⟨Z1765,Z5334,Z1765,Z1765⟩,⟨(R u104 Z2491 104),Z6382,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u124 Z3291 124),Z7339,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3355,Z7441,(R u1 Z14 1)⟩,⟨Z970,Z4344,Z970,Z970⟩,⟨(R u4 Z1833 4),Z5406,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2581,Z6450,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z176 1),Z3594,Z7638,(R u1 Z176 1)⟩,⟨(R u32 Z1202 32),Z4642,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u104 Z2062 104),(R Z5715 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u117 Z2744 117),(R Z6710 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z440,Z3801,Z7760,Z440⟩,⟨Z1375,(R (R Z4958 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2232,Z5848,Z2232,Z2232⟩,⟨(R u121 Z2930 121),Z6935,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4107 u15 15) u79 79),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5080 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2407,Z6186,Z2407,Z2407⟩,⟨(R u124 Z3104 124),Z7150,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,(R Z7467 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),Z4396,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1887 53),(R Z5464 u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2659,Z6514,Z2659,Z2659⟩⟩,⟨⟨Z228,Z3644,Z7663,Z228⟩,⟨(R u121 Z1274 121),Z4678,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2093 57),(R Z5755 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u117 Z2781 117),Z6780,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3854,Z7809,(R Z540 u79 79)⟩,⟨(R u32 Z1406 32),(R (R Z4978 u15 15) u79 79),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2266 u60 60),Z5966,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z2952 57),Z6992,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4134 u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u32 Z1614 32),(R Z5147 u86 86),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2439,Z6262,Z2439,Z2439⟩,⟨Z3183,Z7220,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3477,Z7507,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,Z4526,Z1087,Z1087⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5535,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2692 u60 60),(R Z6566 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨Z334,Z3727,Z7692,Z334⟩,⟨Z1315,Z4720,Z1315,Z1315⟩,⟨Z2151,(R Z5778 u106 106),Z2151,Z2151⟩,⟨(R u117 Z2843 117),Z6830,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3885,Z7849,(R u68 Z574 68)⟩,⟨Z1471,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1471,Z1471⟩,⟨Z2321,Z6038,Z2321,Z2321⟩,⟨(R u57 Z3014 57),(R Z7052 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z859,(R Z4182 u86 86),Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z5173 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6334,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨(R Z3235 u64 64),Z7287,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3533,(R Z7560 u64 64),(R u68 Z160 68)⟩,⟨(R u87 Z1169 87),Z4592,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u104 Z2005 104),Z5560,(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u53 Z2724 53),Z6642,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3760,(R Z7729 u64 64),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1342,(R (R Z4937 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2211,Z5813,Z2211,Z2211⟩,⟨(R u104 Z2901 104),(R Z6882 u64 64),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R (R Z4083 u15 15) u79 79) u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1499,(R (R Z5037 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2360,Z6114,Z2360,Z2360⟩,⟨(R u124 Z3088 124),Z7109,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z915 u86 86),Z4292,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1788,Z5372,Z1788,Z1788⟩,⟨(R u104 Z2497 104),(R Z6398 u64 64),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u124 Z3301 124),(R Z7382 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7448,(R u1 Z18 1)⟩,⟨(R u4 Z980 4),Z4354,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5417,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨Z2607,Z6474,Z2607,Z2607⟩⟩,⟨⟨(R u1 Z192 1),Z3614,(R Z7642 u64 64),(R u1 Z192 1)⟩,⟨(R (R Z1234 u86 86) u96 96),Z4652,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5725,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u117 Z2749 117),Z6727,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3826,(R Z7765 u64 64),(R Z462 u14 14)⟩,⟨Z1381,(R (R Z4962 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2236,Z5856,Z2236,Z2236⟩,⟨(R u121 Z2934 121),(R Z6945 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4115 u15 15) u79 79),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1560 32),(R Z5087 u86 86),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2415,Z6206,Z2415,Z2415⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7168,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3425,Z7480,Z35⟩,⟨(R u68 Z1016 68),Z4406,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5479,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z2665,(R Z6530 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3651,Z7669,(R (R Z254 u14 14) u38 38)⟩,⟨(R u121 Z1280 121),Z4692,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),(R Z5761 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6791,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R Z545 u79 79),Z3873,(R Z7817 u64 64),(R Z545 u79 79)⟩,⟨(R u124 Z1424 124),(R (R Z5005 u15 15) u79 79),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u124 Z2276 124),Z5982,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z2956 57),(R Z7021 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4154 u86 86),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1623 32),(R (R Z5152 u86 86) u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2449 u79 79),Z6286,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3204,Z7234,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3491,Z7512,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1098,(R Z4556 u106 106),Z1098,Z1098⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5542 u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2699,Z6582,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z345 4),Z3733,Z7700,(R u4 Z345 4)⟩,⟨Z1320,(R (R (R Z4906 u15 15) u79 79) u86 86),Z1320,Z1320⟩,⟨Z2157,(R Z5788 u106 106),Z2157,Z2157⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6837,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4050 u15 15) u79 79) u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1475,(R (R Z5023 u15 15) u79 79),Z1475,Z1475⟩,⟨Z2328,Z6054,Z2328,Z2328⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7070,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z882,(R Z4188 u86 86),Z882,Z882⟩,⟨Z1726,(R Z5182 u86 86),Z1726,Z1726⟩,⟨(R u104 Z2482 104),(R Z6348 u64 64),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3245,Z7295,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3566,Z7574,(R u68 Z164 68)⟩,⟨(R u87 Z1176 87),Z4608,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u104 Z2010 104),Z5566,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2729 53),Z6673,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3776,Z7737,(R u1 Z396 1)⟩,⟨Z1353,(R (R Z4943 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2216,Z5819,Z2216,Z2216⟩,⟨(R u104 Z2905 104),Z6897,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4088 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1504 32),(R (R Z5042 u15 15) u79 79),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u102 Z2382 102),Z6130,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u124 Z3092 124),Z7119,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R Z940 u23 23),Z4298,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1802,(R Z5378 u106 106),Z1802,Z1802⟩,⟨Z2503,Z6410,Z2503,Z2503⟩,⟨Z3317,Z7407,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,Z7456,(R u65 Z23 65)⟩,⟨(R u4 Z987 4),Z4366,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1859 68),Z5424,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2613,(R Z6489 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z207 65),Z3620,Z7649,(R u65 Z207 65)⟩,⟨(R u57 Z1248 57),Z4660,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5737,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2753,Z6740,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z478 78),Z3830,(R Z7775 u64 64),(R u78 Z478 78)⟩,⟨Z1389,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1389,Z1389⟩,⟨Z2240,Z5868,Z2240,Z2240⟩,⟨(R u121 Z2938 121),Z6971,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4119 u15 15) u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u87 Z1594 87),(R (R Z5105 u86 86) u106 106),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R Z2427 u15 15),Z6226,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7176,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3441,(R Z7485 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),Z4417,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1911 117),Z5494,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2670,Z6542,Z2670,Z2670⟩⟩,⟨⟨Z281,Z3707,Z7679,Z281⟩,⟨Z1299,Z4704,Z1299,Z1299⟩,⟨(R Z2131 u106 106),(R Z5766 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2809 53),Z6806,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3877,(R Z7829 u64 64),(R u4 Z554 4)⟩,⟨(R u124 Z1436 124),(R (R Z5010 u15 15) u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2290 u106 106),Z6002,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z2977 121),Z7032,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z811,(R Z4162 u86 86),Z811,Z811⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5157 u86 86),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R Z2453 u79 79),Z6298,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3208,Z7248,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3498,(R Z7521 u64 64),(R u4 Z147 4)⟩,⟨(R u87 Z1157 87),(R Z4568 u106 106),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u102 Z1969 102),(R Z5547 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u124 Z2706 124),Z6610,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3739,(R Z7704 u64 64),(R u68 Z365 68)⟩,⟨Z1328,(R (R (R Z4912 u15 15) u79 79) u86 86),Z1328,Z1328⟩,⟨Z2162,Z5795,Z2162,Z2162⟩,⟨(R Z2881 u64 64),Z6852,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4062 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1484,(R (R Z5028 u15 15) u79 79),Z1484,Z1484⟩,⟨Z2344,Z6082,Z2344,Z2344⟩,⟨(R u121 Z3038 121),Z7078,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z889,Z4260,Z889,Z889⟩,⟨(R Z1738 u38 38),Z5326,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2487,Z6362,Z2487,Z2487⟩,⟨Z3259,(R Z7306 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3575,Z7586,(R u68 Z168 68)⟩,⟨(R u87 Z1180 87),Z4622,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2014,Z5573,Z2014,Z2014⟩,⟨(R u53 Z2736 53),(R Z6686 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3786,Z7743,(R u65 Z421 65)⟩,⟨Z1364,(R (R Z4947 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2221,Z5830,Z2221,Z2221⟩,⟨(R u57 Z2918 57),Z6905,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4096 u15 15) u79 79),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1511 32),(R (R Z5049 u15 15) u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u102 (R u78 Z2389 78) 102),Z6154,(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,⟨(R u124 Z3096 124),Z7126,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u87 Z948 87),Z4310,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1813,Z5393,Z1813,Z1813⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6422,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3325,Z7427,Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R Z7433 u64 64),(R u1 Z11 1)⟩,⟨Z958,Z4334,Z958,Z958⟩,⟨(R u4 Z1822 4),Z5402,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2560,Z6442,Z2560,Z2560⟩⟩,⟨⟨(R u68 Z173 68),Z3589,(R Z7626 u64 64),(R u68 Z173 68)⟩,⟨(R u32 Z1196 32),Z4632,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5583,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u117 Z2741 117),(R Z6700 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3797,Z7751,(R u65 Z430 65)⟩,⟨Z1372,(R (R Z4955 u15 15) u79 79),Z1372,Z1372⟩,⟨Z2226,Z5842,Z2226,Z2226⟩,⟨(R u57 Z2927 57),Z6932,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4104 u15 15) u79 79),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1533,(R Z5074 u86 86),Z1533,Z1533⟩,⟨Z2403,Z6174,Z2403,Z2403⟩,⟨(R u124 Z3101 124),Z7133,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3413,Z7463,(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),Z4388,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z5459,Z1871,Z1871⟩,⟨Z2645,Z6498,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z218 65),Z3639,Z7658,(R u65 Z218 65)⟩,⟨(R u121 Z1268 121),Z4672,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),Z5749,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2760 53),Z6767,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z517,Z3839,(R Z7795 u64 64),Z517⟩,⟨Z1394,(R (R Z4974 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2253,Z5954,Z2253,Z2253⟩,⟨(R u121 Z2944 121),(R Z6981 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4130 u86 86),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1609 32),(R Z5113 u86 86),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2433,Z6246,Z2433,Z2433⟩,⟨(R Z3180 u64 64),Z7198,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3470,Z7502,Z88⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4518,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5505,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2689,Z6558,Z2689,Z2689⟩⟩,⟨⟨(R u87 Z317 87),Z3721,Z7685,(R u87 Z317 87)⟩,⟨Z1311,Z4717,Z1311,Z1311⟩,⟨Z2147,(R Z5772 u106 106),Z2147,Z2147⟩,⟨(R u117 Z2834 117),Z6822,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3882,Z7846,(R u4 Z563 4)⟩,⟨Z1464,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1464,Z1464⟩,⟨Z2318,(R Z6028 u64 64),Z2318,Z2318⟩,⟨(R u57 Z3011 57),Z7042,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4172 u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z5165 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2467,Z6318,Z2467,Z2467⟩,⟨(R Z3232 u64 64),(R Z7256 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3528,(R Z7551 u64 64),(R u4 Z157 4)⟩,⟨(R u87 Z1164 87),(R Z4587 u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z1998 u40 40),Z5557,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u53 Z2721 53),(R Z6628 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3757,Z7723,(R u104 (R u68 Z373 68) 104)⟩,⟨Z1338,(R (R (R Z4917 u15 15) u79 79) u86 86),Z1338,Z1338⟩,⟨Z2200,Z5806,Z2200,Z2200⟩,⟨(R u104 Z2895 104),Z6878,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4080 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1496,(R (R Z5034 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2349,(R Z6100 u64 64),Z2349,Z2349⟩,⟨(R u124 Z3084 124),Z7093,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z911 u86 86),Z4286,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1776,Z5336,Z1776,Z1776⟩,⟨Z2492,Z6386,Z2492,Z2492⟩,⟨Z3292,(R Z7342 u64 64),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,Z7442,(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z4346,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),Z5407,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2582,Z6454,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z180 1),Z3595,Z7639,(R u1 Z180 1)⟩,⟨(R Z1205 u23 23),Z4644,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u104 Z2064 104),Z5717,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u117 Z2745 117),(R Z6712 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z450,Z3803,(R Z7762 u64 64),Z450⟩,⟨Z1376,(R (R Z4959 u15 15) u79 79),Z1376,Z1376⟩,⟨Z2233,Z5849,Z2233,Z2233⟩,⟨(R u121 Z2931 121),Z6938,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4108 u15 15) u79 79),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1553,(R Z5081 u86 86),Z1553,Z1553⟩,⟨Z2409,Z6190,Z2409,Z2409⟩,⟨Z3105,(R Z7151 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3420,Z7472,(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),Z4398,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),(R Z5468 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2660,Z6518,Z2660,Z2660⟩⟩,⟨⟨(R Z249 u14 14),Z3645,Z7664,(R Z249 u14 14)⟩,⟨(R u121 Z1276 121),Z4686,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2095 57),(R Z5757 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6781,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3861,Z7810,(R Z541 u79 79)⟩,⟨(R Z1418 u60 60),(R (R (R Z5002 u15 15) u79 79) u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2267 u60 60),Z5970,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z2953 57),(R Z7000 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4136 u86 86),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1617 32),(R (R Z5148 u86 86) u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2441,Z6274,Z2441,Z2441⟩,⟨Z3199,(R Z7226 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3481,Z7508,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,Z4528,Z1088,Z1088⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5538,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u124 Z2694 124),(R Z6568 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z335 4),Z3729,Z7693,(R u4 Z335 4)⟩,⟨Z1316,Z4730,Z1316,Z1316⟩,⟨Z2154,(R Z5781 u106 106),Z2154,Z2154⟩,⟨(R u117 Z2844 117),Z6832,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3886,(R Z7850 u64 64),(R u68 Z577 68)⟩,⟨Z1472,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1472,Z1472⟩,⟨Z2322,Z6042,Z2322,Z2322⟩,⟨(R u57 Z3015 57),Z7053,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z864,(R Z4184 u86 86),Z864,Z864⟩,⟨Z1706,(R Z5176 u86 86),Z1706,Z1706⟩,⟨(R (R Z2479 u40 40) u64 64),Z6338,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3237,(R Z7289 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3534,(R Z7563 u64 64),(R u68 Z161 68)⟩,⟨(R u87 Z1172 87),Z4594,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u104 Z2007 104),Z5562,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u53 Z2725 53),Z6646,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z387,Z3762,(R Z7731 u64 64),Z387⟩,⟨Z1347,(R (R Z4938 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2212,Z5816,Z2212,Z2212⟩,⟨(R u104 Z2902 104),(R Z6883 u64 64),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1500,(R (R Z5038 u15 15) u79 79),Z1500,Z1500⟩,⟨(R (R Z2370 u14 14) u38 38),Z6118,(R (R Z2370 u14 14) u38 38),(R (R Z2370 u14 14) u38 38)⟩,⟨(R u124 Z3089 124),Z7114,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z916 u86 86),Z4294,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1789,(R Z5373 u106 106),Z1789,Z1789⟩,⟨(R u104 Z2498 104),(R Z6400 u64 64),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u124 Z3302 124),(R Z7394 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,Z7449,(R u65 Z20 65)⟩,⟨(R u4 Z982 4),Z4356,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1853 68),Z5420,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2608,Z6478,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z193 1),Z3615,Z7643,(R u1 Z193 1)⟩,⟨Z1235,Z4655,Z1235,Z1235⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5731,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u117 Z2750 117),(R Z6730 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z464,Z3827,Z7766,Z464⟩,⟨Z1384,(R (R Z4964 u15 15) u79 79),Z1384,Z1384⟩,⟨Z2237,Z5859,Z2237,Z2237⟩,⟨(R u121 Z2935 121),Z6947,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4116 u15 15) u79 79),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1566,(R Z5088 u86 86),Z1566,Z1566⟩,⟨Z2418,Z6214,Z2418,Z2418⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7169 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3427,(R Z7482 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,Z4408,Z1018,Z1018⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5481,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z2666,(R Z6532 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u78 Z256 78),Z3682,Z7671,(R u78 Z256 78)⟩,⟨Z1282,Z4694,Z1282,Z1282⟩,⟨(R u121 Z2125 121),(R Z5762 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2806,(R Z6792 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z546,Z3874,Z7825,Z546⟩,⟨(R u124 Z1429 124),(R (R Z5006 u15 15) u79 79),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2278 124),Z5986,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7027,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4156 u86 86),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5153 u86 86) u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2450 u79 79),(R Z6290 u64 64),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3205,Z7235,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3493,Z7514,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,(R Z4560 u106 106),Z1100,Z1100⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5543 u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u124 Z2700 124),Z6594,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3735,Z7701,(R u4 Z346 4)⟩,⟨Z1322,(R (R (R Z4907 u15 15) u79 79) u86 86),Z1322,Z1322⟩,⟨Z2158,Z5789,Z2158,Z2158⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z6838 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4052 u15 15) u79 79) u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,(R (R Z5024 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2334,Z6058,Z2334,Z2334⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7071,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z885,Z4254,Z885,Z885⟩,⟨(R Z1734 u38 38),(R Z5186 u86 86),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2483,Z6350,Z2483,Z2483⟩,⟨Z3246,Z7296,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3568,Z7575,(R u68 Z165 68)⟩,⟨(R u87 Z1177 87),Z4614,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u104 Z2011 104),Z5568,(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u53 Z2731 53),Z6674,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3778,Z7738,(R u1 Z398 1)⟩,⟨Z1355,(R (R Z4944 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2217,Z5821,Z2217,Z2217⟩,⟨Z2907,(R Z6900 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4090 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1505,(R (R Z5045 u15 15) u79 79),Z1505,Z1505⟩,⟨(R u102 (R u78 Z2383 78) 102),Z6138,(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,⟨(R u124 Z3093 124),Z7120,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z942 u23 23),Z4300,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1803,(R Z5380 u106 106),Z1803,Z1803⟩,⟨Z2507,Z6412,Z2507,Z2507⟩,⟨Z3319,(R Z7410 u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,Z7457,(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z4367,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1860 68),Z5427,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2622,(R Z6490 u64 64),Z2622,Z2622⟩⟩,⟨⟨(R u65 Z208 65),Z3632,(R Z7651 u64 64),(R u65 Z208 65)⟩,⟨(R u57 Z1250 57),Z4666,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u104 Z2073 104),Z5742,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u53 Z2754 53),(R Z6747 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3832,Z7778,(R Z490 u106 106)⟩,⟨Z1390,(R (R Z4970 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2241,Z5871,Z2241,Z2241⟩,⟨(R u121 Z2939 121),Z6973,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4120 u15 15) u79 79),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u87 Z1597 87),(R Z5106 u86 86),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2428,(R Z6230 u64 64),Z2428,Z2428⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7187 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3443,(R Z7487 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),Z4418,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1913 117),Z5498,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2672,Z6544,Z2672,Z2672⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3710,(R Z7681 u64 64),(R (R Z302 u15 15) u23 23)⟩,⟨Z1300,Z4707,Z1300,Z1300⟩,⟨Z2138,(R Z5767 u106 106),Z2138,Z2138⟩,⟨(R u53 Z2817 53),(R Z6817 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3878,(R Z7832 u64 64),(R u4 Z555 4)⟩,⟨(R Z1441 u96 96),(R (R Z5011 u15 15) u79 79),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2295,Z6010,Z2295,Z2295⟩,⟨(R u121 Z2979 121),(R Z7033 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4164 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1659,(R Z5158 u86 86),Z1659,Z1659⟩,⟨Z2454,Z6302,Z2454,Z2454⟩,⟨Z3209,Z7250,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3500,Z7522,(R u4 Z152 4)⟩,⟨(R u87 Z1158 87),(R Z4572 u106 106),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u102 Z1970 102),(R Z5549 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u124 Z2707 124),Z6614,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3741,Z7707,(R u68 Z366 68)⟩,⟨Z1330,(R (R (R Z4913 u15 15) u79 79) u86 86),Z1330,Z1330⟩,⟨Z2189,Z5798,Z2189,Z2189⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6855 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4064 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,(R (R Z5029 u15 15) u79 79),Z1485,Z1485⟩,⟨Z2345,Z6086,Z2345,Z2345⟩,⟨(R u121 Z3039 121),(R Z7081 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z890,Z4270,Z890,Z890⟩,⟨(R u102 Z1744 102),Z5329,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u104 Z2488 104),Z6366,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3260,Z7334,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3581,Z7593,(R u68 Z169 68)⟩,⟨(R u87 Z1181 87),Z4624,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2018,Z5575,Z2018,Z2018⟩,⟨(R u117 Z2737 117),(R Z6688 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3787,Z7744,(R u65 Z422 65)⟩,⟨Z1366,(R (R Z4948 u15 15) u79 79),Z1366,Z1366⟩,⟨Z2222,Z5831,Z2222,Z2222⟩,⟨(R u57 Z2920 57),Z6910,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4098 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1513 32),(R (R Z5050 u15 15) u79 79),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u78 Z2390 78),Z6158,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u124 Z3097 124),(R Z7127 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u87 Z950 87),Z4312,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1814,Z5396,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6430,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3331,Z7429,Z3331,Z3331⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39627 ok39627)
