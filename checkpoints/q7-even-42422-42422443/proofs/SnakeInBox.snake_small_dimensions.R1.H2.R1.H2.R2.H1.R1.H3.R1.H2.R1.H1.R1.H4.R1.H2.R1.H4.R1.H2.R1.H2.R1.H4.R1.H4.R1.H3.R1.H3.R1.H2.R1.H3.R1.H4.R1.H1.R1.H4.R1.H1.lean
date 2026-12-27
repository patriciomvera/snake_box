import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s33001 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359083) (lf 999900281875922958) (lf 155653)) (node (lf 127005338443943) (lf 119855828140122) (lf 120959433146436) (lf 127005338443943)) (node (lf 100344827939107644646129676) (lf 1080990361923141684) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523735143) (lf 693635713119502356) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187973) (lf 125351036813317) (lf 6493974572352735019030) (lf 1187973)) (node (lf 7010555477762724118670) (lf 1080959575597105196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14564352149) (lf 1035940071326990412) (lf 14564352149) (lf 14564352149)) (node (lf 8523817079) (lf 1022418281220735008) (lf 8523817079) (lf 8523817079))) (node (node (lf 1204243) (lf 125351036878853) (lf 999903581216161818) (lf 1204243)) (node (lf 31339772813353) (lf 125352647884844) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101305051) (lf 1144040757645852750) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 138003609010238) (lf 3326217) (lf 3326217))) (node (node (lf 1810587) (lf 1080976069681348684) (lf 107763145932836) (lf 1810587)) (node (lf 13758963909) (lf 1008901982364893230) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 9372026978707803340900) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 999895883695128588) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 3506547) (lf 891790798524825614) (lf 1597573)) (node (lf 3288670245) (lf 1035953267547095140) (lf 14899937368) (lf 3288670245)) (node (lf 43435743043599) (lf 9150503894947532996662) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312605488510992464) (lf 1022401787874983958) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812062219) (lf 139646432804869) (lf 999895884366217238) (lf 1812062219)) (node (lf 11879702673) (lf 918834384642424876) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587207) (lf 9150566957436944203852) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 828752498033885220) (lf 2039929) (lf 2039929))) (node (node (lf 1243022086067363844) (lf 139646903238708) (lf 999889287967440928) (lf 1243022086067363844)) (node (lf 172627486720042) (lf 1026916379263402030) (lf 172627486720042) (lf 172627486720042)) (node (lf 17047478490) (lf 1080987063388209238) (lf 17047478490) (lf 17047478490)) (node (lf 3408159) (lf 124809469542470) (lf 3408159) (lf 3408159))) (node (node (lf 4228128791) (lf 123154228576334) (lf 114360350015526) (lf 4228128791)) (node (lf 1035937878814244998) (lf 1008906378532012084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642281) (lf 675616916563476492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408207) (lf 9396092940) (lf 3408207) (lf 3408207)))) (node (node (node (lf 565253) (lf 3539325) (lf 82473304375316) (lf 565253)) (node (lf 385067) (lf 126452159528965) (lf 385067) (lf 385067)) (node (lf 62128917192781) (lf 1116992771199778870) (lf 62128917192781) (lf 62128917192781)) (node (lf 974931) (lf 124809469149206) (lf 974931) (lf 974931))) (node (node (lf 13758505101) (lf 1008901983103090734) (lf 8117459187627968741398) (lf 13758505101)) (node (lf 64325255864357) (lf 1080976068271767596) (lf 64325255864357) (lf 64325255864357)) (node (lf 12691900403601495359512) (lf 1035940072803582028) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1711436585663037532) (lf 1022425978204897318) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 5972893719) (lf 1026920777309929477) (lf 999903581618815008) (lf 5972893719)) (node (lf 12819292335) (lf 918829986730311726) (lf 12819292335) (lf 12819292335)) (node (lf 123709890961617) (lf 1008926171620704346) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522861) (lf 15235481688) (lf 3522861) (lf 3522861))) (node (node (lf 15100813457) (lf 139646433083399) (lf 118759067680816) (lf 15100813457)) (node (lf 14564270279) (lf 119852807864372) (lf 14564270279) (lf 14564270279)) (node (lf 1941731) (lf 76972794077196) (lf 1941731) (lf 1941731)) (node (lf 3277145) (lf 5903651735997144842254) (lf 3277145) (lf 3277145)))) (node (node (node (lf 335879) (lf 9060712453) (lf 999907978860085268) (lf 335879)) (node (lf 91276186993368266130636814) (lf 136348368339064) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1080978823225868432) (lf 9150611981338590085174) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056403) (lf 891797395259047962) (lf 2056403) (lf 2056403))) (node (node (lf 5435957263) (lf 1144009971319816199) (lf 7231844337501482516506) (lf 5435957263)) (node (lf 105015777091751) (lf 139646433148972) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 119855089664078) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1148555359906676926) (lf 11811971120) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1269787) (lf 112155421147141) (lf 14899478560) (lf 1269787)) (node (lf 1597507) (lf 981880382318886958) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 8855464099248444571744) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 6493974566855176880140) (lf 3408183) (lf 3408183))) (node (node (lf 92370051022980) (lf 9060712534) (lf 12348883000) (lf 92370051022980)) (node (lf 981896882577490058) (lf 1035947767908483124) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584194605) (lf 828740403405979662) (lf 7584194605) (lf 7584194605)) (node (lf 3375461) (lf 999887087736193038) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 155655) (lf 3506539) (lf 7305766415188206534670) (lf 155655)) (node (lf 127005875298467) (lf 1026943867054456837) (lf 118760544075846) (lf 127005875298467)) (node (lf 130306155323589) (lf 1117024657037197364) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 1022408384810631188) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253521) (lf 126452763508780) (lf 7674566193072293806102) (lf 1253521)) (node (lf 8781505959783715618958) (lf 100059182432300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832836757) (lf 1144026463994495052) (lf 14832836757) (lf 14832836757)) (node (lf 8523800679) (lf 1022425977802244128) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812127763) (lf 126452763508788) (lf 108861986488346) (lf 1812127763)) (node (lf 11511025036863824265240) (lf 126452159529004) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810651) (lf 136347764326478) (lf 1810651) (lf 1810651)) (node (lf 3260685) (lf 891820485003231300) (lf 3260685) (lf 3260685))) (node (node (lf 1319053) (lf 1117004866834595916) (lf 999917875538624548) (lf 1319053)) (node (lf 8412634141899923931268) (lf 8855473078959908634670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 9150666050922397696102) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3260741) (lf 7674701295563557027852) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597575) (lf 3424633) (lf 999913476015652878) (lf 1597575)) (node (lf 7046832169) (lf 1117018060839911524) (lf 1818728) (lf 7046832169)) (node (lf 12322920481182758551566) (lf 1008906378532208694) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507057660081) (lf 1022408384944848918) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11476770955) (lf 819750798618968110) (lf 7969822184643240591382) (lf 11476770955)) (node (lf 16174686353) (lf 1008906378532012076) (lf 16174686353) (lf 16174686353)) (node (lf 65426915254295) (lf 8486511192379956658252) (lf 65426915254295) (lf 65426915254295)) (node (lf 13872496543863466164280) (lf 936838889090973732) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838675991) (lf 918834388602028086) (lf 6789194540624220913696) (lf 5838675991)) (node (lf 1414164371210584090) (lf 1144009971319865390) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 53332555735073) (lf 1080990361923141718) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244321) (lf 1022435876628267088) (lf 3244321) (lf 3244321))) (node (node (lf 4228079631) (lf 126452763508814) (lf 11140923430) (lf 4228079631)) (node (lf 4899528773) (lf 100063880069172) (lf 4899528773) (lf 4899528773)) (node (lf 909421) (lf 1022407284762116108) (lf 909421) (lf 909421)) (node (lf 3539279) (lf 81373390077966) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1613957) (lf 3441023) (lf 7969714097152671875092) (lf 1613957)) (node (lf 95668988559498) (lf 1144040758250029158) (lf 95668988559498) (lf 95668988559498)) (node (lf 101553901283135817486237712) (lf 8855419040162426601526) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 679987) (lf 10067140630) (lf 679987) (lf 679987))) (node (node (lf 5301985295) (lf 1080959575597105157) (lf 999913476552523798) (lf 5301985295)) (node (lf 11363716797751741530132) (lf 5772001324) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101272217) (lf 9372026965513663807564) (lf 15101272217) (lf 15101272217)) (node (lf 1711436585663037532) (lf 1022438072832983078) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 3825475609) (lf 1080963973643681797) (lf 7969885240535582031904) (lf 3825475609)) (node (lf 139650796011694) (lf 8412634127599762243630) (lf 139650796011694) (lf 139650796011694)) (node (lf 8302034753247350751392) (lf 1026940570130219098) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3506479) (lf 2056414) (lf 3506479) (lf 3506479))) (node (node (lf 2617548835) (lf 123154228576342) (lf 11812012080) (lf 2617548835)) (node (lf 1663051) (lf 136347495546932) (lf 1663051) (lf 1663051)) (node (lf 1958115) (lf 666610816820346894) (lf 1958115) (lf 1958115)) (node (lf 3440987) (lf 7231817309306648477710) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598021) (lf 100059182366725) (lf 9932963860) (lf 598021)) (node (lf 91277957943849737030778894) (lf 1144050653854679160) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1728595) (lf 9150620988537844842550) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 1022435873004388378) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 112155286732805) (lf 999887088541499418) (lf 3288604689)) (node (lf 105015642841239) (lf 1117012562409111596) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675210) (lf 1080987063388209230) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 882806688678707256) (lf 3260675) (lf 3260675))) (node (node (lf 14698111123) (lf 112155958018053) (lf 7674638258362913259556) (lf 14698111123)) (node (lf 13356277955) (lf 95665833820206) (lf 13356277955) (lf 13356277955)) (node (lf 107598382910851810972958756) (lf 9150621011627589025888) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178809) (lf 999887087601975308) (lf 3178809) (lf 3178809))) (node (node (lf 125355601207428) (lf 1008926172224684122) (lf 7969930293024530235454) (lf 125355601207428)) (node (lf 51132458688581) (lf 1144034160575987764) (lf 51132458688581) (lf 51132458688581)) (node (lf 8389501005) (lf 891790798189281294) (lf 8389501005) (lf 8389501005)) (node (lf 3506533) (lf 6493992582353198022670) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3408241) (lf 999903580410855438) (lf 286731)) (node (lf 8486322021408760414342) (lf 1035951068658057312) (lf 999917878491414608) (lf 8486322021408760414342)) (node (lf 121509793800333) (lf 1144050653250650164) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194287) (lf 1022425976996937748) (lf 16175194287) (lf 16175194287))) (node (node (lf 1646745) (lf 131950455947308) (lf 720658410730946582) (lf 1646745)) (node (lf 62125695688749) (lf 119852807651372) (lf 62125695688749) (lf 62125695688749)) (node (lf 14832672917) (lf 1080976068271849548) (lf 14832672917) (lf 14832672917)) (node (lf 7986798647) (lf 124809469231136) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 136347495333893) (lf 118757591285786) (lf 12013723795)) (node (lf 12416639145) (lf 1144046255204073516) (lf 12416639145) (lf 12416639145)) (node (lf 15101305037) (lf 1026940568519524438) (lf 15101305037) (lf 15101305037)) (node (lf 3178773) (lf 122058944831556) (lf 3178773) (lf 3178773))) (node (node (lf 14832279693) (lf 112159246745676) (lf 120957285662756) (lf 14832279693)) (node (lf 56630687899719) (lf 1080959576402952238) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 9372063008604333998182) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260743) (lf 999907978323214348) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335443) (lf 3187075) (lf 999920073085517838) (lf 1335443)) (node (lf 12416524455) (lf 125353252061284) (lf 12416524455) (lf 12416524455)) (node (lf 53331750412365) (lf 1116992771199713334) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367919390896) (lf 1022418280549646358) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 13624270987) (lf 918829990555516974) (lf 7674701301061115166742) (lf 13624270987)) (node (lf 434227) (lf 1116992771199516716) (lf 434227) (lf 434227)) (node (lf 12618104419557713788950) (lf 9371954907919625748556) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905708437720) (lf 124805576458276) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 819738705199775878) (lf 100061329932293) (lf 792721502327144480) (lf 819738705199775878)) (node (lf 8523341879) (lf 8043600166933097791534) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401323032608) (lf 1144046255204073558) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309861) (lf 124808529248336) (lf 3309861) (lf 3309861))) (node (node (lf 1288063580436086798) (lf 136347495546885) (lf 104465416306736) (lf 1288063580436086798)) (node (lf 5436416069) (lf 981896874993221684) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 828739303894351884) (lf 909411) (lf 909411)) (node (lf 3342673) (lf 6493929531958414721038) (lf 3342673) (lf 3342673)))) (node (node (node (lf 319495) (lf 95666571689989) (lf 87970862596116) (lf 319495)) (node (lf 11068532857727317475340) (lf 131950321827952) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 132505178579145) (lf 8412724203990356328502) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 738675007928172570) (lf 2007267) (lf 2007267))) (node (node (lf 79174434898054) (lf 1116988373152940037) (lf 999920073622388758) (lf 79174434898054)) (node (lf 34638441930791) (lf 131948912164908) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904298930329) (lf 123151745466446) (lf 136904298930329) (lf 136904298930329)) (node (lf 210015244697662) (lf 1022418282294476848) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 10805780631) (lf 1116992772206690358) (lf 7969930276531855818784) (lf 10805780631)) (node (lf 12819308721) (lf 918829989817319470) (lf 12819308721) (lf 12819308721)) (node (lf 827491) (lf 9371981937213971415130) (lf 827491) (lf 827491)) (node (lf 3260721) (lf 7674485122781442850828) (lf 3260721) (lf 3260721))) (node (node (lf 12013838499) (lf 126452897726550) (lf 891813888269008952) (lf 12013838499)) (node (lf 6107553867) (lf 123151745466420) (lf 6107553867) (lf 6107553867)) (node (lf 1859787) (lf 693632414584619022) (lf 1859787) (lf 1859787)) (node (lf 3195229) (lf 999883789201260558) (lf 3195229) (lf 3195229)))) (node (node (node (lf 598041) (lf 112159246352428) (lf 7010456384819777716246) (lf 598041)) (node (lf 97318524477583) (lf 139647037456508) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586579) (lf 1080963974449463350) (lf 6107586579) (lf 6107586579)) (node (lf 8121131109) (lf 124804905369626) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805715087) (lf 9060335668) (lf 999890387076431898) (lf 10805715087)) (node (lf 135801968320663) (lf 1035951066443415596) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956382669815962) (lf 1035953265466703950) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3514795) (lf 972878681226281016) (lf 3514795) (lf 3514795))) (node (node (lf 10805797005) (lf 981896878013235276) (lf 8117396144929766834212) (lf 10805797005)) (node (lf 8338874188302428700867) (lf 8855419035764380090414) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260004) (lf 1080987064193646688) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3326265) (lf 7674584201973245181964) (lf 3326265) (lf 3326265))) (node (node (lf 56628540137507) (lf 1035947769988956250) (lf 118760007204926) (lf 56628540137507)) (node (lf 44535388872717) (lf 1117015860944044084) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177933) (lf 1022435872199081998) (lf 16175177933) (lf 16175177933)) (node (lf 3424615) (lf 7674593210272011567118) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 999906878945787918) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 123154363023456) (lf 14899871824) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 8043699250522946633782) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 124804502716436) (lf 1974385) (lf 1974385))) (node (node (lf 1006739467) (lf 136348502523948) (lf 999890386807996438) (lf 1006739467)) (node (lf 11216124826914795094032) (lf 131948911951916) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1098999269854691476) (lf 8265123241897275113548) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16712130743) (lf 15235022880) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 8321925125) (lf 10335617050) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 819750793317351470) (lf 136901614297241) (lf 136901614297241)) (node (lf 15034212570) (lf 119855089664086) (lf 15034212570) (lf 15034212570)) (node (lf 3293461) (lf 15235317828) (lf 3293461) (lf 3293461))) (node (node (lf 2214813719) (lf 8926183502) (lf 96768163708966) (lf 2214813719)) (node (lf 98531217821732469624815622) (lf 1144009971320455214) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 1144046255204171888) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375437) (lf 999917873928011788) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1089541) (lf 3416479) (lf 9530310670) (lf 1089541)) (node (lf 828759099802173604) (lf 1080990363332509798) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 62128917192783) (lf 1008906378532274230) (lf 62128917192783) (lf 62128917192783)) (node (lf 958563) (lf 1022431474689376278) (lf 958563) (lf 958563))) (node (node (lf 9887652990688889487364) (lf 95666572017710) (lf 104463671476246) (lf 9887652990688889487364)) (node (lf 12282388627) (lf 112155958018092) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 1026932873548824652) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905708208312) (lf 1022418281623388198) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1253401) (lf 981884783385329718) (lf 999900283083882528) (lf 1253401)) (node (lf 4228309039) (lf 8855256906177794457646) (lf 4228309039) (lf 4228309039)) (node (lf 123710025212065) (lf 8412724223781565628506) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309863) (lf 124809469689944) (lf 3309863) (lf 3309863))) (node (node (lf 6509830161) (lf 8926494798) (lf 891809490222497840) (lf 6509830161)) (node (lf 7047094345) (lf 1117004865827602484) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 1022431474018287628) (lf 811051) (lf 811051)) (node (lf 3473751) (lf 7305586271203111387150) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1368199) (lf 100064484048903) (lf 8117396136133673811988) (lf 1368199)) (node (lf 34637904994343) (lf 1144046255673950320) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353737) (lf 1008906380411404342) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023651) (lf 1022413882771505178) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 95666438111278) (lf 10067181590) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 125351037157420) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558296054712647754) (lf 8322203726) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 140203773386943) (lf 936845486160740400) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416458905) (lf 100064618840118) (lf 118757993938976) (lf 12416458905)) (node (lf 1515681) (lf 1080959575597367342) (lf 1515681) (lf 1515681)) (node (lf 1876195) (lf 1117012562677792858) (lf 1876195) (lf 1876195)) (node (lf 3424565) (lf 7674512144379207122956) (lf 3424565) (lf 3424565))) (node (node (lf 88253503491431971867082756) (lf 136348368306262) (lf 990893080071340088) (lf 88253503491431971867082756)) (node (lf 14698520779) (lf 8322203700) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 1022407284896333838) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 7010483402019495477262) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1187975) (lf 9060401196) (lf 8117261029244364079126) (lf 1187975)) (node (lf 105015105904783) (lf 95663283355692) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698569923) (lf 1144014369366966326) (lf 14698569923) (lf 14698569923)) (node (lf 7852564533) (lf 1022408385615937568) (lf 7852564533) (lf 7852564533))) (node (node (lf 14026940557) (lf 119855693643828) (lf 96767358402586) (lf 14026940557)) (node (lf 9076626847213796245654) (lf 1144037459110920236) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 68725718605901) (lf 1144039658134208590) (lf 68725718605901) (lf 68725718605901)) (node (lf 3211529) (lf 15235219512) (lf 3211529) (lf 3211529))) (node (node (lf 1269909) (lf 1026932871938015239) (lf 104464611000356) (lf 1269909)) (node (lf 11953940559313576148996) (lf 8412724199592309817390) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 8855473108646722584676) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 7674593209172499939340) (lf 3473723) (lf 3473723))) (node (node (lf 88859811120682653817520134) (lf 1117012563281772634) (lf 12751536190) (lf 88859811120682653817520134)) (node (lf 59929625468941) (lf 1080989262411497524) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211047) (lf 9530269710) (lf 7584211047) (lf 7584211047)) (node (lf 3178857) (lf 7674638246268285353998) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 828740403741523982) (lf 286725)) (node (lf 127005875314855) (lf 1144034161046044762) (lf 14899773508) (lf 127005875314855)) (node (lf 114912724082885) (lf 1117019159478976564) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 1022401787740766228) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253509) (lf 125353251864620) (lf 6789122477532624715798) (lf 1253509)) (node (lf 8781505959783715651750) (lf 1116988373152940076) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832787653) (lf 1080976068271784012) (lf 14832787653) (lf 14832787653)) (node (lf 8121147495) (lf 1022421579755667488) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 125353251864628) (lf 855768598575562778) (lf 1543675923)) (node (lf 31339772813337) (lf 1144039658134208556) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977997) (lf 1117024657037197390) (lf 123709890977997) (lf 123709890977997)) (node (lf 3178765) (lf 124807321288766) (lf 3178765) (lf 3178765))) (node (node (lf 10805747853) (lf 1080976068271767559) (lf 999907979933827108) (lf 10805747853)) (node (lf 125907840344261) (lf 9371954891426951331886) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 1117018060235931748) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490115) (lf 96766418878476) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1138823) (lf 3252619) (lf 108861181181966) (lf 1138823)) (node (lf 3825541157) (lf 1035953267681312868) (lf 14496366680) (lf 3825541157)) (node (lf 61028197523471) (lf 918834387863830582) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577312605488510992432) (lf 720658410395402262) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5033385995) (lf 139646903238700) (lf 792716004769005590) (lf 5033385995)) (node (lf 16174686383) (lf 100060793061420) (lf 16174686383) (lf 16174686383)) (node (lf 48934106587159) (lf 981896877275037772) (lf 48934106587159) (lf 48934106587159)) (node (lf 66528305946681) (lf 1022418281489170468) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1220755) (lf 139647037456436) (lf 738678306798600224) (lf 1220755)) (node (lf 172627486720026) (lf 1080959575597154350) (lf 172627486720026) (lf 172627486720026)) (node (lf 1843297) (lf 123153624596566) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 124807858159686) (lf 3490079) (lf 3490079))) (node (node (lf 4228128783) (lf 123154362794062) (lf 118758396592166) (lf 4228128783)) (node (lf 126457260597382) (lf 1026920777309929524) (lf 126457260597382) (lf 126457260597382)) (node (lf 108807751456828358694338600) (lf 1022399588180606988) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440975) (lf 6493920524759159963662) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1155205) (lf 3359103) (lf 84672327663636) (lf 1155205)) (node (lf 352267) (lf 126452763689062) (lf 352267) (lf 352267)) (node (lf 62127843418129) (lf 100063880331318) (lf 62127843418129) (lf 62127843418129)) (node (lf 974899) (lf 138003608682518) (lf 974899) (lf 974899))) (node (node (lf 918813498284261508) (lf 1026916381478387758) (lf 999907978994302998) (lf 918813498284261508)) (node (lf 64325255864341) (lf 1117004865827602476) (lf 64325255864341) (lf 64325255864341)) (node (lf 12691900407449987383320) (lf 9371981929517390020684) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 208915598835820) (lf 936839988602601510) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 2214797333) (lf 1026920779524898870) (lf 104464342564896) (lf 2214797333)) (node (lf 17114325175) (lf 918829987267182638) (lf 17114325175) (lf 17114325175)) (node (lf 123709890896033) (lf 9371954915616207143002) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408175) (lf 124809334554716) (lf 3408175) (lf 3408175))) (node (node (lf 1843361) (lf 139647037456462) (lf 120958090969136) (lf 1843361)) (node (lf 14027399365) (lf 123151745400884) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 124803965845516) (lf 2056429) (lf 2056429)) (node (lf 3293529) (lf 6493947546356924235790) (lf 3293529) (lf 3293529)))) (node (node (node (lf 598023) (lf 139647037456389) (lf 114359142055956) (lf 598023)) (node (lf 91277957943850287122169894) (lf 136348502556792) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080987069898653840) (lf 1026920778920919094) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2056371) (lf 1022425977399590938) (lf 2056371) (lf 2056371))) (node (node (lf 2214731789) (lf 100059182432261) (lf 7674566195271317061658) (lf 2214731789)) (node (lf 105015777091735) (lf 1008926169741606956) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 1144034160575987790) (lf 122610379350171) (lf 122610379350171)) (node (lf 9408965512754617893054) (lf 15235153968) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 221203) (lf 112159112151116) (lf 10738270240) (lf 221203)) (node (lf 4765294659) (lf 1008901980485763118) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 1026943868665102432) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424567) (lf 6789122472035066576908) (lf 3424567) (lf 3424567))) (node (node (lf 1026913085091496068) (lf 139646433148933) (lf 107764890763326) (lf 1026913085091496068)) (node (lf 1679437) (lf 1080983764853276724) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 1022418280012775438) (lf 8389501029) (lf 8389501029)) (node (lf 3391845) (lf 720654012684435470) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286727) (lf 3539307) (lf 7674701296663068655630) (lf 286727)) (node (lf 127005875364007) (lf 1026943869269082208) (lf 120959567364166) (lf 127005875364007)) (node (lf 114912724033677) (lf 131949717749812) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449731119) (lf 1022413882368851988) (lf 7449731119) (lf 7449731119))) (node (node (lf 1384593) (lf 126452897726508) (lf 7969714098252183502870) (lf 1384593)) (node (lf 8781505959233624260750) (lf 112155286732844) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443449541) (lf 981896874993303628) (lf 16443449541) (lf 16443449541)) (node (lf 8523800663) (lf 1022431475360464928) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 126452897726516) (lf 7969930273233320935450) (lf 10134659219)) (node (lf 94300641405253634983526424) (lf 1144040757645852716) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14832853197) (lf 1144050653250650190) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 1022425980218163268) (lf 3293453) (lf 3293453))) (node (node (lf 14832377997) (lf 112158508154885) (lf 118758262374436) (lf 14832377997)) (node (lf 1630279) (lf 1035923580129165358) (lf 1630279) (lf 1630279)) (node (lf 1071983720075411622) (lf 1080990362728530022) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342661) (lf 999903580276637708) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 3449251) (lf 114358739402766) (lf 1204363)) (node (lf 7046897705) (lf 1117018059967332359) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758518798) (lf 1026920777310126134) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507124990160) (lf 792716004433461270) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 13624254603) (lf 819750793317302279) (lf 999900282412793878) (lf 13624254603)) (node (lf 1080961229026295952) (lf 1026920777309929516) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 47834326425623) (lf 8855446073854818779212) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466033208) (lf 1022431475628900388) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 5838659603) (lf 100060793061381) (lf 7674638256163890004000) (lf 5838659603)) (node (lf 1564735) (lf 7527091332868290822190) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 126452159529046) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277089) (lf 1022438075651555408) (lf 3277089) (lf 3277089))) (node (node (lf 4228046863) (lf 126452897726542) (lf 828759095439196208) (lf 4228046863)) (node (lf 5436416071) (lf 1144014369366392884) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 747674510601535500) (lf 893027) (lf 893027)) (node (lf 3211601) (lf 5682272792713718054926) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1105927) (lf 3473791) (lf 8117288049742616723476) (lf 1105927)) (node (lf 26941055082509) (lf 1117024657037197317) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 9150566945342316298294) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13651122103079349665842) (lf 15234940950) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 81605370723237347941498886) (lf 1080959577006932014) (lf 114359276273686) (lf 81605370723237347941498886)) (node (lf 93091568007182266614972436) (lf 123151745400876) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711885001) (lf 1117004866096398412) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 91266445238310) (lf 2089087) (lf 2089087))) (node (node (lf 5972959257) (lf 1080963975053443126) (lf 999907979665391648) (lf 5972959257)) (node (lf 1564857) (lf 8486421103894734667822) (lf 1564857) (lf 1564857)) (node (lf 1013431976714764448) (lf 9371972930014716657754) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522863) (lf 1859688) (lf 3522863) (lf 3522863))) (node (node (lf 2886000675) (lf 123154362794070) (lf 999903583229427768) (lf 2886000675)) (node (lf 5302231115) (lf 8322138164) (lf 5302231115) (lf 5302231115)) (node (lf 2056431) (lf 1022398488803180558) (lf 2056431) (lf 2056431)) (node (lf 3473755) (lf 7305604285601620901902) (lf 3473755) (lf 3473755)))) (node (node (node (lf 204817) (lf 100064484048940) (lf 5903651740395191353366) (lf 204817)) (node (lf 97318524510375) (lf 139646433460229) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107619411) (lf 1035927978175676470) (lf 6107619411) (lf 6107619411)) (node (lf 9224480056518695862450) (lf 1022438072027676698) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436088337) (lf 112159112134708) (lf 720660609754202138) (lf 5436088337)) (node (lf 100617327796375) (lf 119855089664044) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 1117015860944044110) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 1022425979412856888) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 112159112216652) (lf 792723701350400036) (lf 14698111115)) (node (lf 13624713411) (lf 1144009971320143918) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1035951067919859808) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227961) (lf 720652913172807692) (lf 3227961) (lf 3227961))) (node (node (lf 1368103) (lf 1008926172358901850) (lf 8117504245614475083838) (lf 1368103)) (node (lf 42336231399437) (lf 1026943867054456884) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389500973) (lf 1022425976594284558) (lf 8389500973) (lf 8389500973)) (node (lf 3539301) (lf 7674584203072756809742) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3441009) (lf 855762001505796110) (lf 548875)) (node (lf 8486322024707362447494) (lf 1080987064797626464) (lf 118761215164496) (lf 8486322024707362447494)) (node (lf 8707854109071898132676) (lf 139646433460276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 936830092997951508) (lf 17114718439) (lf 17114718439))) (node (node (lf 1646761) (lf 136347495268357) (lf 87970996813846) (lf 1646761)) (node (lf 62125695672361) (lf 123151745187884) (lf 62125695672361) (lf 62125695672361)) (node (lf 16443285653) (lf 1117004865827684428) (lf 16443285653) (lf 16443285653)) (node (lf 7986667575) (lf 138003608764448) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 136348368306228) (lf 999920073890824218) (lf 14161207443)) (node (lf 12416639129) (lf 136347764326444) (lf 12416639129) (lf 12416639129)) (node (lf 1810637) (lf 1035947767908483158) (lf 1810637) (lf 1810637)) (node (lf 3195157) (lf 107759119654980) (lf 3195157) (lf 3195157))) (node (node (lf 1810581) (lf 1144026463994478597) (lf 14899511332) (lf 1810581)) (node (lf 56630687948871) (lf 9372026949020989390894) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 1144040757646032998) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293511) (lf 108861046964236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597587) (lf 3219847) (lf 120955809267726) (lf 1597587)) (node (lf 11879653541) (lf 1144039658134208517) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434573) (lf 100063880265782) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124760752) (lf 1022421579084578838) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 11476885643) (lf 95666437734446) (lf 7969849206241004863510) (lf 11476885643)) (node (lf 450611) (lf 100063880069164) (lf 450611) (lf 450611)) (node (lf 12618104419557713690646) (lf 8486529206778466173004) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905708437688) (lf 15235055652) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 83573018345606) (lf 100064484311094) (lf 96767761055776) (lf 83573018345606)) (node (lf 516143) (lf 8264961095818015064110) (lf 516143) (lf 516143)) (node (lf 1585320401054597152) (lf 136347764326486) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162407) (lf 13959454800) (lf 3162407) (lf 3162407))) (node (node (lf 1288063580033433614) (lf 136348368306254) (lf 7674728336952530599984) (lf 1288063580033433614)) (node (lf 5973286981) (lf 1008918473160097844) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 1022418279878557708) (lf 909387) (lf 909387)) (node (lf 3359063) (lf 6789077437138304417806) (lf 3359063) (lf 3359063)))) (node (node (node (lf 581639) (lf 95666437472263) (lf 7674638249566820237332) (lf 581639)) (node (lf 1433647) (lf 131949717749767) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 8486511180285328752694) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007251) (lf 1022407285701640218) (lf 2007251) (lf 2007251))) (node (node (lf 783705509597364358) (lf 1116988374025961518) (lf 120956346138646) (lf 783705509597364358)) (node (lf 34638441930775) (lf 8322138156) (lf 34638441930775) (lf 34638441930775)) (node (lf 1117015867454455960) (lf 125351037157454) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 210015244632126) (lf 1022421580829409328) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 12416393367) (lf 100063880069125) (lf 999913477223612448) (lf 12416393367)) (node (lf 12819308705) (lf 9371864819434403758126) (lf 12819308705) (lf 12819308705)) (node (lf 843875) (lf 9150666044325327929434) (lf 843875) (lf 843875)) (node (lf 3309873) (lf 999877191997177868) (lf 3309873) (lf 3309873))) (node (node (lf 12013854883) (lf 131950321729622) (lf 108863999754296) (lf 12013854883)) (node (lf 5302214667) (lf 125351037157428) (lf 5302214667) (lf 5302214667)) (node (lf 1859755) (lf 1022401787338113038) (lf 1859755) (lf 1859755)) (node (lf 3277149) (lf 84671925010446) (lf 3277149) (lf 3277149)))) (node (node (node (lf 598057) (lf 8926117932) (lf 7231817313704694988822) (lf 598057)) (node (lf 105015240155279) (lf 95661001654316) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794259) (lf 9372026953419035902006) (lf 1794259) (lf 1794259)) (node (lf 8121131061) (lf 15234973722) (lf 8121131061) (lf 8121131061))) (node (node (lf 11879456911) (lf 5771788293) (lf 91269800181786) (lf 11879456911)) (node (lf 7010591510958326464662) (lf 1080987063388209196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1080989262411497550) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 1022435875017654328) (lf 3547567) (lf 3547567))) (node (node (lf 1319067) (lf 1008918475643289676) (lf 828752498369429540) (lf 1319067)) (node (lf 1613893) (lf 9150566940944269787182) (lf 1613893) (lf 1613893)) (node (lf 1062975421309026468) (lf 1117015861212676192) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359035) (lf 8117306059743079727116) (lf 3359035) (lf 3359035))) (node (node (lf 56628540203047) (lf 1035947770123173978) (lf 120959030493246) (lf 56628540203047)) (node (lf 51132727140365) (lf 123153624596532) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676941) (lf 1022438071222370318) (lf 15906676941) (lf 15906676941)) (node (lf 3457383) (lf 747675610448707598) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 107761669537806) (lf 1138821)) (node (lf 3288670247) (lf 1144037459580928096) (lf 13959495760) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 8265060179407863906358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695729) (lf 9932922900) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1812045835) (lf 8321859589) (lf 91269531746326) (lf 1812045835)) (node (lf 11216124826914660876304) (lf 136347495333932) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1098997070428668052) (lf 8412697194487219961932) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 17114783975) (lf 16845635616) (lf 17114783975) (lf 17114783975))) (node (node (lf 1220629) (lf 8926494772) (lf 6493992592248802672672) (lf 1220629)) (node (lf 16711622825) (lf 95662746533934) (lf 16711622825) (lf 16711622825)) (node (lf 139653010940122) (lf 1144034160575987798) (lf 139653010940122) (lf 139653010940122)) (node (lf 3326229) (lf 1022431477910601798) (lf 3326229) (lf 3326229))) (node (node (lf 2214813711) (lf 9060401230) (lf 101166210285606) (lf 2214813711)) (node (lf 98531217821735768226848774) (lf 918834384642424884) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 1144050653250683000) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457357) (lf 118756651761676) (lf 3457357) (lf 3457357)))) (node (node (node (lf 106501) (lf 3441021) (lf 5903633724897170210836) (lf 106501)) (node (lf 1400875) (lf 1080990363466727526) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 1026920777310191670) (lf 53331750412305) (lf 53331750412305)) (node (lf 958547) (lf 972859989528608790) (lf 958547) (lf 958547))) (node (node (lf 9887797105876965343236) (lf 981880385204600878) (lf 999906879482658838) (lf 9887797105876965343236)) (node (lf 100067571941522) (lf 981896874993221676) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769431) (lf 9371972922318135263308) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905573990584) (lf 1022421580158320678) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1677910037) (lf 1008906381015384118) (lf 828750299346173984) (lf 1677910037)) (node (lf 69823216672815) (lf 9150404811357684154414) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025179345) (lf 8486511200076538052698) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 118754235932760) (lf 3375405) (lf 3375405))) (node (node (lf 1297089471455625232) (lf 9060712526) (lf 108863462883376) (lf 1297089471455625232)) (node (lf 7047159881) (lf 112158508154932) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 972854491970469900) (lf 614443) (lf 614443)) (node (lf 3490135) (lf 8117243010447808053262) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1630343) (lf 125353386082309) (lf 999903580813508628) (lf 1630343)) (node (lf 26941189316623) (lf 1144046255204073479) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353681) (lf 9371954895824997842998) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023635) (lf 828747000475746330) (lf 2023635) (lf 2023635))) (node (node (lf 1140973581) (lf 95666572329006) (lf 6493974574551758274586) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 131948912230444) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558296054712647706) (lf 1008926169741606990) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 1148555360443678942) (lf 1022431476434206768) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14563942553) (lf 1144014369366392837) (lf 999920074293477408) (lf 14563942553)) (node (lf 1450145) (lf 1116988373153202222) (lf 1450145) (lf 1450145)) (node (lf 1892579) (lf 9372063002007264231514) (lf 1892579) (lf 1892579)) (node (lf 3473717) (lf 999881590043754508) (lf 3473717) (lf 3473717))) (node (node (lf 88255274378863047984037892) (lf 136348502523990) (lf 120958627840056) (lf 88255274378863047984037892)) (node (lf 13758980235) (lf 139646433148980) (lf 13758980235) (lf 13758980235)) (node (lf 7584194661) (lf 747675610113163278) (lf 7584194661) (lf 7584194661)) (node (lf 3440993) (lf 7231844330904412749838) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1253511) (lf 119855693643820) (lf 999883789738131478) (lf 1253511)) (node (lf 105015105872015) (lf 1008901980485435436) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569875) (lf 112155958034508) (lf 14698569875) (lf 14698569875)) (node (lf 16712114405) (lf 792721501991600160) (lf 16712114405) (lf 16712114405))) (node (node (lf 14027071633) (lf 119855827861556) (lf 999900282681229338) (lf 14027071633)) (node (lf 9076653869361651826838) (lf 1035953265466703916) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057741) (lf 1080990361923141710) (lf 68725987057741) (lf 68725987057741)) (node (lf 3227913) (lf 882809987213590590) (lf 3227913) (lf 3227913))) (node (node (lf 14832328853) (lf 1026932874287022156) (lf 7674728330355460833316) (lf 14832328853)) (node (lf 11953940561512800755716) (lf 8486511175887282241582) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 57731273252903) (lf 1035953266943115364) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506491) (lf 91268860657676) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120685952419553286) (lf 1117012563415990362) (lf 108864805060676) (lf 88859811120685952419553286)) (node (lf 100344827939109294114947140) (lf 1117018059967332404) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8523751535) (lf 15234875406) (lf 8523751535) (lf 8523751535)) (node (lf 3260777) (lf 999895883829346318) (lf 3260777) (lf 3260777)))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 101164599672846) (lf 548869)) (node (lf 100617059360931) (lf 1144034160575987719) (lf 13154189380) (lf 100617059360931)) (node (lf 114912724082829) (lf 126452159529012) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 720657310883774484) (lf 7449927727) (lf 7449927727))) (node (node (lf 1384581) (lf 125351036813319) (lf 7010483406417541988374) (lf 1384581)) (node (lf 8781442908838841073806) (lf 95665833492524) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832836805) (lf 1117004865827618892) (lf 14832836805) (lf 14832836805)) (node (lf 8121147479) (lf 882793494539173920) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 125351036878855) (lf 104463939911706) (lf 1812111379)) (node (lf 66524279136309) (lf 1080990361923141676) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305051) (lf 131949717749838) (lf 15101305051) (lf 15101305051)) (node (lf 3195149) (lf 12751495230) (lf 3195149) (lf 3195149))) (node (node (lf 1319061) (lf 1117004865827602437) (lf 8117504231320823922724) (lf 1319061)) (node (lf 15369576645) (lf 1026916380874407982) (lf 15369576645) (lf 15369576645)) (node (lf 135805189808295) (lf 9372063007504822370404) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195205) (lf 7674674273965792755724) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204359) (lf 3375481) (lf 7969930266636251168782) (lf 1204359)) (node (lf 7046766629) (lf 1080989263820882020) (lf 14899970140) (lf 7046766629)) (node (lf 12322920481182758551622) (lf 9371864823832450269238) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488510795824) (lf 1022405086409916438) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722763) (lf 139646432804871) (lf 96767089967126) (lf 9597722763)) (node (lf 132503030849681) (lf 100061329932332) (lf 132503030849681) (lf 132503030849681)) (node (lf 65426915254343) (lf 9371927886321861476428) (lf 65426915254343) (lf 65426915254343)) (node (lf 66527500640313) (lf 1022421580024102948) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1253525) (lf 918834384642424837) (lf 90170691190816) (lf 1253525)) (node (lf 172627486654490) (lf 1116988373152989230) (lf 172627486654490) (lf 172627486654490)) (node (lf 53332555800657) (lf 1144037459110920278) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522847) (lf 13288366150) (lf 3522847) (lf 3522847))) (node (node (lf 1812127759) (lf 125353251864654) (lf 120957419880486) (lf 1812127759)) (node (lf 126457193447558) (lf 1080963973643681844) (lf 126457193447558) (lf 126457193447558)) (node (lf 108807751488355205487591464) (lf 1022401787203895308) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457359) (lf 7674512145478718750734) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1220741) (lf 3383707) (lf 6493974571253223391252) (lf 1220741)) (node (lf 11745452195) (lf 126452897906790) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192777) (lf 8265123229802647207990) (lf 62128917192777) (lf 62128917192777)) (node (lf 811091) (lf 82470352216086) (lf 811091) (lf 811091))) (node (node (lf 1171471) (lf 1035923580733145134) (lf 108861718052886) (lf 1171471)) (node (lf 64324987297813) (lf 112158508154924) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272265) (lf 9150666036628746534988) (lf 15101272265) (lf 15101272265)) (node (lf 208915598835804) (lf 1022431475763118118) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 3825410069) (lf 1035927978779656246) (lf 7969876233336327274528) (lf 3825410069)) (node (lf 17114325167) (lf 8043699246124900122670) (lf 17114325167) (lf 17114325167)) (node (lf 123709622460577) (lf 8855464095949909688410) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440943) (lf 15235514460) (lf 3440943) (lf 3440943))) (node (node (lf 15100813465) (lf 119855693643862) (lf 122057602695216) (lf 15100813465)) (node (lf 14564270277) (lf 126450682937396) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 9396051980) (lf 1941707) (lf 1941707)) (node (lf 3359067) (lf 6789095451536813932558) (lf 3359067) (lf 3359067)))) (node (node (node (lf 204805) (lf 95666437472300) (lf 999917874464882708) (lf 204805)) (node (lf 91277957943850287122169870) (lf 1144050653250650117) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1080987069898621072) (lf 9371972910223507357750) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1859795) (lf 1022431474957811738) (lf 1859795) (lf 1859795))) (node (node (lf 3288473613) (lf 100064484048948) (lf 7969714100451206758426) (lf 3288473613)) (node (lf 101717107859607) (lf 1026940568519524396) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 1026943867054456910) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162371) (lf 16845766704) (lf 3162371) (lf 3162371))) (node (node (lf 221195) (lf 112155421147143) (lf 7305658340891777351716) (lf 221195)) (node (lf 5033746499) (lf 1080959575597432878) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076773038304280644) (lf 9371972933313251541088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473719) (lf 7674566187574735667212) (lf 3473719) (lf 3473719))) (node (node (lf 1026913085091496068) (lf 139646903238742) (lf 999907981678657598) (lf 1026913085091496068)) (node (lf 51132727140427) (lf 1117012562409111604) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315693645) (lf 855762001170251790) (lf 7315693645) (lf 7315693645)) (node (lf 3424613) (lf 87970459942926) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548871) (lf 3285391) (lf 7969849201842958352398) (lf 548871)) (node (lf 6715398561535624495238) (lf 1026943869403299936) (lf 14899789894) (lf 6715398561535624495238)) (node (lf 130306960662733) (lf 1144046255204073524) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194343) (lf 1022418280415428628) (lf 16175194343) (lf 16175194343))) (node (node (lf 1646737) (lf 131950321729580) (lf 8117288050842128351254) (lf 1646737)) (node (lf 1450033) (lf 5234917420) (lf 1450033) (lf 1450033)) (node (lf 14564237461) (lf 1008918473160179788) (lf 14564237461) (lf 14564237461)) (node (lf 8523800631) (lf 972865487086747680) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 131950321729588) (lf 999913476820959258) (lf 10403094675)) (node (lf 11511308765289750265880) (lf 1117024657037197356) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101305037) (lf 139646433460302) (lf 15101305037) (lf 15101305037)) (node (lf 3326221) (lf 1022431477776384068) (lf 3326221) (lf 3326221))) (node (node (lf 1810593) (lf 112159112527948) (lf 999920074561912868) (lf 1810593)) (node (lf 47834058006599) (lf 9371981913024715604014) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108012517094375590) (lf 9372026979807314968678) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162439) (lf 104463000387596) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3473785) (lf 999917874062229518) (lf 1335435)) (node (lf 11342766245) (lf 1117018060974129252) (lf 11342766245) (lf 11342766245)) (node (lf 12322920480632667160590) (lf 1035927976699084854) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507124990128) (lf 1022413882503069718) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10403045515) (lf 819750798753185838) (lf 828744801788035094) (lf 10403045515)) (node (lf 1466419) (lf 1035927976698888236) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 9150593979034708475980) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775325369) (lf 1022435873675477028) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838921751) (lf 100064484245558) (lf 8117360113933724549152) (lf 5838921751)) (node (lf 4228309039) (lf 819750794927980590) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401323098192) (lf 1117024657037197398) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3293473) (lf 122059750137936) (lf 3293473) (lf 3293473))) (node (node (lf 1288063580436119574) (lf 131950321729614) (lf 101166881374256) (lf 1288063580436119574)) (node (lf 5973286983) (lf 112155421147188) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 1022408384273760268) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 5903633721598635327502) (lf 3244369) (lf 3244369)))) (node (node (node (lf 122887) (lf 3506559) (lf 999887088138846228) (lf 122887)) (node (lf 11068532859376786292772) (lf 1117024657037197319) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 101553901350691461164236816) (lf 981884782647132214) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023669) (lf 720660609418657818) (lf 2023669) (lf 2023669))) (node (node (lf 96216999387275) (lf 1080959575597105159) (lf 999917874599100438) (lf 96216999387275)) (node (lf 11363716796102272647188) (lf 125351037091884) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16711884953) (lf 9372062994310682837068) (lf 16711884953) (lf 16711884953)) (node (lf 210015244697710) (lf 124805710676006) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 5973155865) (lf 1080963973643681799) (lf 891800694129475616) (lf 5973155865)) (node (lf 1564849) (lf 8855355985369596788782) (lf 1564849) (lf 1564849)) (node (lf 1013431976714698912) (lf 8855473103149164445786) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3211569) (lf 5903597691702104670220) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 125353251864662) (lf 104465953177656) (lf 11208532131)) (node (lf 6107537483) (lf 139646433083444) (lf 6107537483) (lf 6107537483)) (node (lf 1958091) (lf 675618016075104270) (lf 1958091) (lf 1958091)) (node (lf 3490139) (lf 7674539167076483022862) (lf 3490139) (lf 3490139)))) (node (node (node (lf 335889) (lf 100059182366727) (lf 6493947550754970746902) (lf 335889)) (node (lf 97318524510351) (lf 139646903238780) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839151171) (lf 9371981917422762115126) (lf 5839151171) (lf 5839151171)) (node (lf 2007157) (lf 138003608715290) (lf 2007157) (lf 2007157))) (node (node (lf 5436219409) (lf 5234917381) (lf 87971265249306) (lf 5436219409)) (node (lf 105015642742935) (lf 1144034160575987756) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029609626) (lf 123153624596558) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3416479) (lf 936849884207251512) (lf 3416479) (lf 3416479))) (node (node (lf 119857170497674) (lf 112155958018055) (lf 96768029491236) (lf 119857170497674)) (node (lf 13624729795) (lf 8265123225404600696878) (lf 13624729795) (lf 13624729795)) (node (lf 130307497435301) (lf 9371981940512506298464) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277113) (lf 87970325725196) (lf 3277113) (lf 3277113))) (node (node (lf 56628003282983) (lf 1026940570734198874) (lf 999913479236878398) (lf 56628003282983)) (node (lf 51132458688525) (lf 1035951066443415604) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315497005) (lf 936826794463068174) (lf 7315497005) (lf 7315497005)) (node (lf 3359079) (lf 738668411193950222) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 104463134605326) (lf 286739)) (node (lf 8486322024707295297670) (lf 1080987063388209159) (lf 999920077514702928) (lf 8486322024707295297670)) (node (lf 8117504253868195217548) (lf 918834384776822838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 1022431474555158548) (lf 16040911023) (lf 16040911023))) (node (node (lf 7379454317793767374980) (lf 136348368306220) (lf 999889287296352278) (lf 7379454317793767374980)) (node (lf 62125695672337) (lf 125351036878892) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098999269854691524) (lf 112158508236876) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17114800375) (lf 87967910354976) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013756563) (lf 136347495333895) (lf 120956614574106) (lf 12013756563)) (node (lf 16711622839) (lf 1144050653250650156) (lf 16711622839) (lf 16711622839)) (node (lf 140202833862875) (lf 1080983764853276758) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227925) (lf 124807723941956) (lf 3227925) (lf 3227925))) (node (node (lf 1810573) (lf 1144026464464650316) (lf 11006705700) (lf 1810573)) (node (lf 98530627489893313900199942) (lf 1116988373421981742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 1117024657305698416) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342663) (lf 936825695286984716) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 3375485) (lf 122055320993806) (lf 1597603)) (node (lf 12416524453) (lf 1144039658604183652) (lf 12416524453) (lf 12416524453)) (node (lf 44535523155985) (lf 1144014369366589494) (lf 44535523155985) (lf 44535523155985)) (node (lf 132506990543024) (lf 882787996981035030) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 13624369291) (lf 95666571952174) (lf 999903580947726358) (lf 13624369291)) (node (lf 417827) (lf 1144014369366392876) (lf 417827) (lf 417827)) (node (lf 12618104419007622332438) (lf 8855464088253328293964) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1121531563521802424) (lf 1022413883576811558) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 100065759912070) (lf 100064618528822) (lf 7969822190140798730272) (lf 100065759912070)) (node (lf 8523341871) (lf 8412535048407959912494) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212121) (lf 1144050653250650198) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227943) (lf 15235416144) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 136348502523982) (lf 107763951239216) (lf 1318945)) (node (lf 7047028805) (lf 1026932871938015284) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 1022421578413490188) (lf 909355) (lf 909355)) (node (lf 3408215) (lf 7010438366023221690382) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1171591) (lf 9060122629) (lf 96766955749396) (lf 1171591)) (node (lf 26941189349415) (lf 131950456045680) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085556881) (lf 8855446061760190873654) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007219) (lf 1022408385213284378) (lf 2007219) (lf 2007219))) (node (node (lf 95667176464518) (lf 1116988374160179246) (lf 122055857864726) (lf 95667176464518)) (node (lf 31339772698647) (lf 139646433083436) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 131948912230478) (lf 1794139) (lf 1794139)) (node (lf 1720444884563640382) (lf 882802290632196144) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14563877015) (lf 100064484622390) (lf 114359947362336) (lf 14563877015)) (node (lf 12819243169) (lf 1008901980485697582) (lf 12819243169) (lf 12819243169)) (node (lf 811075) (lf 1080983765658763354) (lf 811075) (lf 811075)) (node (lf 3375413) (lf 78074720927756) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 131950455947350) (lf 114361557975096) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 131948912230452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1663147) (lf 1022405085873045518) (lf 1663147) (lf 1663147)) (node (lf 3318163) (lf 6493974567954688507918) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869320014184452) (lf 9060335660) (lf 7674539171474529533974) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 819750793317302316) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728707) (lf 1116992771468492854) (lf 1728707) (lf 1728707)) (node (lf 8389566565) (lf 738678306463055904) (lf 8389566565) (lf 8389566565))) (node (node (lf 14026940559) (lf 8926183476) (lf 7010555466210603302938) (lf 14026940559)) (node (lf 9076653869361651925158) (lf 1117015860944044076) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817037) (lf 1117018059967332430) (lf 53332555817037) (lf 53332555817037)) (node (lf 3383707) (lf 101162049888312) (lf 3383707) (lf 3383707))) (node (node (lf 14832378011) (lf 1026932871938015237) (lf 101166076067876) (lf 14832378011)) (node (lf 55530505183301) (lf 981880384600621102) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099004218327990436) (lf 9372063005305799114848) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391803) (lf 999889286625263628) (lf 3391803) (lf 3391803))) (node (node (lf 88858040197222780681601030) (lf 1080983766262743130) (lf 122058542219326) (lf 88858040197222780681601030)) (node (lf 51132458639373) (lf 1144037459110920244) (lf 51132458639373) (lf 51132458639373)) (node (lf 131957302001868) (lf 138003608616974) (lf 131957302001868) (lf 131957302001868)) (node (lf 3506535) (lf 91268994875406) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 7674737325460087685134) (lf 1204357)) (node (lf 3825541159) (lf 1144037459110920199) (lf 999920078051573848) (lf 3825541159)) (node (lf 8707854109071898083468) (lf 8412634131997808754742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722499121) (lf 15234924564) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2885787659) (lf 8926494764) (lf 6789194535126662774806) (lf 2885787659)) (node (lf 11879702697) (lf 8321925164) (lf 11879702697) (lf 11879702697)) (node (lf 1098999269451923604) (lf 8486484170782192386124) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17114783927) (lf 1022408385884373028) (lf 17114783927) (lf 17114783927))) (node (node (lf 1243006692703223812) (lf 9060712500) (lf 6789140497428692369440) (lf 1243006692703223812)) (node (lf 16711622809) (lf 95663283404846) (lf 16711622809) (lf 16711622809)) (node (lf 139653010940122) (lf 1026943867054456918) (lf 139653010940122) (lf 139653010940122)) (node (lf 3162391) (lf 1022435875957178438) (lf 3162391) (lf 3162391))) (node (node (lf 4228128795) (lf 119855693643854) (lf 104464745218086) (lf 4228128795)) (node (lf 109964519030918) (lf 100060793061428) (lf 109964519030918) (lf 109964519030918)) (node (lf 66527500738601) (lf 138001863434308) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490125) (lf 120955675049996) (lf 3490125) (lf 3490125)))) (node (node (node (lf 172037) (lf 3473789) (lf 6789077440436839301140) (lf 172037)) (node (lf 3154485291) (lf 1117019160351539302) (lf 3154485291) (lf 3154485291)) (node (lf 62127843434513) (lf 1035927976699150390) (lf 62127843434513) (lf 62127843434513)) (node (lf 958515) (lf 1022435872735952918) (lf 958515) (lf 958515))) (node (node (lf 9887797121270329483268) (lf 981880385338818606) (lf 107762206408726) (lf 9887797121270329483268)) (node (lf 31339638579237) (lf 1008918473160097836) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348761) (lf 8855473095452583051340) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089211) (lf 882796793074057254) (lf 2089211) (lf 2089211))) (node (node (lf 2214797335) (lf 1008906378532012039) (lf 101165807632416) (lf 2214797335)) (node (lf 8523341879) (lf 819750798014988334) (lf 8523341879) (lf 8523341879)) (node (lf 123710025179297) (lf 8855446081551400173658) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440941) (lf 124809066119256) (lf 3440941) (lf 3440941))) (node (node (lf 1319065) (lf 139646433083397) (lf 114361021104176) (lf 1319065)) (node (lf 13490512069) (lf 1144026463994478644) (lf 13490512069) (lf 13490512069)) (node (lf 13355938164704931299370) (lf 1022435872064864268) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3178841) (lf 999881590177972238) (lf 3178841) (lf 3178841)))) (node (node (node (lf 139271) (lf 126452897726469) (lf 104463537258516) (lf 139271)) (node (lf 34637904994319) (lf 1144046255808168048) (lf 34637904994319) (lf 34637904994319)) (node (lf 1080987069898653896) (lf 8486529194683838267446) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 2023603) (lf 1022418280818081818) (lf 2023603) (lf 2023603))) (node (node (lf 2214731791) (lf 1144009971319816197) (lf 6789122479731647971354) (lf 2214731791)) (node (lf 93696104730989123407757334) (lf 136347495612460) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1558296054712582170) (lf 1080983764853276750) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 1148555360443678910) (lf 1022435874480783408) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14564139161) (lf 1144014369836744758) (lf 120957017227296) (lf 14564139161)) (node (lf 12416589985) (lf 95665833754670) (lf 12416589985) (lf 12416589985)) (node (lf 1859779) (lf 1144034160576266330) (lf 1859779) (lf 1859779)) (node (lf 3522869) (lf 82472767504396) (lf 3522869) (lf 3522869))) (node (node (lf 88255274414891845003001860) (lf 8322203653) (lf 122058139566136) (lf 88255274414891845003001860)) (node (lf 14698504387) (lf 1008926169741606964) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 1022408384407977998) (lf 8389533805) (lf 8389533805)) (node (lf 3490145) (lf 7674566188674247294990) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1384583) (lf 119855827861548) (lf 693636812966674454) (lf 1384583)) (node (lf 131403384938639) (lf 1026916379263352876) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832836819) (lf 981896874993238092) (lf 14832836819) (lf 14832836819)) (node (lf 2040053) (lf 1022413883174158368) (lf 2040053) (lf 2040053))) (node (node (lf 14027202705) (lf 123154228576308) (lf 101165404979226) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 1080989262411497516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567305453124927564) (lf 1117019159478976590) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 3260681) (lf 1022425979815510078) (lf 3260681) (lf 3260681))) (node (node (lf 1269901) (lf 1035940073407561804) (lf 8117450188125295378468) (lf 1269901)) (node (lf 13758931139) (lf 8855446057362144362542) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 9371981942711529554020) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 7674638245168773726220) (lf 3522875) (lf 3522875))) (node (node (lf 96218610196643) (lf 119855089664005) (lf 936856481612562500) (lf 96218610196643)) (node (lf 100344827885064449117683724) (lf 125352647884852) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584211023) (lf 16845488142) (lf 7584211023) (lf 7584211023)) (node (lf 3309929) (lf 792711606722494478) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 90119) (lf 3457387) (lf 7231979438893234110478) (lf 90119)) (node (lf 127005338427555) (lf 1144034161180262490) (lf 114362497499206) (lf 127005338427555)) (node (lf 121510062301381) (lf 1144040757645852724) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735119) (lf 1022405086275698708) (lf 8523735119) (lf 8523735119))) (node (node (lf 1646725) (lf 126450682658821) (lf 7231844335302459260950) (lf 1646725)) (node (lf 8781505959783715651726) (lf 1144009971319816236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443482329) (lf 112158508171340) (lf 16443482329) (lf 16443482329)) (node (lf 8121147447) (lf 1022424878290599968) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 126450682724357) (lf 999907979262738458) (lf 5570207763)) (node (lf 66524279119913) (lf 1117019159478976556) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853197) (lf 1144046255204073550) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 15235268670) (lf 3244301) (lf 3244301))) (node (node (lf 14832378005) (lf 1117004866700378188) (lf 114360215797796) (lf 14832378005)) (node (lf 15369609413) (lf 9371972905825460846638) (lf 15369609413) (lf 15369609413)) (node (lf 1108016365720846534) (lf 1144039658134405220) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3227973) (lf 101164465455116) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335431) (lf 3408249) (lf 8117504219226196017166) (lf 1335431)) (node (lf 3825606697) (lf 1117018059967332357) (lf 14764802140) (lf 3825606697)) (node (lf 100949364581849158054887438) (lf 981884780365332534) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507191877809) (lf 1022407285433204758) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403029131) (lf 95666437521454) (lf 7674674279463350894614) (lf 10403029131)) (node (lf 16174686377) (lf 981884780365135916) (lf 16174686377) (lf 16174686377)) (node (lf 48934106488855) (lf 8412724216084984234060) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 1022425978070679588) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1237015) (lf 918834388467810358) (lf 91270202834976) (lf 1237015)) (node (lf 172626681348122) (lf 95665833541678) (lf 172626681348122) (lf 172626681348122)) (node (lf 53332555800609) (lf 1035953265466703958) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211553) (lf 15235334214) (lf 3211553) (lf 3211553))) (node (node (lf 4228079639) (lf 125353386082382) (lf 14899527718) (lf 4228079639)) (node (lf 1646665) (lf 1116992771199516724) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 1022405085738827788) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490127) (lf 666610817155891214) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1351813) (lf 3408255) (lf 6789122476433113088020) (lf 1351813)) (node (lf 11745452171) (lf 1144040758115811430) (lf 11745452171) (lf 11745452171)) (node (lf 101553310987325458780586000) (lf 8412697182392592056374) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 124804636934166) (lf 811059) (lf 811059))) (node (node (lf 5301723147) (lf 1035923580867362862) (lf 7969930271034297679894) (lf 5301723147)) (node (lf 11363716797751741530148) (lf 1144026463994478636) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711950553) (lf 1080976069077368908) (lf 16711950553) (lf 16711950553)) (node (lf 208915598770268) (lf 1022435873809694758) (lf 208915598770268) (lf 208915598770268))) (node (node (lf 5972893717) (lf 1035927978913873974) (lf 999906880153747488) (lf 5972893717)) (node (lf 140200551833775) (lf 8265060175009817395246) (lf 140200551833775) (lf 140200551833775)) (node (lf 1013431976714764496) (lf 9150612001129799385178) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457327) (lf 1859806) (lf 3457327) (lf 3457327))) (node (node (lf 15100813457) (lf 119855827861590) (lf 14899609648) (lf 15100813457)) (node (lf 14564335817) (lf 131948912164916) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 15234859020) (lf 1941675) (lf 1941675)) (node (lf 3391835) (lf 7010456380421731205134) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335877) (lf 8925904940) (lf 14899380244) (lf 335877)) (node (lf 91277957943850287122137102) (lf 1144050653720461432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8855446076609772716176) (lf 8855473083357955145782) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1859763) (lf 972862188551864346) (lf 1859763) (lf 1859763))) (node (node (lf 5435957261) (lf 100064618266676) (lf 8117288053041151606810) (lf 5435957261)) (node (lf 105015642841255) (lf 1080983764853276716) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 1035951066443415630) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195139) (lf 1022421581366280248) (lf 3195139) (lf 3195139))) (node (node (lf 745499) (lf 112159246368844) (lf 6789194542823244169252) (lf 745499)) (node (lf 97322144410151951708749891) (lf 1116988373153267758) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280612) (lf 8855473106447699329120) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522871) (lf 8117288045344570212364) (lf 3522871) (lf 3522871))) (node (node (lf 125355399856260) (lf 139647037456470) (lf 108864402407486) (lf 125355399856260)) (node (lf 44535388921869) (lf 119855089664052) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 882783598934523918) (lf 7315693613) (lf 7315693613)) (node (lf 3457381) (lf 6125057700878335901710) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 8117423154432903200782) (lf 155659)) (node (lf 8486285992611741450374) (lf 1035951068523839584) (lf 13288407110) (lf 8486285992611741450374)) (node (lf 130306155323533) (lf 136347764326452) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114734831) (lf 1022421578950361108) (lf 17114734831) (lf 17114734831))) (node (node (lf 1384601) (lf 131948911886343) (lf 999887088273063958) (lf 1384601)) (node (lf 26941189365777) (lf 5771788332) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443449493) (lf 1035940071327055948) (lf 16443449493) (lf 16443449493)) (node (lf 7986798679) (lf 1022435873407041568) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 131950455947316) (lf 114359544709146) (lf 10403111059)) (node (lf 11511308765289616048152) (lf 131949717749804) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843421) (lf 1008926169741606998) (lf 1843421) (lf 1843421)) (node (lf 3162383) (lf 972885278296047684) (lf 3162383) (lf 3162383))) (node (node (lf 1220749) (lf 112158508154887) (lf 990882084955062308) (lf 1220749)) (node (lf 56630151028807) (lf 9150666020136072118318) (lf 56630151028807) (lf 56630151028807)) (node (lf 9076870067985174806694) (lf 1117019159747559526) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3227975) (lf 107761535320076) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597579) (lf 3539321) (lf 118756785979406) (lf 1597579)) (node (lf 11879653543) (lf 125352647884805) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 1080963973643878454) (lf 1712209) (lf 1712209)) (node (lf 1085498367919390896) (lf 828744801452490774) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11476787339) (lf 918829990421299246) (lf 101165136543766) (lf 11476787339)) (node (lf 3691421747) (lf 1080963973643681836) (lf 3691421747) (lf 3691421747)) (node (lf 12618104419557713788998) (lf 1008918475039309900) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905641107641) (lf 90166933610532) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84023517546404981246148614) (lf 100064618463286) (lf 999895885037305888) (lf 84023517546404981246148614)) (node (lf 516151) (lf 819750795464851502) (lf 516151) (lf 516151)) (node (lf 1585320401323098144) (lf 131949717749846) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3227941) (lf 124809469624400) (lf 3227941) (lf 3227941))) (node (node (lf 1288063580436119566) (lf 131950455947342) (lf 999903582692556848) (lf 1288063580436119566)) (node (lf 7047028807) (lf 112155958018100) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 1022413881831981068) (lf 892971) (lf 892971)) (node (lf 3260753) (lf 6124994650483552600078) (lf 3260753) (lf 3260753)))) (node (node (node (lf 188423) (lf 3539327) (lf 720657311219318804) (lf 188423)) (node (lf 90673421184014633310388236) (lf 131949717749765) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123709085556937) (lf 9371927874227233570870) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056437) (lf 1022405086678351898) (lf 2056437) (lf 2056437))) (node (node (lf 783705509597364358) (lf 1080959577141149742) (lf 118757322850326) (lf 783705509597364358)) (node (lf 1499191) (lf 126450682937388) (lf 1499191) (lf 1499191)) (node (lf 136904298930377) (lf 1144026463994871884) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884563640382) (lf 15235072038) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10268893333) (lf 1080963975187660854) (lf 108862389141536) (lf 10268893333)) (node (lf 1564833) (lf 9150503890549486485550) (lf 1564833) (lf 1564833)) (node (lf 1013430876934635680) (lf 1035947769384976474) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3244337) (lf 6493893502061884063756) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 125353386082390) (lf 999907981276004408) (lf 11476967587)) (node (lf 5302214723) (lf 119852807929908) (lf 5302214723) (lf 5302214723)) (node (lf 1958059) (lf 1022399588314824718) (lf 1958059) (lf 1958059)) (node (lf 3539291) (lf 8117261024846317568014) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598033) (lf 112159112134700) (lf 6789095455934860443670) (lf 598033)) (node (lf 105015240155303) (lf 139646433460231) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839151123) (lf 9150666024534118629430) (lf 5839151123) (lf 5839151123)) (node (lf 8389599349) (lf 84669375471642) (lf 8389599349) (lf 8389599349))) (node (node (lf 9731956877) (lf 8926117940) (lf 90170288537626) (lf 9731956877)) (node (lf 135802505322647) (lf 1026943867054456876) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224362949183415074970) (lf 1144037459110920270) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3482023) (lf 1022431476971077688) (lf 3482023) (lf 3482023))) (node (node (lf 10805797013) (lf 981896877879017548) (lf 7674674287159932289060) (lf 10805797013)) (node (lf 14161600707) (lf 8412697177994545545262) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260036) (lf 9150666047623862812768) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309881) (lf 7231862344203410636812) (lf 3309881) (lf 3309881))) (node (node (lf 56628003266595) (lf 1026940570868416602) (lf 114361960628286) (lf 56628003266595)) (node (lf 51132727140421) (lf 1080987063388209204) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177957) (lf 1022431474152505358) (lf 16175177957) (lf 16175177957)) (node (lf 3408231) (lf 90169483231246) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 7674728318260832927758) (lf 548883)) (node (lf 1384489) (lf 123154228805728) (lf 120960238452816) (lf 1384489)) (node (lf 8707800064226900869260) (lf 918834385313693750) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718383) (lf 1022435872601735188) (lf 17114718383) (lf 17114718383))) (node (node (lf 1138699) (lf 136347495268359) (lf 90170020102166) (lf 1138699)) (node (lf 11215841098488869093392) (lf 126450682724396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 990910679371776148) (lf 1144026463994560588) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16712130791) (lf 124805308022816) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 136348502523956) (lf 14899429402) (lf 14161240211)) (node (lf 136901614297257) (lf 139646433460268) (lf 136901614297257) (lf 136901614297257)) (node (lf 139653010940122) (lf 1117012562409111638) (lf 139653010940122) (lf 139653010940122)) (node (lf 3277077) (lf 13154148420) (lf 3277077) (lf 3277077))) (node (node (lf 990879889287708812) (lf 1144026464598868044) (lf 792724800862027814) (lf 990879889287708812)) (node (lf 98531217785703672605851654) (lf 9372062977818008420398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 9372063014101892137072) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342667) (lf 114358605185036) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 14899331086) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 1144039658738401380) (lf 12416589993) (lf 12416589993)) (node (lf 53331750412361) (lf 981884780365398070) (lf 53331750412361) (lf 53331750412361)) (node (lf 974965) (lf 1022425977131155478) (lf 974965) (lf 974965))) (node (node (lf 7453250302387237781643) (lf 95666437799982) (lf 855766399552307222) (lf 7453250302387237781643)) (node (lf 12282388643) (lf 112155421147180) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 9150611993433217990732) (lf 1777753) (lf 1777753)) (node (lf 1121531563521802424) (lf 828753597545512998) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 100065692762246) (lf 981884783251111990) (lf 8117396142730743578656) (lf 100065692762246)) (node (lf 1040447) (lf 8486322024702932336686) (lf 1040447) (lf 1040447)) (node (lf 123710025212113) (lf 139646433460310) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260711) (lf 1022438076188426328) (lf 3260711) (lf 3260711))) (node (node (lf 6509830169) (lf 8322138117) (lf 999907980739133488) (lf 6509830169)) (node (lf 5973352521) (lf 1080976068271767604) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 1022425976460066828) (lf 811083) (lf 811083)) (node (lf 3424599) (lf 7231799294908138962958) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 100064618266629) (lf 7969822183543728963604) (lf 1237127)) (node (lf 26941189349391) (lf 1144046255204073477) (lf 26941189349391) (lf 26941189349391)) (node (lf 132505178579089) (lf 9150593966940080570422) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056439) (lf 792718203456716826) (lf 2056439) (lf 2056439))) (node (node (lf 95667109314694) (lf 95665833492485) (lf 14899396630) (lf 95667109314694)) (node (lf 34638307581975) (lf 123151745466412) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 136347495612494) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310257855) (lf 1022425978875985968) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14563877013) (lf 100063880069127) (lf 999917875270189088) (lf 14563877013)) (node (lf 1515697) (lf 1026916379263615022) (lf 1515697) (lf 1515697)) (node (lf 811043) (lf 9372026973210245202010) (lf 811043) (lf 811043)) (node (lf 3391797) (lf 6051198665889813790732) (lf 3391797) (lf 3391797))) (node (node (lf 55528894341157) (lf 136347495612421) (lf 999917876880801848) (lf 55528894341157)) (node (lf 13758980291) (lf 136347495612468) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 738668410858405902) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375457) (lf 6789122473134578204686) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1106053) (lf 8926183468) (lf 7969687076654419230742) (lf 1106053)) (node (lf 96218744414351) (lf 95662746484780) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728659) (lf 9372062982216054931510) (lf 1728659) (lf 1728659)) (node (lf 8389566517) (lf 1022407286104293408) (lf 8389566517) (lf 8389566517))) (node (node (lf 11879456909) (lf 9060401204) (lf 999895884634652698) (lf 11879456909)) (node (lf 9076653869361651925142) (lf 123153624596524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 125352647884878) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178761) (lf 124806918635576) (lf 3178761) (lf 3178761))) (node (node (lf 10403094669) (lf 1026932874152804428) (lf 999903581887250468) (lf 10403094669)) (node (lf 11953832472922519257092) (lf 9371927869829187059758) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9003074083391570215076) (lf 1144037459111149664) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440955) (lf 90169349013516) (lf 3440955) (lf 3440955))) (node (node (lf 88859811084653856798556166) (lf 1117012562409111557) (lf 14899724350) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 1035953265466703924) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 124804100063246) (lf 1957999) (lf 1957999)) (node (lf 3539303) (lf 6789194530728616263694) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 999907978457432078) (lf 1335429)) (node (lf 7046766631) (lf 1144037459715145824) (lf 120960775323736) (lf 7046766631)) (node (lf 44535523106831) (lf 8855355989767643299894) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 693636812631130134) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5033271307) (lf 9060712492) (lf 7010555464011580047382) (lf 5033271307)) (node (lf 132503030849705) (lf 139646432870444) (lf 132503030849705) (lf 132503030849705)) (node (lf 1098999269854576788) (lf 8855419052257054507084) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577781943) (lf 1022413883442593828) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836929063844724740) (lf 139646432870405) (lf 7969732118148251156512) (lf 10182836929063844724740)) (node (lf 1116994424628641944) (lf 1008901980485484590) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 17047486687) (lf 1035951066443415638) (lf 17047486687) (lf 17047486687)) (node (lf 3326231) (lf 1022438074980466758) (lf 3326231) (lf 3326231))) (node (node (lf 2214780943) (lf 119855827861582) (lf 108862791794726) (lf 2214780943)) (node (lf 1035937878814244998) (lf 981884780365135924) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642313) (lf 1022395190134030348) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359055) (lf 14899314700) (lf 3359055) (lf 3359055)))) (node (node (node (lf 303109) (lf 3506557) (lf 999881590580625428) (lf 303109)) (node (lf 368683) (lf 1117019160485757030) (lf 368683) (lf 368683)) (node (lf 62127843418185) (lf 1080963973643943990) (lf 62127843418185) (lf 62127843418185)) (node (lf 974947) (lf 1022438071759241238) (lf 974947) (lf 974947))) (node (node (lf 13758472331) (lf 1008901982968873006) (lf 7969885235038023893014) (lf 13758472331)) (node (lf 31339638464533) (lf 1026932871938015276) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691792317210438467608) (lf 9150621000632472748108) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056411) (lf 1022424878693253158) (lf 2056411) (lf 2056411))) (node (node (lf 3825410071) (lf 1008906381149601846) (lf 7969849211738563002400) (lf 3825410071)) (node (lf 8523341871) (lf 9371765740242601426990) (lf 8523341871) (lf 8523341871)) (node (lf 123710025113761) (lf 9150593986731289870426) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 14496325720) (lf 3457325) (lf 3457325))) (node (node (lf 1319057) (lf 139646903238734) (lf 999917876343930928) (lf 1319057)) (node (lf 14027399367) (lf 5772001332) (lf 14027399367) (lf 14027399367)) (node (lf 1958125) (lf 1022438071088152588) (lf 1958125) (lf 1958125)) (node (lf 3227993) (lf 82472901722126) (lf 3227993) (lf 3227993)))) (node (node (node (lf 204807) (lf 136348368306183) (lf 7969885233938512265236) (lf 204807)) (node (lf 34637770711055) (lf 136347764326405) (lf 34637770711055) (lf 34637770711055)) (node (lf 1008921229187940496) (lf 8855464076158700388406) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056419) (lf 882790196004290586) (lf 2056419) (lf 2056419))) (node (node (lf 3288473615) (lf 1144009971790233646) (lf 7010483408616565243930) (lf 3288473615)) (node (lf 93696104730988573316399126) (lf 8322203692) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765561280206010400794) (lf 1117012562409111630) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1148555360443547838) (lf 124806381764656) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7969822190145161576596) (lf 1144014369366392839) (lf 122056528953376) (lf 7969822190145161576596)) (node (lf 104465954111648) (lf 1144009971320078382) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859747) (lf 8486529217773582450784) (lf 1859747) (lf 1859747)) (node (lf 3359031) (lf 6051252709085342334988) (lf 3359031) (lf 3359031))) (node (node (lf 125905424130211) (lf 8926494806) (lf 14899675192) (lf 125905424130211)) (node (lf 14698504331) (lf 1026940568519524404) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 1022413881966198798) (lf 7584194637) (lf 7584194637)) (node (lf 3514795) (lf 8117288046444081840142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646727) (lf 123154228576300) (lf 84672461881366) (lf 1646727)) (node (lf 131404458745999) (lf 1035923578652311596) (lf 131404458745999) (lf 131404458745999)) (node (lf 14564352197) (lf 1026932871938031692) (lf 14564352197) (lf 14564352197)) (node (lf 2007269) (lf 828750299010629664) (lf 2007269) (lf 2007269))) (node (node (lf 7674638256168252850316) (lf 123154362794036) (lf 7969849208440028119066) (lf 7674638256168252850316)) (node (lf 1515577) (lf 1117018059967332396) (lf 1515577) (lf 1515577)) (node (lf 1567320846489067610) (lf 126452159529038) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3293449) (lf 936853182742134846) (lf 3293449) (lf 3293449))) (node (node (lf 14832328845) (lf 1035940073541779532) (lf 999906880422182948) (lf 14832328845)) (node (lf 15369543875) (lf 9150593962542034059310) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 1080989263216902244) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3350935) (lf 8117360102938608271372) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 119855693922394) (lf 114362363281476) (lf 100617059377319)) (node (lf 100344827939109294114947084) (lf 1144039658134208564) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584210991) (lf 1022399588717477908) (lf 7584210991) (lf 7584210991)) (node (lf 3342697) (lf 96766553096206) (lf 3342697) (lf 3342697)))))))
set_option maxRecDepth 524288 in
private def p33001 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc441587a2a72b19ec2b75393902e1f9a9c8c8230df601d29b2d36500e94e3e3f2882b10754e360a9809484df09bc107471d90621c729c5c4d10129206e41c881b0c954e2627b926ea6d74dac03a471390661c4a94fc4f919611c16382929f05354e1e9b986f8a70b1ca40dd538385aa22b23b5c76b0e9d4e0622d80948eeb1d8441c877506414dfe15882b317514df636a82db10924dee4158762a6f319e49bbc82b26eb2074325475790721d5a3dfc8230f7d1c3e418870ea5a31a3c25792d10af94dce4198704a6e303ec04a536f8726269a4f7c9ef13da02529b6d2570ec14dae37e811d101a1c5a9b4c4c3256701d495987c0a6cb4d9437d53678f7e4d9641187ac946f0d5c316472f90461cba32bca35146e02522e5c6570b96193c316936386ae1aca9b0c0f501294d7e1a68630a6bb057404a535b85460d7a9acc2a9054e02529abc23f06494d563088286a6a70c943be84e0893f0bf417a810f02a604ca24bc4970ca6127a9a8c36f06d212529a7c2b302ce49ac26d877d8efa1e043e7534d8d7a1a6c30986dca50b0cc4942532b8d264caa3dbc82b0f6d49469288c0ea69717f421985bd100610929a4c7df0f4d4d16901856323254cde0ae823725c703f404a52d98f021df2928d25115351fce40b87f2a4a317642e285c324a2211441a92d918224cdc97184f3177213e427d8be517e211cc28a84e8a5b30cdc9288845106a08fc2ec86c30c6e18f433a832117f61df42f787811812213c96c5251847e1dcc421934518220cdc9288320a68f0cc49665345847e170c2df9343174e1a741a186dca6870acc1978320a683210c3b9933f8d9e190c190533d906a211442186cca6770cdc92a5339a4f220d299bc5d90d8d4cd623584d8a667059c26e533190721f623cfc835108a1e7a969c55325a54cbe34486010d994cb62e8866509dd4cae09682dea6530e4c2be52e98fba4ba2993c0f301a14c962208530a6470f64239850709dd4c869598074a63f1ca43b5c8230ed5200e40188390f411f0e3e1876f8faa1dba98ec46b09614c6e2fd86cca63318443184807900e16f298bc60f0db54c563088282a62704b486b531187264832376c6ed106d4b6e1e685e925b51bd637a88350d854c0698087b6a61f19543348498a61b21143e252e989ba136c2d992e8a617181c36953098c1e1b82942c68d0da11f7642188470dea1bb441a87c725091bc637887dca60f043c09b53058bf649fa981c47508ee00da980c82b10911b0636092d725ff1a2430086ce8b03154c2c052fda5ae1b1a97dc3470db94be61168570a5ef156c2af820e90031bd440085bca5eb1b24979c5bd106a211440047cd8de21f32978c4c901294bbe2f484f924df4bbc36088350dea1f14421926ea5df0f4430386370c761b34231c46309b10f6e41c87c687af0f6c1eb803688c7118c3e352ed8b2215fa975d2d510914ba632086cca5cf15742af8036a5c717cc60792e317f54b9634586cc8f37205c3cd52e38cea1b0a970c8371072204296fd237101d4b761e692db908e1bb43e388430dea20d427c86c10c76136296cc5fb0d9d4b5e95f8842a483154c920474b87a22f22377c5530eea1de437686ef0e861fbc40382690b0210842de46f38de61d2a96ac82b0fe148fe91f85bca5a70e4c2c052d18fe6205c3dc52cf8b7a1f2c40b8806a59b0acc19052cb8b5e16ec312825708514b2612092c785660ca2962c15502614b0e23583d109c14b063e292bf908a20d23a3c8170e8d4af63a3881710954aee06b80d50056022409952b98d324ade18a86b6a56b0c3403a876d2567203437e52b186d20e7a0f1c047045a078a957c71310661c9a919c69f24654ab61df8460a557156c2c185d683c707340f152a980b60db41ce52a7a4620e8c1de83bf08254a7602c929ca54b01641188094a547139c2eb52a187b2175a94fc8330e994a76108803507414a6e1df8464a533458c30f9154a52f156c35e869b0cd54a561168059039a0842949c059045e084a3c6c8310f194a4635e869525054a3e2278094a51b0ca40d9928b8eea20e43905289a50e137419187c50c7a1bd441a86c8a50f1dcc3bd86f50de220d43e6928589b6137431d85ad0d914a0e30b83450db906be19980c9035d4a0618d831d012949fe346833d0da949f693e86c9106a1bd43b98819064216e4325527d8b5616bc325832124f720744158776a4f321143b95277a4b21b3a231c6ed108d117622e808d08c549362a886790bce493293ac5590add49ce0ea828d049949c635f83d909dd49be30383d10d9a190426c526d878a1ac2935c167065149a609681aca4cf15641c38576a4cb19dc931c5eb0d8549766c683371b1a362c92e88350dea1dcc42192618da21b4c321925f8b6a0c8292ed25d0cee300292ec6c30bd62c1292ad2550dea20d492487750dda496e42386d10da618dc2d486c2a4930c8c31e9248a4b3211c92bc8390ee949563b9884324a70c8c928c6430da1493e1588320a49b075c2b5524b886214b2924c3250b5e1b0a923c7c50f8e1bd43768835108e491636085a90d99490e0b3824109b6192419452418d9e16f4423923f9072200a91ec66f0bd21b0a91dc2b3064d48e60b38324a46f211442152358de22132919c55b0c2a082c2c7523186da0e92917c69d0dc548b61e58393084948ae120823f1505) (ReplayFast.packedGroup 6 0xcdc0b383230c920c942dd86430b6a1b3c42388390f8e13822b3c5510acd15a62a885688ad715442b5436d80b60db29e6c05527994b1602b92c4a78b1af49e253a38d7a4e8a993c055264d4e7e2ad939ea77317c49dc53098d7a4c2298bc6bd262d4be62ac92f8a563016c958530780ae4c1a9f3c60725c94a0e35e9282841b0164106420f80b2083a108c0590421085602c8214874b016c1d2439f80b60e7a1cec05b07390e8e02d83a2a463016c91846df8d7a1b7a36ec6bd0db91b8635e86e08db71af436d46e38d7a1b8a917c6bd245d084e02c821289db1afc27644eb8d7e13aa278c6bf09e113a635f84e889df1afc27743718aba0dc206bc05501ad163e2ad858e8267015c099413780ae04da09ac0570269035602a80d4819f015406740d180aa0342061c043018504c602b81308ae315642b845758ab215d22c6c55b0b19162e2ad858a8b13156c2c445878ab6161a0f0c04703c107a602381e883cb011c0f241e7808e079a1c4c049071115ce2ac85728aef15642bb53d180aa4f42991c6bf2645421e0239086a65b17bc9ca52f78d7e4cb2421c05925ed165e09a8c7118ce30fc59c884327ce1bf463783a3185e4f841c9808b2376084c2cb919e9007200c2de53ed82ce4a1c91c484398ce2ce463993311086211441a93e8a7d70e4c61753e9955e49945d253e7987e319c1d18c2f27cb0e4c9075331867e4cc29f1c5e9183d4f8659c8c3f18ce0e8c61780d527af03241c990228dcb1b9400c46fd8d2a1bee33e86b28b2f319c2cb8c3f045203642bd825b04b24f849f186fb029204a484946fb929a252403a86fb0dfa208c406874f0eda4f5a9f1c0f10746408a9ebc29b27ae0c223b9c835108a1dcc92753e18746474a9efd3a904d14f760cd8ffea7b7033c05793d58162175a9e9d039033644621d0c3a10aba0dbc33552358cd6046405bc5d30ba202dc97347a788be14541f046d58c0e10a436a92350f4d4f4607a93cc86db0db41cf53cf8ca2196435853cd8162034295ec609019249fc95e8268a78319ec358538b8bce075c12653318c0a1a2436a526d879610c421446bb8cfa133435a4319a02a096c8ce431786320c5a2b7c67b24da15ba35cc6b90c9a1aea8b2c4cf2715439e0aa81530d69438633e84730cd50c5e18b8094a11b448482682bf2271421e03e802703c90bf602b805905f93f6e7ed9087034a43827efd0e7211a06947ef4fe78cfa132c3584077a48201da42cc86b065a2192069c5530c0a1a449e940778b964594024939500ee4f1406988a7120624842f18675103b090441b40d38b9601dc9e2916500924e5433b80d30bd620744618a35047a20de19a8858903b172c8b2807701a6075c9e2881d11be0cdc9e6481d8666011c0eb917881a7034c432428fa66220da069c333279d01de8b28049272a01dc00f808506560a3c167820d276e034c45389031212178c12082b3064207cc34886050dde23ba069c077010a007c8b2828f059e08349db832b00924e549e885eb01a6230c510823d249e07cc34886050dde2692069d165051e4f442f582af0cee01dc042801f059e08349db832b008a01242a880d3118a08fc19086910ee61ddc422882b106a2074364864b09e619f4234849c81a7459414793d103ae154400f801b0bd619dc03b8085059e08349db832b0102010c01080470092021c11e924f0ee621143f0873b106a4f042b582510d92173430784f307ea034c1cf841b12fa258c7f38994a7a707cc2bf428f865601249ca93d30bd60a3c453890311ca08f433a83431242216630492be851f17ac1958049272a00e4350867727aa250c42c88a904820ac4927855103ae1dcc42287e10e761d542b3856b049a0b1c1668229076a0a3c9ecc14525694f561958049272a4f5446193d7a49e1dcc422883524c94f5634c86770656075c158823f06421dcc422867d27954eee022804927754f4e43393d186564f3e33b8049272a2194441924f0bc61bd29e6c04722f14f2e3aa82c705fe1aca9e4c675278f178c36153b78ab64eda9e2c69527454f0e29b81968ec71ddc349812d10561d8c16d53c18e760934146862ca77f0b1c126875b0e7f205c39f53bd83ae45d29ddc4c7092d4ee6021804908a610727e5c909003a006c03b8021010e145447c816d074223d4477816701920e4c7e5524f8482493a9dbc697273d27be0418081010a021c28a89ef139a26949dac16725854ece306862ca68311ac26d52bf8d864afc9a047a5902e1e929d8c4e302d91bd637a8772a75f0aec33553ad84820cb419053ab847e4d1a3f3c2c70fce205c3ad473d8fca20ac39e53a98e8e1de29bac82b08d24dd293dd27b0c9545968b280471d664594024939514623c649d3c5631e954e9610c8ecca70f4e1c03a51658cfa45929d1c60f0db94e86422877306413f9e11e85e703ae3f9a9cfc60d0b1145962e5916514da1a5430786b30c5a0d4436e5165a2ca26e29cec0450092126c24e84b709e614b29cdc9ff273311cc284849c8f8b1f1442287d70a5945968b292418c220a8c316516580924e545188077003e021444e916514861a5c30685890d660c541065165810a01dc00f8579041e021c010839f0bce236411e801b0102034c023939712aa3f9c0eb891a9fcf1a24303833b03e63f9c8b2842124814e5e18a86990d654e562ac93948fe3)) (q (ReplayFast.packedGroup 6 0x72e1c986030d1e154ca1587f5102d031e6338c3f25ba512c639932f10961fcc3d2884d0c02165c267868f012204d41d385531292253461785210726205c2c0821f0a0211cc33e8381092a307c1b983c3077a17a41e59209240e4314402842d086a128c0e580c706ce04aa96ed45d18de315461f84bb0b2e024409a866f18ce1a0c2a98c2f0a32180c1c992dd09f6307c9fe945b902e1a9ca02c7df10494b76633860318de19bca2d90cf280a487c1c2867f09c649d488881a525b9516e1e083c7240e516c905438188e60e042838494a8bf45648a784a7212551762cb851f0d2a3f9aa2dc4310a0e307aa2cc4f328af070c2a743838be60e0c93a481b866e0ac4367881b108d51563e6864aa8a702b406754518cfa132c35a544f8dda209a80fc0c9203d503608793e982a604c22cbc59728192ce660f8c55185e117421892188b2f165c17f8c6716724fa46378683187e513c6398601265e212c42488470f4a1f943768c710cde1aa435584b727fa307c2f486c909e630bc0e183930796153c2178424a89f319c6378c3f0a2a312461783a30726483c638942ba7ea50aa9f4cb3918ce512c9f4544d838e4a0259ccc6716724fa69f48c72a85b19c42c986a8a7d34cbc42386ed27d231c2884c5e318bd2ce662a8c67187e2ce463784bb185e0e8ca1683930112134c9044b39987e165c6338c2f07460e4c6178695129e252c941831d25022ce409a80c9218a408c0789437229e0664884544b8d2a512626394478cfa1ac23fac3d108d61fbc3fa83db26921eec270842d034a12d2a22c28705120914108544387b613cc26c54418ea61be2a1fc21f272150f69f884dca8770cdc93b87c6a8730ac41915437815a035a9fcc5f327f150d68b191590d4a44f2a11c6f90ea60a629f0d0b9094e47c22cbc5970112319c61793e118de30fc1d1839323a6483c352920902b605548a790c5033e0664a1154338bd61b22a18c5110a9d4f869f0859709a21ae29f0d3e1281950be28484e8a7c3165c04493e1285b30fc62a8c6f18ce30bc1d184650726481c907843128574ff460f5429834214baa12c4730a0e0e1c24a53e18b2e02244a7851f25224f8238ec12f0e3a1ba29fbc67f24e9165e2cb940ca7c713cc28193e30d91165e9fb8c670aa6165c28a8135187e31cc61783a30c024cbc1c9884b218a474c3d287f3102e507463786a5241214f49fe914f183e067c1e5842c8b2f165c290522d98de319c62f86710b2648b22cbd3f70b2e319c4a7894b185e0e8c09a8c3f072650948625427815a4c9aa12c3452836479c1af81ab034e071ca11d0232212508605680d0a83f1bb4364541d898e1ae2a0dc2a1053a0252a0cc83f0d91505e1ec94158a0e13a29fbd3f72819504e27a83cd26695046283940f88e613a2a06cc2f18ce30fc1d19310a81713d49a55409868a501e30b86e0a80b31bc6338c5f0b26488aa01c2b106514fde9fb851ea80313ec9ffc5e90d914ff62c98c5f27f717cc33f93f9870e49d29fbcc2f18aa319c61f83a307264fdc63784d3097648229fbd2910b2d202e218880aa7eb19bc9f9c5e909f24d3c9f8d2c10d914fae07a80d4a7b71e943e553cb8de214b29a7c46b09f24d2e1e684d8a653140c27452fba22e066486b52dd8bb217cc3648c1f107a1e9493652d19fca06847df52cb87a21362964c10f02614af633786c285371be43a9829a8d8317a427d86c08b2f165c6338b39129e4af41d18c2f27c203240799022a57b4fac61f52bb84820ca2953c23303c1490e0cf914ea45b1a3c2be86a7094e4362870c0f301a9211611e88048b2f253c2cb4839a34615ec904412b825204ac419c6e50dd120c633c93ca8ddf182c377482b87964d2a414c60b2595208e1999242904301549ed481f8aa64b4224fc32f269d0bf617e849e90330ce495e456f8ab215ba40bc68f265120562ee92dc901b016c953480b8c0648b2404c6bf21c1201e35e92fa84df016413747fb80ae4aea3f6c32d259115962a885648afb154c2be41db807e076a0eec03f03b9076601f81d886ef01041bb437980820de205cc03b017102ee01d80ba817b00ec05e412f809e04ba08fc03d023d032e02680ca83ef01440fb41f980a207e20fac05103e9048601e812086f701041bd41fb80a207ea08ec03d02390e5e02983968733014c1cc439580a60e521cdc053073515fe2a9857e8fc720e43f14783908a1e0a3efc8450fd91ece42287b28ebf21143af4019901a00623c4c80d0f111cde40687368e13203438447af901a1fea3a8c80d0ea11e4640687ae8f1f20343c8478790461e1a39ac8230e691c5641187148f03208c3c747678f021d9a3aec7810eb91d063c087408e4b1e0439243678fbe0d9a3ddc7df0f751e763ef879c8e471f7c3914805902e201a3ffc81710291f9641588288eb320ac3ac477f90561f921eac77f07a91e2e3bf878a8ffb1dfc3ff47b18efe1ec23cac77f0f291f563ea87fc8ea71f543a947398faa1ce2398c7d50e611b9e41986e68fa320cc3e8478590661e12372c8310dc91cce41887328c9720843254797903e192a3c1c8190c9516f640585bc8e0320242de46ff900a16f21eac79707a90d9e3c1836680eb1c0403a46f98dfe01d237bc6f900e91ba637b807480331ba400c46eb8dd60062373c6e700314fbe42786cea5db17e42a992ec8f8f) (ReplayFast.packedGroup 6 0x1c64385811f001e02e2008c07100de004400a9520aa470bac33555218172547ea72811caa3b041408e551b8e621c62a8cc0990195545e05280ef01a15456333865905f1544e3679511a4b20c82119c23303c9543e11a81e4aa1b1a6417a549d89ee5272a85c0a50185542610d81f8aa0f1f94354550581be0374895550381d603847ea5501876e3cc2a7fcf1d1d8e15ec79e54fd85c604d2a7dc5a90d914ac61de92b0a9f31f9442454f78a261262a7ac0490086105a945c333048206bc9458324a96b1a34a5a481983e62062a79c5eb0d8d53c60a88134a9df03c406a54ed834a3f62a75c759059153a62188c90a9cf19bc36254e58e121c5a260d3210981538e34086d089831f0426054e18bd21b1aa6fc10f0265537615782daa9b708f4a4b54d9909a20fc36986d10b5218dc36454d7825a0b6aa6ac2412471534e34094b4a4a71f3c3e692d9109a494aa68c1d70cf2159aa67c5bb0651533619f86d0a4a70cdc92954cb867e182436948078d3a185c40354c98d064ddaa63c2b7041d5316199824124d5530e2d786c8a983038c05e54bf82ce0c9aa5ec1d7058d52862f494a0a56f19f495b49498d2a2522a5dc3d10c1610b2a5cc1f3265552de06483cb04d21bcc2de54b58d924b5c368458d8cf61632a59c5b709b152c633b9432a95f032481b9437222d52b634a86dea957029401b54758c2e51d2a54c60724fd529e34986871a5952962f493f0a48f491c97454a3829e04c2a50c5eb1581527e2a9869126ed52763ee86d0908b182c422549b865e0acc0b383290b764ccaa4cc23f2685525e064860b04c942ce0cc819d216552563c18834a9270acc99554918192182c936548f8cde500298ec4b7025a4c72a46c12d0d264c72a45c3d1019252263058428a90f0acc1915485a50e0c8aa41c155026952062358241093d51fe1188212a8fb126424b947b8cfe0e22a3cc5bb09c1119e0448466a8ef05440985475868a1b8aa2ec607261610c4a2e926ca8e708fc1588326a8e312740ad83c509a551760d18530a6cb0f6428584eea6530a3c2974c1fa6ca112259cc6810cde4cf22a3c5e30cea1b2221ac0af01ad031e2a38b39018e10d4a378c7328ba312463886532652307c33e8c2f18de181c3409472a8bb31c4063843528de31cc2a3867d28b9151e63894711892031c21a946f18e6151c6378681167211cc61793290c0e307ca39c6cd108e1bb491e547198e2031c21a946f18e6151ca2ecc6f0d0230bc59c80c7086a51bc639860725de1b3460f884b10921e943db850d03860f448b0854b0a9a12dc2178c3f0852067c98e532987b24ca2a08c5050a95163634b858c8a8f031c59c84350d2e151c4a7894b098e1ad4a268c558a1e152a59ccc71086a031ca378c73167251746174b3998aa10d459c910987b2504262ac0c7086a312462a946f18e630bc59c8c7109ee4424937546f8d36184c36d533da48e13642d685b3267a1b22a36d2590da14c0698084b0a48b1f643eb86ed246e4912a33d23709b216cc366464b8716161a21acc2f086a31cc3258c7128bb19b4303867d0cfe31bc62f8681278f178c97cd4650d99192e638864b28da30bc21a8c730c0e519c63786810d9a211c376866f25f24f1a9f1d1d3094e42ba9e3d3c718bd4be6637866f27c64be491e8c1ea5f30f642f98387284a14ec209458d8b0e16342df861525f25174106546d985e10d4639946718de192c62a8c710c0e1a0436688470dda19bca008c1f26464cee0b0933aa8d712dc353546988e61252a33d467018e1a5c4a45467886a147aa32d2d70d85518e0e881e0a8c303d414345f58bea175aa2ec1cd0ae110d6638864b187e145462a80c7269a10d433e8c6f097619b41958c2f2886307c33f932318be2e940b085e3282b0ac49a844358c96031c6178435282a31c2a2cc3690739505661f851518aa31bc25d934d0cde11cc94b9443183e5054884d3f92211510e27d940108624f2e9e5883ea85706642584435886a031aa0ac2ad06564c8c9fec16126a31b0c99c8322886b1a6c21a92dd0d61192e3258c49185e0f4461f867d18de11ac33f8c5f0aa22e94342866d0b2e1f244a6c2b126ed192e0638521189230fc2358519185e0f444a68c6f0d0a31c433793f5183e14349fe8c5f0aa2178c32592dd089e4d4441a930d0b2d4d46a2c86c88c9748b41c5839d06de4d4494b84b7055a12bc3dd864aa7fb30fc9fa93f9183d4b76309869b0782161a916c6130d36161a4a6c5210a32031c34d8949898e1ac22cbc16709c107060e0854e8a8f133c35844358c261a6c35985870b1208c41ce8035252208321c0c1992171033612380cd050d0d86098802b01ad072e1a2934c825345548a7841f1fc9031e61781cb0252031c2cb8c67187e0e4c90683c1077e14142a341cb985e3124633836118de30fc0e58c7086c331241e88129018e165c63384cf187e0e4c235944b241a31cc1df932f0a8e510c4234129985e031c633812918922ce41ec8c3f072648341d2836f282904a66338c2f0c0631540638597074e02442a98949129a2ce41f18c3f026a1a3c1c990d70fea483409488170b020efc1d283bd043e48641b0920308760d9e1bb878b00e9031e638859701224b7461f8135018e30bc6378c670c0613140e58c490a2a14042398c73265e212c42487f30fca48b433f83850929))) (q (q (ReplayFast.packedGroup 6 0x11cc27755f581aa0d1428f55f381e20342af8c5ef0c5957be2848518abdb552409955eb82ba4a92af4c2e905de19aaaf3c3c10739579639381baabc70fbc1bb55e1821604caaefc69d0dbd577623984eaabb70f1c2a284d2aa53014ca9455d9803a009404a41d183a20aeaaa1c01b00460252386d5430241005e00b800f07ea1c3405d55d787ea02eaaead5492a89568e1e395a2aba70dac1c455d18d2e0e7aae7c05306c60d9a69ccca71a7213e46b140ab82865472054c0a90156175aae6c03d03761c9c39487132b974e44004811cab9308b40e6550b811e024c099813509a61a64aa4536b807a4daa207c15529bd09d6207950a84db09b413a85d6ab8f01441d7857b0df2571639c81f88227044c099478f821e4b121cac78f264200141ca55c388ca117c2f8841aab8302bc13680ceab7f0ef4a2c55bd894e391aaddc7e30fdd56e605692e6ab6f39a42958e64ab6303746f74bc58af62f1278ac591197d3c367868f1507623cc29d2d5b1274a3ac2adac717023956ae07795aaab6715642af8232ab63089410f8e9c9e1b0ee41da8f0cab5f038c0758db8ab5b3cc42958f3cab57029406755a99d6a3b7c10d8ecc9d6b08a410f8eb4ab4f0f047904f399e5e14ac79c55a59c2e14ac70a55a19c22129c6ff559f900a1de4193554d84b637daa87c5590abe543aa9fd53f1abe166c6b3553f8b2616546b05523a4f21d52729ce5d1ca60afc7014e878ac63a1aa20c053009e38da959c0e905353be67a58f410d4a3be2795cf2b0a5614a479b4f2b9e56149c79452958b76137a3eac7d50df13c862ad855d073d37f67a08f350a563a62203c40714570f0c1c4491585aa38923c5c3c72a6a11921bdc0750f160dea482c2110505225ea2082968ffb19e42b182c68ee33c8479c84a71c8116163e792d9064515e607e8464892705ac0b48036874317ec34086ce8407013c1018fbe85d74acc25f426b8b7e171c14342039bfa37ec029805120463fd41d085830b0a124c10186b12a9a1aca101cdfb1bfa01447fa805320460e842c284932a92225c135902f258a0bac1019527039a15d2135c8970ac201447fa953f200a37ec6fe805320460e842c284932a9240e42bc805f00c6018435285a30ffa1ebc3b887c104d604c4167830c912f01447fa953f200a40e40f18fef120a40bc35289151456075c44b490580a23fd40f18fef1bf637f4029902307421614249954920724b14175866b2a4e1204482449380a6408c0288ff5074240e42c28dfd1bf6195433e867f2a7e078c8028fef092640bca93848f120b406cacf8fa8874301447fa8057252a0bc417582e5200a01447fa805320464ac480d83a10cfe078c7f790390926158c8178905091e569a1d0c05320464ac480280511fea37f41d080930782514481781cd2072406c7f785752b414a560288ff500a6408c6fe8dfb2b4a084401892952a4604c294ac0511fea56941088031258a40bc94a8fef0cfa54fc8029039092719fc33e95a10d4a406c48a84932b4f0afc7d455a580a6408c049808f073e00cc098426b80be018c0a881551fca40bc13584c2ab4703ec22f55a18d4a158c515559f857e158c482559daa9204daa91c091011e0e7c94e836f05e2548a954c231042109ae0288ff500a6408c6fe8dfb0a4614ac81583bf073a4aa41d18033006a0dbc2c185850cd60bac098808f0112083494d845f0be218b41359594839b07340f0559b8cee19d45905599888210e45a045658ce21592acbc0f128a5565631486270bad564e3ea8718ab2311ac270558f8c660d7435c558d8d1a1b3aac5c03103c9562634c82f6ab0f1a2c2359584a94b13e4a52557f88d655faac2c4f72679560eac186b9099e134431ad3590c6718d42df8632ab07116c29d84592b034a0435c48178aa6205aabfc4f725831b2496092caaafb0abc3498782aaf704b4865545b8bfa154c2ca945aaaf3054c09a5577907a1ffc3105385a7224e12abac3cb084955ce2cd86a6aae30e4c86252678cfe499a3a6c0e5052e02e49b9874ca80b1a9ca02857ca4bf497c367556f8fca204aab6c60d0c551e5e4028796aad7145436d556987264f9c42595678f4a1092ab2c7cd107e1b1aab1c63d0c6e18ec336937b0f6e0b6c25882ff096e1ad2ab0c23f0641557e1c3932caabb0734106555b867a49a2aacc16124a915962cd8564aaaf19bc33b8b24902b17ec40a86ccaaab19dc36152dfa5be1b32aa9c57b244d554622084fb0a59553e06981f30fee1d9c16f554d82a61abc356858905ca552e0989549822604443355547848a081c30a8282aa8b0554099441d8b7e173420b4415883a171420a411f823e0c24aa1c76f0e311c6e1d48363023a1c6c1bb5541800e02eaa9fc15304620b9418f479581c600ec027810326d51c7e3ca871eaa7b0d8c1bb553b80a6013c86146e38c261b8a455c8e1066222aaa9cc52b24411c361bb878b0e1954de04784d2aa6b022426948399072488aa99c64d0cb61262a98c5bf0b9a106238dc78b0e3554be0ad84d2aa5b187c914552b8126022c2325529875e4e4232ec2cf025a53c486744058d3e1854105858885f7101420785d685e70bec32e82f283bb0724035806d0e721dbc39881f90616164c0ee552788fe122c3355525805e030aa90c0ef2a151c2e08a866a80e7040c08e407180e201bc03981d90e62) (ReplayFast.packedGroup 6 0x5cce91b93e719b549de11f9276ae6307cc3bb937b05b15cbe42486ce8c970f2c3258424ae5b0cbc19b8c5aad035a043dc564da7fe4b5c9f354c3a4ae1bb4a6183208dcb1b94b26572b8c0e519240cc23d103152de0f994b6a52b4a5419454b3907620d49bb930d29655a661e59698ae5307ccb6357278b7616dc93d926aae4b0cbc15981672d495c8e2ca857cae431a0498d52e58bf64b92b8fc5e70e015c76199924e8e7b1cf49c5571b85620b32b8cc28d05fe0d7aa91c2b1047e075c193952305995c5e19b9560acf310bcb3c531985464c62b8ac2b10d02544e19a86090482544a3cbc5530c021e5ab89c0c505155c46193970fa4f21f82b86c167298a5a943bb96ad09c15c2e42392572ac15c2630583cb10015c1e18981bd06bd5b361e896ccae0b1a74b81c5190dbd5c061518280adff17bc93a44f18cd20ae41ee84f0ace759c4b3984e8adfb05ac1ef84f0adf7181c36656bd8aa65af2b7cc59329a120de11f85eb106d59ae19b82b12caa59acaaa56f78b36357a806c33301924032a4ac2b1292a5552b7ac519068d5bce1998772ade308fc1998291292d5bbe34e83432745535619994d4addb32bc67684331ae15baeb758bb285730adc15c56eb97de10cc5e156e9847e59bab6ad2572daa48fab73c5d509dd5b962198cd0a4a7059c92984daa73f1a7c9cf56e38bf61774a3256e18eee212492f56dfa2b240bc0cf90cead831a7436e447b87b2142c9b292f708f211ecb6085d6a9eb021c02480430102570ca7a568f887217f4b4756dd836a065ab6dc47b26c95b6622985f10a065b5e1ec8418a993154ca6452738bde18bc9398570adab16e43238320ada71e143d554d78d26535ab68c6970b0d5b3e1e58804a063069481856cd8c162012b65c05900b6163ab4ac5f92d295b26049820ead8f17e42ca86830afd5b162ca86830d515b0e2fe86228f771a3c2a983d107261eec38056ab8aa65aaa375c7390dd54ebe0198035275d5b061238245006d0fee21983faad7f154c3018804ad7b180c40042b9857200dab5dc4df2d7316ec19256b78bfa5acab5ac2e1050d5ace2198620ad6308c414056af8eee137cb56c5b726ed5aae3479376ad5307ac17f82f4ad4f184c34d8588ad4b1f243e7937725b216e4194522f82ce4d4a3fac3930fea205a1a3c617068e48bab51c1eb0b115a862ef85db19715a7e019816ca54317c4950569d87961002b4dc0f701855a662f68804ad2f043cb09565da272597485556958b2a188ab49cd951afe164c6c556918b36363ab47c7ff0c4920963af8824ad1b1e0c3f0568b8b7e173420956898d2e1622b43c1d50ae15a162ca8d7ca64f0a0c993828aad0700bc06845818c060e4c3fa85808f771eec25a56818fe61602231d2e508d6118ab3fc801101d59f63a38764acf70acc0b3846b24f6521ab3cc28d0c65159e2f186750acd59de2829675ace2124c27584ed08f659ce1ef8036ace311e41ee84e8a51f1154947566f8d864ce49a1566d8d2a1b72b35d465274320d42da93a0acd3059c36986d10b6a16cc3209352accf19e42cd9660a87b0f3427c943caccb16fc32686dcacc708f4148926527161d044205465a8ca1b3a9c0c45927011dce3b99554aac30ac4ab05661860a1a1c35454b78c1652da095c04f025557360a195ccacb71774b2d55cf8752573aae3c21f2b8d0e560298394823f051408f545b8d1e516a415c5df105549de3469276ac8f0534b23563d877658f20fdc21f03f5585e34096168f2b04f43ca55698c0e55a2aa7c6912a9d51661e19458ac730eecb1c47d3828a1f4a9b8c05726e1597e0a1811ca85b1a0ca1652b78d324adaaedc15b2bb509d60778274abc3053caf055a38a8a568a2b2c5db0ac9205e3018816aadb17bcab6551981b65462a82c0e12a09540e0769502a9fb054ca7e54a18bba52829fcc67b27f1509633f942484df08bc137555d845a5572ae0c0f32b81080e02682028dc71a6c37145cb8b86172a93bc33124ee4d1ab2ec19f2001596ea32958cacb31a5498b56578efa0c9ab2ac5a90b5e544ab29c67b272d594634f858ea6bb196c2774237846e4d72b27c6150b155496a928388ac9b0edc07686e8ac9719fc2ba5649877e0e8ab23c6a50619591602781412721590e33d8570ac83091c13e93d4ac7f03d4a10563d845658ee0a69390ac73053435284c2801b01043c39391001a0dda038c0f328a5004600880708fa70afc09047098e121f4ab1bc3e308bd58d60148388ac671d44395470b81f21c2ab18c0b50166175ab17c67f2c1d58b607a845eac5717c42eb537182a24dc23bac2b30eea0b7a410c26d01e620821fdc3cb07f558a69708624aa6b0efc1cf4289811a54d2140c2890b9e0a02132c5ff04c9589e31f85bcac4b154c2fc8800ac47213c36956218a3e13b2aadd55b0e4a213c93f561f81e25082b0ec11329be13bab0dc65505ed58662ee9554ac2f19bc97c56158c1a161a039c13b00e5584e0a982e3026158469b995faac1f17bc2b8470b8816030a08bc1170e1558361f9960b8132582a933c5f324cd07ee12f81faac17036c05d560980a64e12b03c61908b957f6019839c83f715ec0fd53878136039c9c395fcac0b00ac068560381ea034238fc53b0c6104be097871f073158061df839cabff102c22f55fd81ce0fc405d55fb813602eaafcc5092bef)) (q (ReplayFast.packedGroup 6 0x171462b982b26922bd411f95610ef24b643a38cad16fe0324305949729b610a4146975b1add32b642798391a7e0f6465685e919d60f24c1696cf2c4e154c3678d689aeb60e4afb8d3e98af0cdc62b8d7485734bdc35f84eb09de0f741ef851f05721a7433556e98bd65ba2c20c6912e6160feab0983da4b25d5ac1cd8391ae560ee1209497275248e205fc0bf08354bce2a885e325e64f22c1ccaf50bd608fc5f882b10cee059c37ac6f5064d60de32286390c7e191c93e58038482600aa88d39329a14afe95f98370c7a5442c1bc6cf0c6e4afac1ad34d041d60ce2ee86c2b06318f4193582f8bca19d427c86c8ae3f154411f971eb05b181c3018d699aea072c6b4582b95ea35cc41f9829a4ca2fc2131c32d275a07cc9d48262aed30ac492786772ed1609e1bf849ca5a7180c96958258d164cf2c11c3d109b960861bf9274acab029c01b53a1acaa5d249d086c298af0ccc1978b7f100e315a3a7d3392f151cbe28c86da83b34014857819f2279002e11082970e9e1cbc9c8800b03b1205e2c98816b03f059ca5f864909b560762358596b0374d5c99c93c8affb059c1e897fd0ef21f2c390d4c50c9213820d7c16707a206bc39083db24ae138432492baa80b1a141c9860328095ace2fe96b2908b154442245038be2114c1ec850308256066315862d01fa117ac0bd1b50ac645b2a27d44f257960561a1934c984f07dc613581383ee3132a02c59328095ace2cd96b2b0230944072824cb01f48642a29160b01b07dc619580b83ee31aaa33d30d28cd60260fb8c70a497492c65148458bce211298fc14903764c7c1845573a5b64a12a7cc6812e4253e4ab95261866e4982c03c60916b5601696b86d2b0070ccc192580186622ceabffc23d247d5ff612096ccaff75a94270543188a650c299fc607079620143bc884b267d5a06b4084b4a4e3058493857f98bf61b4a132c23d05220992bfbd283171d5fd62c88816afe704b494647f58d1e1fd2ba3c0fd08c15aa6346974690474c3493c88228aff20ec3f2883d0fe61a0c33686550c9a15fcb5486a8afe3184495057ef868a4e8abf6c1f306724672bf5c60f2ad55e9e329864d0a2a5e9cab54abf8be22afabf4c5fd0bfe2d7a6c1c5950b22360abf3c4c72fcb19f435a456f8cf615babf1d2372ead15be30786950add5f863ea85a4afbf068c81957dd8bba4be2bedc3c1073d5f6630392f8a9b3508c11382290d51527624a818709354fc62f484f50c8218dc9f8940aa83313d496d94d90da21f34320940aa66f0d0cb82456f8bde57c49e0856f0c564ba699b86b28fbb0a3c29845a98fba4ba4a4e86d30f9a18dc2d49418afaf04b486957d5805604cabe9c10f2fa302b40b657cf824a125abe6c41f21955f2e27c86c6af930d0caef57c7a06e067c86b57c588e6140427457c3898e153abe0c6810d9915c633f8570af7f1e9421657bd878a012402a80f3046d53d61ec94f4a8ab504c2359454af7712eca21573da962075cb9e883aaf7311ac96545678ace4e3c2a357b786e6046c24e579b8be25e6abdac10326d55ece1e688048f8f0cdc3e356f98bce5be2950c6bf2541591e1159646aeaf1a2cbab54f5a77253d2b50c5dd2d4153462f394d08fcf179ca6881d70fcd5ec62f8862caf5f050c9b557ad8b263602b98c2b32e624eb2bd5c5150b7e1714ab5865b09d15ea6ba18ac6af4f1414bd2c5cd09d15e8ea4897a1a6921deabcfc3c708bd5e76a2a9334af37114c31845b98f921f3c9bb92d90b720c9abccc515282d5e4e0489792af2f17f468657438bd65d0abcac08908bd55be2cd95732ade5e3abc9c08908c15e463ec852caf1f17f421c8620af1b17e43105657847e595a94ac32f25294eb615993acaf170904190578986d20e22a67d25707b6533abc3c45d23dd5e1621c8624af0711042ef8624af0317ec310577f8bbe2b12bbec439198d55d62189574aef70f2c67055dd8a125772bbcc29117094bc633f849d09320e1497854cfa99e1382b67c5e92d9d5dde2a885e52ed95dd61e684f526655dce4239771a4ae4eaabb7c5cd08355db6304824110095dae33882b3060a075cab09769ae7a1ddab30c6732cc1135e32284d72ecf08fc2f08804aae719c4ab94c7f8872110463f576588822eb2bb1c3c509395b8611f8a84acd304b468c542d86e612720fbd66906620acc34396e10fca4dec3ac942d2a262a7418286732cc20b2416382db05b2087c0fb871900e507de0e481f6aec312ec2965669a7564b6442792848f8f1f1c92c9668aebf4b64427877b0f9a11ac36785b309c15d4e2299752aebb1844142542d8d0e19bcba347318b2a205a0fbc7390e6207dca1681daaeb710bc31857598c0e2f1ababc6070d9d5d463049750ae8f0acc19896550d865d1cba457558b8a173431657538be24c62ba8c60716b95d3e22986328b1756fc2c5574d8a22114c2a654db8522536aa5dc0c92975537618294dcae975a644255749acaa5192ba3c8350b6a49e49a3574584825d02b57d13d033e4012b10c3d90a16588294ac2b302ce5c94b579294ae835d041905743a9325d0699c86c8ae7f1834af8565b8bf6596ab51c6130d365a8ab6dc137260e5b6ab9ec759058d53d62f894f4ae7316fcb9c573b8bba1b22b9cd53108360f0c23254b78672154ca5b573781120aaab9ac0490086106aa75d4eb1075) (q (ReplayFast.packedGroup 6 0x2a1c2ac8b870b921704594970f0c5a61b248ac9151cf1034e6c882b30ab61564bc5877925b21fcc42080d31afa4f246c94d918ab6157cab48253042a3b3c32c8651146e1accc2582532ad215642ad81f31b2235f4bb594a2946f3d2cab4986530ba0d2c1ab8a3730da3b3cc2d8f06b0db15642ad8b8d172616445c34d919b2231dc0f98b96b0bb17242e9835730b9619ec348f1aaf5b619c7444d859b0a15642ad812b2f5a3632a80d50107760ee47945501aa023cf2c35c3af075a3cf2203c5590aba101ac34cf310af63b12c33ce790af63a5a793cf271e9561962ad855f25513c2e78585631d4d3c9e767857b1e4d618e7a58f190ac63acac30ce871d2d617e287854eb0bb0d2c141585b84b23b8ac2cc74104a15c3ea68970f2ac1612e2ac855b30962c0ac2bc6ed279128de2e485c1146d615694f8d76b0a7369c73e824b1ced513ea2786a8b0a3088c1138e9eb09f0dcc24d535b86824d6a75fc40b07113a7674e85631d7d61262f484fb0d8d611e271851caad36124c2395690cb2199c15382a310860d3417a584d948e164c533584b962a164c585584986ae611e2e095690b9218b2a8ac6590cce156c2af82f704de5452743ce871ced61160c1816f016d610e3479454b07313d46ae582d85222e62bffc2b12ac208fc0ce8326ae6b0afc08f5569aad21944b9a529faffe13dc94f57ff9a8613ec65240bf8ba2170405f5735a72e5cd2bfbc0e9263d5fce0778094af830ac416357919d663b8c1258dc6ae6b3d2c6c2c55b1b095a160bc8123031e02da6c2cd850b3616446c84d858ab2156cb428d84adcf187c77147bb88d61eeab3ec6650ca257f61e28498801f003cb2f55698ab236042ad8d8d2ad20c54095950f181a164c75881d7162156e608795b8aad315646c0855b1b1a196432886b3025655362c98f4aaa0f08bc1af54eb86662e4a766d54d1d99529e1e38464a94730445ff8593180d4d862e385cf0c594a361e39360a493464c8e3824b1f3d490ea83883aa30f17749374f89a24a3db412591329f0b457490f852b242d3de68de918704963e5a104c03504120e7a6cbc5290a4e484a6cad4eb0d9136262358b389aeb4864906841f206d35a603d807f2cb2134a6a9c4f72f2234b61ed86ed281618ec80f4d03879655a2662c6072f8131be92190c49813184c34d96ca971f4f4c8b147098bd65ffa27ec70909f92c361e095fd258929367bc8f891f0a0b84118820c949726bc4d680368e930cdca66925925751b9634c8808897b129c86b44378216528a1e7c5d50b8e5cd2133c227256504ae6048d530256365c6ca83371aea142442392570dda099c99181612491099e68182670a46331422e83ce87a7148c218845d242107be995967d04d107b615997f2825704ac5c78d2d100e31bc159832f1a0607b40f5932b0eca1fcc5bf81ee83db340c6048d5302562e3c0f680c507a605842848c091aa60d1430b86dd0516196cb7343d384ce30246a9812b171e185c696880718de04b4a5382b3065e0f4c9a6828b1b1208ec2e385530726180c1948b0d0ef21ddc3bd96990f6e1c8c66284b3035a141c406852724150f4e0958345171d07b66b481ec879f10c427d921683db340c09581ed0c0607be6c4869b2fed07b60958b8f1a5a201c637812d05660cbc94681611a064d0c6048d5304ce1de43d2926d26463312095c1ed0eee1edc9bd87790f4a1d1c199824104ce29345258d2d079e340c30580c9292e09a40f5812b1b12184c2c4412b84360324305868f072607bc09543cf8d3a1a6c6378d8903e6524a0f6c1ed275a31ba0f6c1ed302a36220f6c2671a0607b43dc87a529220f3c66241ed9a060904199982d03da07bcc1c8749292e032413386050aa629345258d2d0d1e0e4c09587a1079e33141e5923f0bd236521e7c333048230246a9932302c20c92095c42b085a10dc21d83d3079e04ac25a84b308de12f437258399a060324133860514961c8c9a48d2d0d1e0e4c215842d086e10ec1e983cf025606c429584b2b05b340c064860504d21d1496a8b7f1a595c4e0f59712b057054ca6f56b9908e495c424875910961cfc9c985e7047e0ac433c81d729a24d1c12682c730220b342b583b504524f62604cb0d1812365413384f7296220d493c930d047e607a274d6b92511099e1338af509d21f1c6a942679a0634b457a84e91aa60f446cb826718de0acc197816708d613843e792d924d635a611f8b0c84cf0d0c6b4426184ce16d413042638c0a098ac14c23f066a5d7e30492bea18717aca32501f89f24ffa274c50509d2365c6968d03066e2c34c1f8c0889d313a468185cd0a2a55aca37865b0d3a34b46c4923109d631bc1c99307025a430a274c5152ce213a4276865b1a5a55aca378d030c2e36241d28393171e340ca1b901e9ad31b2c34e8d690f961e946968d03100e1b7c36e934d171e14542fb8d891aa60e4c06483d10859524e1979492aeb70f44bdc93db08594b4e0cd9010a58753c41af4d75a616340a6b9c46b2ebe533c19488470b6a1b3a6b7c1f316fe1fbc92b93ac9ad3365c6b486df0a2a059c6a94d699b2e1b7c28a8d2d1aa64b0c6814d3f868a4d6a675c2b10cee5d02656c68b0d9d315e31e86c297e304b43ba4b7f8d1e4b4a57acd73307234fc2848b7f02c2315c57a935725b22104c144b7f97e235d467585cd0792) (ReplayFast.packedGroup 6 0x623a6dfc0cb1d8e3c6405b84072a02156cad68dbf2b4a37cc77987d325623c723e9c22b0196038c01d85590abe014c37b87130fa6079c7564df381963c6405b84072b5a36fcad28f390a463b1ca80852b1dde08ac6f984e30a3138f6c428f189be7032c78c80b7080e038c2ad95b703f60414029936a9b7f3c6424880b690bb0eec352822b26d1216e2e485d30ab6157c118820f04224a9417080fd28c1210e6d4950f1b65167625395e11c71166602585590b3a164c2cc885b00e9167602585590ab6288c42e859d00e90a5e1db844726ce12fa066c1bb2c660a5a05bc6650ca21264af08ed30cca194424c8123024a15642af80b703ce032c06e855b1e324ac47958e3d28823afc75c80cd1b8636f46df8da31b6e36a429384a7044a0baa066cf191d7e3ae406580dd0ab215741e1838907c601242e4855b0abe582c3839391042e4e944218059042200dc04a80fd019a067cc2882e11c6102de76986650ca21264091812502f2032c78c8ebf0cca194424c855b25623cac9b880490ab23bf46f99087016d3bf606580e30076156c78c83c3256251042ac855d07120f8c75f80490abe015407a8037012a025c10b8efca6e3367c6d1985b1dcd4bde07480e31b5d3bf671e8efc9e5761ac78e83bb1e4538f60a5813d1c793bf637b93730176368c773c1991b4937ce75c94411bee37c46f98dd91b3e373c6f583bb0296149c11280e3094e0baa760c05300a23b02771d88d1e3d3b4e0658f2b036a17242e0854f279e2bd4315953f1e953b362ac855f03c93b1e0a581491de53ae601f803b1b51210e10b884327493a0607595b09cef066c6e54e099e7a56f47914e079d7255347734dff9c8e0ebc71b4735842a08e2381c6650cce05f408c410b80aa01242e885590b8215741e2848502ba0e24bf984188197032c0858e98845b0294068410b838637ec078865928420354941810b0a3a3d1a085c50925ed032e78c80cb02163c64062967d1e32061420383c30ab215741c480fb0cca194424c854508ca17241ad97b08217156c9588e89083e3a2c2ac855d07860e241f18ebf1b4e582c3838715080e1994328810b1c0e12640cb8073081e3892085cebf1b4e036c01d80490ab2157c2468e8f075a042c7129645042e079473b82251d2d042e06280572d09032e78c855b0216032c9588e8881973c642ac855d045a0f0c2038ebf07120f8cc428db701b60264b0587030e1e032c06286650ca237fc71b8057310e126439a834f1df937feb0587070e2a06940398e6302de3842116cf19031262220fdd2b11e35042e78c988b03f63cd433285590aba19441e1840707120f8c740960b0e0e1c0c38a870f2a3208b408584990e6a37fc70483551dc538267698e0f1dce56cc3e98ea48e6b03ec2a2865906560cfc06993a308c9042e74085590aba0f0c1c483e32c161c0c38795190cb21724085832b067e1b74069410b845a042c39a8dff86ba0d4c76947359da20d54773410b891a61ac74085590aba0f0c1c483e32c161c0c387951904a64dcc38380db00760134024855f02164dc442181e5274a1bdc39a813f1c79042e02680c500fa085c37b8735027e38f40859844845b3a042ac855d07860e241f1960b0e061c3ca8c82530e0e1c549b980db00760134062855b0abe097412d8dff1d9a083c118822d042e3bdc75887350fa63cf42468e189bff0ebc11486f71bfe05141a783591dcd37fe75f80490ab6157cb1d8dff00ae02dc0858e091c1e0bb410a4dff9d7e01246ff848d024602dc02c8ec7028238a2b1dc1392c7605bc6ffc55b0abe38246ff820f046204fc706563b821e04c40b78e0905da383ab09c13b2f693a0675f8dc68e6b0eb4b1d41fb8ab2157474583c3080e3afc1c48da707c600ec04c80db01761c1c381870f01961c540268e97075e07ec747848d1c0e01cc71287351d02051411593908e6b1cd4741c2e530c91cd673c825f29fa3a0a0fdc3af0e6a01343328651096e58f424c8e812a1e39dc11296451c4a042c21b9613059e0b9474181fb1cf1622ec458e98b11f144c1c4588bb1163c62c46cf37094e38fac45c0c5085e59f60c4967cb1130314b3ec18d2cf957f633285590aba1944afe8388acfb17442ac85c10aba10641c4807f2cfa621e0919844b10b156c95856e79e965b9c79a4ebf8ab215741e18ebeacab015c0879654b107059c6514d3b9a7632a427c8d6aa9570154a55588182ae61ce1e384d299e761b4679553f8ab2156ca9f4737827e0b54c39830d0e6e1db2c3fc10b2a89616e02a985aaa6b156c2ae9534acab157c2ae80432ca961f61178271108561ee1149528b0f309cca2940bd87e602f2c3bc0cf005604c2c3ac051043e1bdac39c21d05aa07d26efc0dd01d2377ac22c045308961c60229684b0df0c54c32586d8b261644095585d833e374aab4d85d146f06640cd8dce81a7034c1978a36a5c3092c3a646238c464b84c19554d85ae38c251bca370cb21944359986e81a7034c51b986c81a755a42ad80d32a9961beab4855b2a9b31b42ac8c652a9a31da069c0d3069a3c1ac36c6590ca21aca6c2c55b0abe08bc1084915922a3a02069c0d31b0a3d2ac2ece25034a3752c2dc0450abe1574056810d006d612e2ee85e31b01528e04d874ca90b059c27b94849b0b28dc32c85c10ca249043598d849b2308fcba040d381a6))))) (q (q (q (ReplayFast.packedGroup 6 0x103c6d1410b819603dc0a1803d014a3c640028485091a57f41f1810b1d7e4bdc2e98e3d0b3a1c9c394800f1b5e61ec6db459d81963c640858ebf014a4bdc2ce45d381963c64002848d090a042c75f80a525ee03dc0a195fd07c6370c0fdd5e5001f4dcc389800f0175042e0528f19000a121424695fd0ba2170420c826f021607ec7988edf0ba6089c77b41fb821602940fd8781045608a476841fb9e32156c1dc81fa8f0309bc07b95cd0195042e2e0826f1e320014242848d2bfa174420c878102161e542e9c7b100a60eac3e9410b814a001478c85c90ba6156c2af82172b52042c10896b5041d1f4e06580f702863a8cb098e712caa391a3cac7810fa60eac029800502ba1704052826f1e32121424695fd0ba2106406580f702860f8c1e2804901824a9405b8ea32c261e5472c96551c591f4e3c0800502ba1704052826f1e32121424695fd0ba2106406580f702860f8c1e280490ab61ec406092a51d6a1e549588ed68f630014ad38f228f2b00f41dc861f089a1eb438a95ca8f0300140ae85c1014a3c64242848d2bfa174420c83c50092156c76d8f31045203049528ec500a21e040fdc3af03f51e060658f19000a1214246826f0b8257f42e8841901ee050c75196131cca595471c459d81ee050c0dd426f814a032c07580e91db508ce07481ba83bb001478c855b03ba4ac4b1f8e6283bb569c6f541199ce258fc6fb40a59e3200142e08485091a57f42e880a508320464b1f81dc823304640ee422d81c602aca7295fa83bb3c640028485091a0294b6e80ca823303dc78c8005078a1704242848d2bfa1744052841901fa032c02495a7081e04646cf8df71bd6373c1d787950456087c6f195eb1bb9046607b80cb01ba050c01e8f19000a121424695fd014a0f8c2ad855f033e068c6d18dff1c8e38ccb05826f26e661d471440f79e3200142468e1c814b05f42af855904663c6475f8005091a032c02486650cce03dc0758e811c2a3aac7328055014a61f4bde80ab25ce3b14777871902320afc0aa8f3103ba0b3c09a40f782fa3c64002848d019603dc70195171ced03de07b822d02fa03dc2af855904663c6475f8005078a032c024859d046e1e043d8819b1c42157c2ac82331e32001424680f700920f1411b817d1ca63afc732855b02aa3c8404a822f1caa398c738841f17891ec606581431e3200141e28de31ba637bc6ec82231e4237ac02983ab1d451e0606581270f01167606580570b3a1e0651b985c8b3b032c6e7819b1c4116661cb807288230eac990439b875e4c821cbc7132bc902de2ac855f2b5208cc9d24005800a02dc10f87d301960e5c00280b7044a1f4c10b8e830735101ea878e9e8737619417080cb1d9a3a940d08e26872f0e6cad48e29033239540cf81a11bba0e5c75d439b9d06543c9d240b7800a1f4ca8780b6872f03ccc3c40b781964e94c3282e105ca3c0c0d08e46800b3d0478c80b7080e032c0da8dfd00090e56b0886f6800b1f4c78c80b7080e54046de82970196052c17f85590aba00141f18389092202441cb839b072a0bacae695a129be380c0ce94fd1c1d0e6e0ca80b6872f3c6420380cb1d025484ad740059e3202dc2038dbd0196156c00280eb01d23a04ad78edb082261f4c33850f1951001605b8f19080e54043e98db31b7a001414b80cb02960bfc1cb839b072a371c37b807526e61ec4afd85991c2205ec7314599880e16640bd8e728b333854701844d083e187c6e594271c150e6e78c840709223854708841f2a2e372a1cbc0b71e32101ca8087d31b7a0a5c065814b007a4e4439481bb01950e5601f803b10850a5e7608e8328810016065814b1e32101c0248559052e0e541cd84470f5a1ec438a87bf0986166400284911c2200f405580751cc60134a2095b91bd500163c09529000a0e5c2c98a090a1a25d21cdc0cb02963c642038f1b00a6129c71c815329be3994751859d1c290e5678c840701960654ad74297829612fc3de878d052e03ac0748e811e363b6c1cd987d30d10a5e25f87c1052e0e5478d4dbd9e3237cc05b4db39e32156c95880cb02963c6405b84072b5a36cc6e18f3101d65404791805300761bdc38987d309220bac70c8e092cbe054c08081329b673c8c02980cb1e3202dc2038f3101d656b40a595010922386401e8dbc8fa73c6405b84072a02032c2ac855d1d8e36fc3e98db31e7a3cc46e195ad01d612442088e19071200f41de8f2300a636f617586f71c121c4cb2a80ab1ce136ce78c80b71b7e1f4c0658ec7080e54042ac855d092236f47798eef1b66383429580eb082200f41c483bd1dd6014c17586f7094e1c4c71880ab2caa39726dec0b71e3212446df87d30cb2194435b80cb1d8e101ca80850f1d5a3ac47948e171b7a03ac0bf936b020a39a2758c6a515ea14ac0ca8db89d5b3c642ac855d0cca194405b849129ee0e241de84070cb21adc06580531e3a3c6c2958eac9d4704149b54dbf8ab2157c10b8dbf045608940f28ea29b7f085c2ac855f1dee088c0f28eb08fa736fc06580e31e3202dc20395010fa61244ae68e188fa73c6405b84070fa636fc06580e300763b1ca808df32c123baa3e9cdbf0cb2194435b8f19016e1f4c75684911c2d1f4e6df80cb0cb2194435b8ec71e3202dc20395011be61f4c756c6a50a1e2bd23e9c7d31e3937ce2ac855d077a) (ReplayFast.packedGroup 6 0x11c024867f0bde15da1e7c507079e4a8251bc40714da228c0228047009228dc28084971242075c5e28c6998d245f48c683f10a764612634c04700920fd41f9917f0a7645ea5e2c043008e01247b98f6f1eea0fbc29d8f70946f101c50d8a09146e10c44df4a3794ce286ca47883f0de2286c27d888f808a012429684b7111d282602280490cfa4e642038a0313ca082450d8a371412265251bc407008e499c51a8a03041229b42f18a1b124219e44f2957f137d282627a94130f9a20fc49088a3296229b24bcc55126f125d62878702922b12ec34286aa911f142424b4843808a01249cc47d389a6125a3d8c5dd0d8d101e20387032505101e3d885130a1e142427984068f0311046a94407880e25bc4f492910bd227e443d88f90cde523cba1823f056220d441f89372e8249e437896ef064e27d40ce9324880f1e040b384068f7b06740cd900a8f034a443c04407a50e1e4c3e6883f29c24a4420389868f63144c28484f313fe26341e6889d12360ac40b3965726651e56220939c8f274ccc2dd981e880f19bc203478195ea27a450b897302ce19bc3b8c5e928791cf60d2908e8e07011402485d38c9a196c24e459da1be53b484244db82ce161426d4543aac61f2229cc12d2ac5123e1ec95c308291206202895c8833052482b4407a91e50cc43743bd88ca10521b6c5e30bd6220a13bc92d13660c14477427592aa246c1828a6084df17ac6c842098a1e4eea0eec73d29a104bea35849a82170cdc158974881df19bc91e86c5306625bc27993b913e9032e028804d21323ef407781dd04123d6c09785f10be6078c84a90d501964284125888f110a042c2b190c9081242ea097c0ef2a7609bc2f7812f04ea4324028909901de09bc2f781e3212a08247ad83f112f2158c86a427580a24264077826f0bde078c84a82091eb654ec1df86292f12428486a90bb0496158c442426f809a3ef4a9d826f219203d4956426fa1aa042c1048f5b13060fc41f990bb21a2143c2428a15219a14ac0c6908e845b03d423041dd83ba08247ad41dd83ba01347de8051213209c4850824b2b924252104c04d1f7a03bc02e806300c209d40ca8189031e4324868908f207e14a4ae641dd809a3ef4028909904e24284129800700c21d34a8b8f5a825f42ec08cc3bd2f1103be0268fbd00a24264a9d8e431c82046404680f301ea4324077827704f609f485a85d706da435431784050dc6042c063833d14b503be0268fbd023203d486480ef1eb603cc850808b00a24264a9d812f042655742c1909521aa18bc125810b111d04be0268fbd0232022c0468051213254ec721812f009a10d47de412f8412083c95580b18162035a08cc04d1f7a014484c953b1c860464097410b8216187c850412f819e00bc01680af01624aacb64839e823301347de80512132390c720964101a1042e30c8051213201347de80f784e2032e11780f3055501be240848f0cd501b611397f680d717ec2f19616802b00540c7801500d605f40c4800f2ad2393a035c0150e06010c2af855d29550056007800506e619943288dc701ca03dc00a949d1cf9005608580f72a6a003c00283730ab2156c0658015059e36141ae8e251d1e3a5cbd68e89094e349cad98e86802b032c6e380db001e0054c3e835d1ba90056065810b01ee54d4007806b00de01b4002811906ba3a3c73c97ad1d120d8c2538399025e1e4c00a95c48233032c007835d1c49032e08580f7001e0464a8a8d850cb2194435b95352b663be42ac855b18c231a462080cb1c110466a8a8d85122a046472582d51d9d0466a8a8d8506aa381a085c10b1b8d03de6e380e71e6a03dc06c800506e617441e381192b46144cae14119801e3a6207bcdc7001e03dc08585450a763a42085c0e71e6903de6e380e501b6003c00283730cca194407b810b045a09bc0ee81191c4909be002855b1d1e37c476e853f0a8661f43b88f3729fe0fd4647422d800a0dcc2e885c10836150c74c41dd8a46039406d800f00d601bc00281dd1baa39f4744987d06c6129cbd683990f1a1ef425f41dd800a0dcc33286510233150c24a410b9b8e039c0078e8b021614e4797410b800a0dcc3328651092903de2ad855d0749003e07180dd01ee56bc6cf800f1b4658fc773400f81c603dc00795af1b8603746cf987d1b5a54d46db857b02320154adc810a823300142ac855b008e28842b18da88217038c07b8da501ee038c00780dd1b3e56bc085819d1b69042e13993ea81ef0374a8b8dfa819700141b98f0b0af63a72052c68d056635ca007d2f72a2e377a002cf190196029400292f71d7e09ba002c0cb1e3200142468485021657f407b80a507c607740078dc7045a0464114822b044a101c76841dd821603dc78c8005090a1234afe83e30196077411695a71b6d07760658f19000a1234242810b0b8257f42e8841903ba067c00295a71c6e103c731400f81963c64002848d090a042c00795fd01ee050c01e83e300a61bdc1d78dc7045a046608c87070e2a01cc725840f1ce504660658f19000a121424695fd07c603dc2e085d10832371c116960b0231042e78c8005090a3d1478c8ebf0216032c2948f34801f3c6400280f701961c4c055810b090a1234afe83e3001e01cc2ce8ebf0ba6595471c85291c7d174e0858f19000a12140658e650a5239aa2cec0051b4a)) (q (ReplayFast.packedGroup 6 0x20d42bbd279246e4982247c047009217cc2bb40efa46e1d52069c0ef01a619f49cb80ee81a7123c0698049008e592c4a1488383d64eda3fec04914624cb452840d3891e034c4418049008e592a069c48f0ffa211c06988890c0e0124023964b1349222693f80d28ffb5dc4069471d809e584a247c71d091d1e5e34b86b08e3b0824077448f891e03bc0698045009219f438e893312761a2c3cb849d08d211cc49b89550cea56123cbc71d09e6151c4aa471d8e3a4f2450b471d8e3a212442387b7279203bc33e804500924e6c4ef83db01a6504c4c685130d1a0114024931d092d1c7694280d2891f034c247868d106a48dc3cb871d2636034c41a923713a64f9c4d6479781a61a34366932f0c0e26a238ec087004203bc308839d2da1123e41a923701a624cc9f3892c890322349db888884ef17ecbee40ef808a012413b848f090203bc33f871d123628c40eb87970a1e2f1424b4797808a011c024850f18d2125a38ec481091e17b4077866d0e3a1b0c41a92370cfe034c3cb860707964f9c4e6823f25e51e5e06981f7125a101499789a881df1c74077891b0ce603bc38e891b04ee283c4ff848f079a12042f68a0f13fe277c23580d30d0207dc11f82b112aa1e5c2028a4281df257413b8a0f0e3a123c3fe80ef12ba09dc507848101a61c7441e8835272648dc47c94d113da5c8469389f48ffb034c3378681008a012480f883b0fca1ff4353495d84ee283c24784810bda034c38e868112ba19bc4ba97d9133925d606992ef09f236244cc495d8092011cb2582770e3a00840438a310e06164c3088a43073a25d42c347039462166c52844818e3a09dc02280210092021c24086111a4e2274441866f12ba21ec2808873092e1c0c25b8877073a50142c3888892bb034c44e895d091d1206247827701a6120433f889d141e257443d4a0f808a0124239850109391206069871d0d022234441859b090221cc9f3887692c711cc28084ee92bb4bbc43947fd896e143c24b471d84ee143c24780d3008a01244ec871d145219fc6938a61093a04ac23985fb08c627e238eca61091e1794069867513b21a2cbec89b288c70f3427c8462891f09dc0228043008e0124247898724ce143438e8a28891f09dc0238049091e1ff4447d64b12ed1ff60228043007200840238049010e499c2868497082a4ee4217853b144a0e747cf980f2452419c901920d0286038c2d095ce891f09dc0228043008e0124247850d0e3b125c20a853b268a48a2247c48f106a21bc4c6926511d5123e4b580d3246e4f9c4b143cf998a258a13bc3cf04ee123c44780d30d021c74202897d0b264cbc523898c8e3b0f3c13b888f01a607dc49342c7860a0abc1634567809e1c7213bc48f111e159c50783cf0102021c22f859301a6020c023808512ba09dc44e8a431372075c2028431063e09d48b742778b26034ca47883d107620d49c98759246e331443989a9249a10144968277055e1ff24aec8ef1236331496b948e8acf283c069888f0d02123c2408cc510e626e427d895d0acd354e02180491f4248141f8921a8903291c240889c941f123c44780d31342354c507840503ee24ea6a9c0d3142e1a042c996fb148f19c402280491092211c3f286ed0d4e151c25b84f3092d28de3fe924c911f0f3c57a8987111e10c44d9488f81a60f3c2478af514c2261c51b89f909f6151c41f86f1111d28de97789b294131104abb448f8092011cb258a0b14520f3c4bb8a31291e20d491b80d3198a26921e7c0d3008e499c1e78407091e28c42cd8a3714a1123e06983cf080e011c933848f1416166c51b8a12891f034c1e78407008e499c5048a37008e499c04080430092021c232848f0a0e1052504c0d3003a006c00f80211412166c2f19389149628de2f892409413034c4d2836d27111e562ca8a20891f27d42cd89ec880f298402392671452178c57a80810086012404389b3271227e4283848e879f034c0239267080e18443ca8af5145229844d985e3271227e47a583ce8f2b011c93380490f2a0db43378681008a28dc35384b7092e2824279850713da49bc4d24a378cde209c37686c909e63612504c04724ce0db433780450092125c27986c90ace20d491b8cc510e625760eb88ee8f2b28c444e89b9198a1206425939329a2246a203c0870102010c0248513077904be33782bf289d034e0228047080e282453380d314b21904097899524ce28d4338848114da24848349195057e490c9e4457f8106011402480870fa512062038a0914ce1a0c3438481148d04be2038921080e034c52c8a0914ce29b433786410f2a280c1e684f9203e20ec41a87e5261a5984097895d080a291c2fc83410afd19060418081008e012404280870b36592c32b412f880e2824533866f008a012426c84690c8204ba3cac40701a629645048a6714da19bc022804908e628dcb9d883f0de2354c33f849d0a021e5450d4d5394ce29b43378a59146e5cec41e87ff0bbe28d4b5989be946f11cc1f18a5914ce020402280430092021c279849d0cfe28d44df84610b3610cc8fe83f51f29034e20386111a4e28d44908a6d1aa6034c4ca8a3709f2280a069c4f301a60f3c9dc8a0309ee286a6c2c083008a012404384972772134a6a9c4071412299c6938a350ce2228ca58883d27265344c26840512ba0abc182973c9a4f) (q (ReplayFast.packedGroup 6 0x3e9412b8ff908520fdc12582c50f42507c44e4427802e020404383e308c2006c06980cf008e03247f542558bbe123c33b82550d85095e0218049202e0fd47a842558866177c30583cb0102021c00b83e308c200e400d80d3019e123c00f8085107a20d43d287ff0c4a095c2138ded07165c249168255041e3fc212bc4330bbe034c022801f008e021412e825704b65c247618eff1c263aa410682e1057e3bb201cc48f002e00e40698081010e237c5368a59137e17fc33b85dd0c82286c232843910a62654421940090a700e453685dd01a6237c2ff804300921054279973b108720f43ff88530c49190601c801714b226fc2478843107a20ec3d287e50c81214e14888a28c8300e4536867701a6237c320850d0a02265450184332915190601c804500924eec24b8a6713ca12dc32086850d4d210e01c801714b229b42ee9555091d20de2ee96f28fa717743c0c32d0ee5195e15f911a891f23d406988a700722484040801b0042021c06788ef09020e749eb890889030084043839d245901deab081d724f220c200bc01700ee101e33e939680ef005c41b80490cfa0214069801f041a4edc03b85f1265a08244218481091e25545188a43131a277c50b89ff055e19e42034481810a034c00f820d276e17c42ec8049265a19dc2408657118622a446288af116e22fc45d85510562101a32bc23d0cae250c4a28853124d195e11e865712e625bc19684f719d5195e11e878106ea181432b89f08f0327b432bc32d09f233aa240c08501a6007c106861910d6120449d887710fe21ec1578553080f1a44a2a40178072005c20396ef1a4e28d2203c017106e101c01c8083010202140438d270fa6195a203c78110be2164203485f9a4e28a242cc2af0072034c0418081010a021c18286871a4e230c4f693ad065a1decb9887cd1442195ca3789ef290a282a3c0cd271285005e41b801710be5bbc3c0885912a91f4e04180450092021c42197a70a121f4a42fc0170f0220dc01c8a6d10b3178cb7947818072034c46f96ef1151005e41b867901a6007c04282cf055e083400b88d3060a1e043f388648f0300e406988df0b265a9c4624017810a020c167831f106e0abc33c856110b2217c53085e304824eb41968ceb112a1de43bb878103ae4e4c39f87590ad60b34bb4825130220ed40a28301002e4daa42cc859065a5dac44e4859860a011c9de85e301a60b3c42c8772906f219c01c89212dde21bc48d8c691226239406988a70bd608f441b86871236034c453804500924eb4159832d0eee5d046c284f30aa24dd424e486f80722484b7788e5010a034c00f820d114e246c040801b00924cb4b2c8077276e240c2f88675019e23ac4338fcb2e8613ec47e48538c0a0dd241bc66d0072034c490891b114e219cb7785eb047a59bc472481d8d3a0d0c36e42638482098a3cac5bd0f291ff633c94bc8f0328a4b8788948e8307cc5bf45bd8b36164c51c448f8aa2101e6938a308073123c0698081010a0aac01c85bd008e45b201cc039091e29443a084068b7b00e448d8039113a1e0401c81d7146219ec2de47818072101c53086810afe246a3a0c291113916f602380490ae9123e20380391236123cb8a8a60891f00e448d8407091e08f430c86090086011c02487fd0aa2179c0eb80771eee46042f8898d07d60fd438091910a121f344ef933513fd15fe1589512891f00e444e44078072034c46c43e98bba17ec11f8337257d0ef6340946486db0cd4203403986da00e427983bd25ca034c45b88f50cee2f14b9d43bd8bba4bf201cc039077a15fa1e7c4fb0882485a1dec3bd008a012424b84b700720db433e849d08e60f3c97289c90f0227121e7c84d25b61bc4aa889e8877b00e41b685dd008a01241de8973079e19f424e896b08e64b944b7884709ee1bb436343cf807215fa1dec03906da186404080430092021c1de4039808a010c01c8021008e012404383cf0a1e125c1f48415085e14ecc07839d2452464c7cf90672406050c906822501c6573a1f4c0450092143c24b84b7079e4eec1b68047130e53e444743cf86da0f3c1f4866d30650fa61e7836d0bba17ec50783e908c660cc337820913f10fa650797cb13890f3e41a923704120f3c4ec93e713650f3e41a92372e420db61b6890d0cee25d21bac5e90aa2075c1ba924d07d252c441e873f079e20121f4c3e907ea61642de43758bd21f843f5877f10021d0441d825107da52c21b6cd27091e0db42f4881d06e90f3e1f5825086eb0db42f480d30072214c453886511860f3c93281d7047e5aa4158883d10764e4c39f87590fca4934a68824d30225f04166837504560514a6c92b4891f19d433b8d84879f034c34588b686db0f3c41b886f10e6349c6c48a4706da123a523c50729e9257630696d0906f0f3c446448f90f64e2443f440784825d7a1e7c48f18d2257441b9265106a48dc06983cf1b12261c52388ae879f499441a9237080e0f3c4c34407a4ca20d491b8407198a1a049328835246e034ca6688b2906f31a40698837114d362628693b898d319bc33b8912891f31a433a8677091e3616693890298d3257406980770be220dc4574bc5906a49e44e64a478d0253324e6c335249d25d6446895d81a620dc465493b8be221ba49bc2b112f124ce157897891f34b5cb9d448f944a260433d848e9113) (ReplayFast.packedGroup 6 0x1cfc11f8250921b178c9e4938f10b51e7ea47879f2921242601d80412d39240e18e86b890b700fc02086750ad5005e00b885a91fb005c94642b9802e0ae22b7c0170add18d600b863491eb005c97848ef802e59ca278c01709e111ee00b847a91d7005cb3b48e5802e4a3a46fc0172ce9236600b9380846f005c11b4493802e124a469c0172b01232e00b9582918b005ca0d48c3802e513245fc01724690c5e00b83169177005c8b248b7802e4d621ebc01707ad22ce00b9302915f005c97348a9802e4a9201bc017006d025600b8094914f07cc44a48a3866a600205ac0b507c12276332942d000922565bf92eb2ead223ea3f86b8911b199432d86610ca6567243fc807306921ee00b83c725c521de96881ab0346424a0f6c32f03d90f4e1f183d28f77180c3dd441180a61042439c339297112062f58480858b0ac41624737843a1cda437c68b1ae521ae199983a835f0ccc0d748678ce25012042c4330109020e27a808283bb08fc0ee48658cee5f0242fc5cd0b111fd630187f490b30cb4c2048538bf65fa2421c5ef157d032e02780ca90230d0414e81ff05011fc6199970c8fcf1734b9c47d38d1650aa3cac6790fcd1cbe33c95228e370104ae743fb8bbe0fea00dc3f1001a1c1c05d80070026006a208c0eb08211c0e8b091f7034640da377c6ed24ae0ac4aaa85af0641192e8699033033e45722bac19b1f75137e2ba8a710aea287c4e184df0c96265a26fc4df0d6f11cc28f94168c83040c09d871a8aeb19042ba88f10d6e211c376926510e91ade02d928529964cbc4d5892f246622d2325c05509f610c4813805b242e107c90546419376247419b930b108e495cab0889e8aeb147c2ba45bd82960524355457580b601546ba4573834606847de45078a4a454a26fc51d00b6015426f8d75244a267c27b89ba89bf147402d80551aea268a247d41327b6202a240c23f30621b0a213c017250110769e880d501a2119422f80af0c2258aa1cac03b07290fde7c38fa10d4a3e6a1f5c5db0bba318a1bcc36307520de217bc3b1008203ac0a486f684eb00ec06d86e884af1a6435b42558d0a17f41c985950afa1fc4212424d85e6531c17b420f8cfa1262104c0e32bf504be2ed8685097655ba069c5fd0f4a10cc3254087a6f61a1c18296a305b102161e585fd0849020e2209413261a1f5cbb04049847e0ac40eb86790bce20f441d883527261cfc3ac9279249a0934c0897c1059a0c9c1da8227028a3a8a023c2af060a1ff2022c77b25b21f3442084df0b5a1b1a010c017004100e600b92e8804308dc359401f8bde590a00ec01700ae4e3200dc04107e20ec41b3401784aa00e424780d3008a011c010801d269a007c00b801b11b222bc46285dd0106234c3419069025e465200fc047009215d4b3285728037007c04280d3007200749a6820f003602068fc825f2351005e01c801d269a008412a80170f2a02040418a3d0b2228a2041c01d0072005c1f5408192fa16444bb401b803a006c04080d3019e404c00f808501a600e400e934d041e006c04080cf091e01140238ff31fda3e9c12c82bf1ffa0d5c801404381920ccc809401d84aa00e400d808101a6033c00b8083008e02141a18043063e007404389b9131a298413a80c924ce1c0c80140878042177400e82570f02123a00ec085010600e41a18043063e123c12b82af003a04c419580210036020406980cf11b2234caab85dd060a4d4480281a5215d010e2478257055e00e41a18083003a04c419580210036020406980cf002e021c10484650086236445988bf0cee177421c90cb26a2069481542c58cee5d12021c081010e005c104846500721a5412b80210086012416284150a0e107439742c584aa123c3e9898c84af00e41a18021091e034c4aa88371151008601c801704ae0d0c010894a84af005c1628257144a00e424085bd025609544c083eb8102010c0248087295a59b42df85cd083a106c29b84648043034c00b88cb0072120451c81f30d22294412b8a250bc6007c00d801d0042292c247832b04820e7e377924e858b005c01c84811472021c010839f003e006c00e8a4b01a6232c04080cf13a60e4c064902084af095400b8981008e499a12ac255002e26b412b84411342020404383e308c200e424089a9058a0fac4d985951aa50fae24789b9007212044d485530cee012434a93950b7e266436e956b0d1e0cac1a1899d2cf624b2162c2551352005c4d68081010e0f8c23089a50b22354a12bc25510e6034c12a88b3002e26b42ff89b90bd2123c33b8081010e0f8c23080430092021411e829105563df48d98ed907ea0fac97a42558102021c00b83e308c2034c0218047010a0954465843305563de4432425584aa17b411e8257079600e42478017058a10cc5289265107a5afca378a38858b020400b80d3010a0aac04383e308c2006c067848f00860b14213824b07ee3d42162c5ed047a020400b80d3010a0aac30583cb010e0f8c230848f008a011c82991691db20b1491f9699102220f431286c314a1095e32080c904ad095600b888d04aa2272320c039091e005c219843114a2284c33b851513a64fcc4fa43f781a60114021801f008e3d647b88f7d057e097412d8a4c84af020400b80d3010a0aac30583cb010e0f8c230801b019e123c0228043008e012480b8f511fd6)))) (q (q (ReplayFast.packedGroup 6 0x504c3e4840108fa120c2348653056225e46c385b12572366c04196ff1b3116c61c1852f0a1e35dc2848d5d0a26333ca0987cf25b216c22d9c5df08825e322d8cc791aba0cbc0b394868b1317a4ab294128a5f0e0c28484690a26143c64b8d1b1a4a34dc5ed8677294a502a26cc677056252cc3644463ab921622200c3830a26143c2848401192e346c69293f11a6d0b1619682c488030e0c289850f0a121a142008af51ab633349f88d9a88031a4c1c1847d0ca6100495c8c78880318dc1c185130a1e14242008cb127e6350a200c38308fa194c28985090d26100495c8c4e88031a4c9f892b918490e0e28985090a5e1f042d883830d162ebc9f88bce870716c429787c109b2120c23486530a26142427985b308c62f3c5d8838317be19d42a387e9107620d45f187b7246e4cbc2008be0870717a4996838317c5118e27985090a26194c234848309b214bc3e085b10b66561433a87b3102a118c5ea932d17a51ece23484f328ce20d42418513176a4cb43d88bb688c711a4279852f0f82561433a85090a26194c24184d90b6216cc231881525b634b430086090f6a1ecc5fc840117ed1ece9968b2324ba10149428ba48b672f945dc85b3102a19d409596ff17f516c629787c109b21424234851309e619dc3ef87b30b663284a00883b106a48dc36685b112991fa647c92e48fbf11f43e9c65b0ca61ac23e0c52f09b2142424184690a26143c57a84f30f821f4c5ee8bb3304a118c33a85fb17d64cb45f747d38cee609464c93ff2e6620d23e0cc8d1a1e4bbc66847b38c6e1a2c68b85b3a67a561c9f88c928a5f136423e865b0ca6142429786b11ab114be23484f324a51366284850f0f66144c23487c109e613644248847109a1edc1ed86f10b6612ec29797b9249514be2d984bb0a5e33843e993408b6735049a58cae89b34f9c67693e709e6338434086cd0b661b4425d946709b21f5c3e4852f0f6e068425847c18d02346464a8d2328161f3442696fb19b11ece28484690a26143c3e087df0906194c289850909e61ecc33788470dda151c9ff973b19365bfc64f47b38cde1a0423484f30fd21ecc366883529f51fa69f3850f0a12336a3d9c7b30cde1a0425d84b1248a50a436847df8cde2f3c6878c8b291e20ec41a927903ee27341588c3716c253242028d128f8313cc2348b388f3b5d8c24c4799820a5cd23aec3890cfe12623adc0e72bf51b4e2a98393105519ee11b96b08c872134368884d0da616d4321877b24d5169e36986071a1115a634b8fe689a3192419144018d2e25741c586b1096e12ba054c0a901850ff68608527217d0e0e97e92e4861b19dc48342cb8bd215a2128c67d098e1a5435a424f878603e423041c19eba3e6c2538f9281df0f0c230406788b60702032c6952fd5000e001830d00ca28bc33d8067129229aa033c30d098e019a034c12d260249fa033c25100ca0c340018a2f13ba1804344867b272e1ae44a982ff12320abc19e812d26f90196186800300ca019c128944b1466278c33d939712b601a426393fb0d72264c077875b0f4a26f41c9808482171734be240ef807e00f417f891f0cee0b2a034c2af123d019e1288553289600ec01f80411466218c52b85ef248201a445089bd11ba264c2f5823d07965c2439d8799049e59e41fe406584a20194344860100cd01a633d974f070622dc268890280cf019c33b88ec80cf042c4764065861a000c03281f5128252a442484c700ce19dc4804067807e00f43ac86b905fe2444480406584a20c3401d80410cf603bc9f3884b0f364e5c03284c727f624942f483cb08020ff4279875c80cb094418680ef0726180434493e710961fcc2be88490f6e1d643d2800300ca021401f803d098e4fec35c82ff11d219dc48840658a4601a403385a70f5e1f04096806500d2130c25947698676229a077c4c701dd15ae42386ed306503be33d803f007a23cc33b93970d7224c417f82af0ad603bc165456b8d125bea186c9d70006289c12889b1061a4fec4c2430d8c061a3c52f85530bd20f2c1868799100208fc449430d879617a401d80410ad224241fe89f709e610bc219812b038617bc2a693190a2a2344532976d10965bea001c2510aa600ec02080030bca0c3452f885b0fc21fa43ef879d13ae26c430183cb2fea0ff4400812b085e18cc151922a861b000c18681f50ad51d7621794568ad7179442d87e90f3a00ec020856b079624241fe84f3085e131ca2b456b9256179442d825128961f8491b89bd0c0249fa2b4c03b00820f3427c8400861b07d44a9830d0cf22462186c4c70bca010401f856b0fd61d7435c803f007a0bfc488891883eb0c5434c97e680070944443890d13162114ba98a4f252229ac34485db0ad21f843ef92ed0fd61d7491b860104a61b3c1958003067a254a001c1eb00060194033803f007a0b3c18a81f52a1a246439982ad0cf21da418682ca908b235c43089fd112a29ac34494cd109626dc4fe83d1108a226a44ac9b713ba1a3c3fa85810b2207cc52796ef12a521864898a6b13ba2184998833f10961fcc88489b7112a5fd40f98a4f12a60c54465491388e65e62488c2af0595230e18e831b118623942a7488794be178c42d877f1076221c4494907807e00f4b8d488794be49944884569807e01042c8856884a3290448388870bd600ec01f9265107a) (ReplayFast.packedGroup 6 0x276407180eb1ef927667b080e7225526964d28fd501b63d824ebc9d713b2039c0708f4c93b33d9406d8fdc93af038c07580dd1ea1274e8768fe5034a424a4e4c19f1ff52716815819f219526fe0a4813d207926f6b4b8702937351d4ad549b781ba40aa4d9d1f30a5247ba1cdc39b20a126c6a8295031ff126b62ca96f6935324c42cd8c7e934b038c06e8f4e93431a4cb3d499d8a5246f2311c5dd0cde188a4cccfff2266067c852499589ee48924c9c801157a10e455b430f844e0c3a4c0c6152d951c36887898122a90c3e0a2870d061d263612393d50509205630c9599102a2d1a4c3c0df1fb926060cc90ca92fb3f340cf907492f301347dc40119ed60394008497781be03947a64011a24642447b582210496004438e436f86de12724a6c0e9129925d686c819f207125ce1dd920892df067c86a496b833e40fa4adc19f1eb525561dd83af20bd253606f8fe4873741040cf8fa88467014c1cd4121828604849578232929709ecaae4949a4820a8c135494587624e1a20bc5c10ba2105a4a1c943043a08ac11391969287466c10d91ac92830bec06140698d1601a249dc4bb291924c6095844108723212496c59b2e1d077615881dd2e321e52495c3cd245d249e83890df033e3f1a492c925035206740d38fac924b16740cd81991f691cf6492873d03323ef2492d0e90e7a3f82490d5f70a31247e0a2936a9237246c48f8f9d07de3e3a48fc3f107e6480248dd1ff1f2e0fd490b401b8762006a48ccfa920860694820491386fa00da3b2c1f307261d92488c23f0bd6315c190490d82ce4c3493c947924712426349846b09f24a52360c6770d8102960b380a4920f08fc95f490387a217f497949018bd660a23b2c0c90c164cac0f787650b765efa47ec05511f923e60e781e091e70d8caf148ed828e052c0a6904691d300ac06748d781f20f0caff473d83361cf2468c08f2e6d232e3a394da914f3f0c86d819f20d9226e2a882b10d1e5a342d54843805a210a44acaa9025a2b5a449c1271fbe06640cf8fce910f0ac41598baa910b0acc5cd480188822002440c32d066a3092430d0971fde067c892485b8bf65d62422c0f101e60d7a421c02b057516361c5858c80ef0ac403b482b847e4b1a36ac0c90da9207ea9c9218902b2df42198b54900310cc56547f7811a024c15547eba1f2443c30f91188b530cbc61244cf899e16a23efc7df18b60cb45c147df866a0cc459947c1ab9207a414e82828f731644b8746b58d2a4f141a586b48f670ac4b8795610ef21ddc35c93930eb20bfc51b4745820a040c83846358c0e1b3cbab92ff0d1a30f213cc27927a2175a2d4cab5065a2a1a267c335066229d216ec6772d5106c658081b116062b6434583370da2211c3778a9484c30cdc0b385a883b70f741ef8036838f4c1c85c41c5838a071c26785450c69071e0e388d308b2563a0e4c1c90432076ca8d807283631d1453e826115b206c4572851515de2b3416e8afd0bfa1ecc57f84bb25061a6c57d839328b6165431d881e8f671d149488a7c85bb1d1453e87df15b21d1453e87c104c206c45728acd07260b74555812d0a2a2bbc349874514fa12ec25987b90f4a202c4219240836306c458047458e8a2bec16e8aab03e61a443028ad9159a04b45bf83932d021fdc324876710e51d1616e8aab04820accb5182dd15560ce45668ad90c1603240f7459781ae035401685438116083216ec343269a2becb778afd100e0b7457f859514fa0ccc8fc42dd8d3a0d0c36e85c90d7a0c5416e81eb05ea0bcc32a95d50d690b7634e83430dba2b342fb934d15f6201c53e824106660324134874525aa2dfc56c426184c25f245554261a8de2beca048a7d0c0a07cc16e8aff04c252b216ed40914fa51bc57d81f30c0a0b74984826195b20cac12082b304c10b76a048a7d28de2bec57e85952e521fcc4169661152909863d981ee83632b342a18a7d0c1603240d88aef09ee5d6c1c58393245a2bea0d8cacd0a8629f4064860b07a2220444285230b2e1f2c3e487cf0e8e1e949bd87b70e4a522c21683ab07160e4c57d869b0c26163c0f5981515560ce40968693291a09840d882dd029a03b43f4c2272709165e2358acd07a2165a2a1c46b159a0f442cb8543100e2aaa2a1c7c90f6e150c57f868508d604b425a83930fbf072c57d45438c2e11ac1e886952cda201c1958aab02ce0acc096869309c2150cb5247c1a5222bfa147c531051e1b1a3d9c0c915991aae335849506e600122d8d5670f9516ae2c894d08a5f1a1496a87e5299215f425086a689b30324685448398e630942208c5a88cf0c1434386aa88c7083411886b28803024423343838a5e10041c185090906196c23486530a2613cc2d884d9194a17a45f4867705621b2441d89792d56352c6a892752c9616fc23144d98f6616c42978401070611f4234851309e61f0426c8bbd28261f3441f948f256e304226cc67709b20ac42d585ad2f391f062d8852f0706144c28787c119611ece2d8852f0706144c28785090f6632c46a187c197ea19dc9f947b38b6210041c184690a26142427987b3194a30945de82b30cee52cc36247b38a120e0c29785b10f6619dc2f4840108d213cc158927d0d9220d49869413065e313a3d9c5b10a5e0e0c28484f30b122fa22d8c383182614bc28783831aee14246ae8513199e)) (q (ReplayFast.packedGroup 6 0x14ec29a80c12bc212344be8414845f44f484982d5224d030668988950a7a545c060834317bd030668982090182225429a853d2a2e14ec5da8357194e16741179545290604445324bb5912a344ca8b853b0a7a2ed2653cca70b392b369a688071599329eaa281552906576434e83c5194d344e44a85350a7a065a653d68b0db9328609d8145215d225610493230a311ee63dc82b115260a4458f47b9912a0a445bd8b1f0f722de244ac895155229ecaa78af099170d3c0cb48bf8ca2199c33288be92ef03a44bb4c7fa3c2472490d920f240a436409f80ed0e3531ce86c90a50c3e432a634c61f23f124962df976e8e0f24943834c5785ae0b548e64c3da172426c16890ae94b30c541a1824c94431fac4538a210c3e43640d2903894af3f8c87581a5212128f61a282aa914f40ac88781a521951fc623587f084e709cc87045f588fa1fac0cc870d1436187c86c420994b217d4262853d2bc208240ab834d0b3a015446290e08beb2964af08489041217d41448185069a229a4b7c38121da424c0d39142914f295c2ce420994b218642fa8aef114e148c29e85352bc212340c7847d0fd6276410493730e4e06ec4b7834b147908265fd891b04112fee7c18fa10c3e3e5a453c5f514b212241448a5714b2578430c85f515de1fac0c288a708f90936403824c87030e0488281a120fd0e060ce838094b3296429a95ee979f01fc03d84d2978b2fec82a4a5994b20d6c5e74bb588fa2f145da861f27a5296644e86190bea2bbc52c864d0cb61b5c3ce8ba515f625be4b7847c974b14f4a974aef878e14ec200c40109a5296652c853d032e545c577948306862e92577ca590a7a2bba5fdd0690c3e418a5fbc19b2029296652c834f032e4a0c1a195ab17bf520c4e94a598dba5c0c2e695f692df1fac52c896f033a187c8f745f58bea064c5ef473784b61cda5f0c16726a12f7e2fa84c72bc21a5428c892107be06144e9928301ad2f4e90b91c30c3e489a51acfdb146a066c0cc8fb6979f065ca90969b005655141a6859c978b11f43f5819b20552ed69ee87ea974b11f43f5819b033a4052577c19712fb545c4e948939126229c4be49d393a6229c7e9819f20fd229e0cd81991f7d19ae453866b033606647d8466b9faa0694840402181e600822fac4c70a3211cc30c84cb0cfa1a5435e866b0a12248444e8197093a17142ea85cd015217d40458bb4912742247ee81a521c519ae26385190d2a142449085cd069e1b722bad0cb20c6278c38e44db88d6136a242cba5112615d47ef447da53244ca20bcaef090e11f424284170cd52bbe44e8aee95ff13dc2c4496f95fe440c0cc90b6922700f49c248b392de40d2053c0a70185104e2e085d10825106e2e085d108350f5e1eb891311652ed69fb964328c6549a5d8c6850d0e1a0c61e4979809e25e25d2c89320f12ce6850819921ed2c0e0ae831e95f7055457d4b01812654da57fc19d034241f257ecc7f19ca31fc2198ca695f71af409994830d3a55224fac59b0b2a32ca4dfc9bf13e90f061e083a295df549c20a4ae587de1c6a56cc5510aa635f20e7c1cf03cd27c633f9826920708fc4814905abb227c2057c02d015e2412566c61728892afe5dd8bb109ee2eca55ec93f087224ba555c3af123d2a5623f8a39071129f663a8ba714db5bcc59d4043ad4226a4528881500865bcc6768441190d22ce01b88b306e1299e27b84fb1941299634e82f48caf411432b912894c30f34bbd43978bba1784bbf40ab872e02aa526d7790361254e6c196911af5238e0a18ea2861b254c18688e293b327645264a5f8a52403a4bcc05312f127d64fa903b027e411a52cca59033a066484f4a59a1ea06848364a578a324f34afb4a518c325bac21c97648beb0dcc00295d30be928f651e813d0292427430f90ac86cf0fd41b349d981d22762526c9d901da03947b24a47807a00fc01d8f568023448c89d9131209e0afc0084a43805e5a7a173d6a7252e0aee0e982e705752906c309853036128be1e084d293f328bc111822b231d249ead5859c913b194444e459d924e1672400c9f90491187630e88150522200456296f3151528f609e8149214d093634e824c947315749d74a378fee23442694a31809e28c251acfc9033e41ca4d8c0eb07724e12492c0e9136116762ce89251f8206ac83547078e0e26c24e4c19903424402066c0e9019926fe0a189be930f2724850470781da261a1b3c00d146a004a13ac04d04e9004e02093910e0e0fd4aeb801306cd09d604c803b272209d43838291017128d63839540839b085c0e689429467088c115916a8e1f210c0b6437b807e158c1da837a84eb09d43879518946301440268fae945f45c411291d89417013c5054a2980b208bc04a4a27a15a067c8014a2588d64a5250dca1b21f124c630c893115e928867ff90f9034a429250dd1330332429250bc4410872259a509d2c9141f21dc80a9143033e42e2505c04d1f59280e07380db20551066476841893ff41dc0d090fe935318644d489ad15e927f601689f9806205b24fbd28321c126de07589b693eb05140a1813b210527c6aa1816c93df550c0614927924a249c0d181a11f5527b60df846493d30cbc59f49e5893a1e74b1a809486170b5418549e393c6486c1d7920693c70ee41d5920e93bf06fc0e194a693bb036c0738ff893b3) (q (ReplayFast.packedGroup 6 0x54aa47cce931cda066c6fa48b3844a08ac4a181e322cd13c6b7e84f08e6b1cd474d48a3af8e4582422d193057e419a073d10d033a47b200dc0e7003502f607380bc8833050c20c40a586620292130c4f704c1210e2ee978e8b031a3c2c0447588ea27c23dcc227146508d611a81e080730f1c01c41ef867207ba005c03f00150e5607183948f3b19dc6ca447b8d7e11ea39ed03322ba066c88a47359e02067473647138696283a387cc6923dd167e833859f23bd1b6e33798328bb7419c03990d68b8f3e8c7fb82bf1fd1167e15f91928adb4864a9691c686d357441b485d288ff228c23f832d18ed11fe4518b96808727d4021445583ee311a20bc149027a42aa141c5bf0b8e0a0a17ad5c928c60bd21cbc14320b1076e0ed95f685cf00f49ec4273a5be1892116c5db0bc206c2109d2fb22c105c607a945280873c5465b400180860004af0821302e2545c13942138002122424686190086084c0b8822d108624941a686e0845b186402182e7072e084e021800104265784a8b822d04e705dc1be422d8426060c00042138002122424682e700865784a048213082a576c9f582728427010c00095e105ce186411695db042609ce0bc837c845b010ca0480012bc21224173822d0a9a0a2406a8d12845b010ca0494ef000257840b78a2084270f1c1164171830a0006000948300865f22000c1710086084c139800102fa0df2109c1710002084ca8b817f13a5084e2b683c70086000422a8171042651bc30c83c12a2e1184a5389790c82102c291889522c226c420b8229008211fc8b0456d808600040b88d13281256aa23fc0e908fe4e1222ac04300021a544dc817102fa274a0b8c001008605c41aa86df295a193432d818b038651c20b8c04328121154aed80012b5605c4510445580860d3ca5640ed81c203b47ff4213851203e42a6400180861af400082132906551434e81110db6172457d85c92a4e121c49242138002144c02194090b3e115410993eb0a99084e2cf845505ce010ca0482890425115622a859f0ad911562cf8001008651bc9fd910928121c3c2a684c50992283c22a8343032e27f4482834b03ce1cd2387c59f0c320b9c14494a71a25167e000804328120b9ca3783e32bb654c420a83c129de1b841e283552a5e2fec5e28bd30a461e744f192191aea111c3d687ab0e2a4dcc039960d1f7d000602180012f92520a109d453032d000617380010426143c30c8043072f502451b421384261864000884500865024173854d146d084e1ad80018f720b9c30c80010e7a06042fa40018f72010ca04946f07820b9c30c8197286e18744bc83971a260f1c20084610a46022c45983430696084c4df8943112a59748b087130376000439493852a52167c3878a7c9167577c581835e8f73010ca3783c128120b9c0ad95db038653bc2698b0112f20f145e288b30a1205d499b87eb04262c0c08289430f7122ce2e9834f0dbd2256459915e8e2706ec3938713023a25ac7d44845878e5d1a139c273280e4382421c54d098a5d1a200c3c708011ee65fd8bc513c61ee407280e723791ee638e891f215d1e7607289dc8f17478430f91d48e7b0f1c2a08400864749e4191470f96da467a320c987225d18764bb89a48aeb22548ad447f828604f48204417876a0ebc8fd437d8e7a445a173c0430d2a52b433e834b0d650aee59c912e83f7210c06b41d1878e105209cd1312146067c7fe40c1952e29fc3b98b08808703040bc80c102fa010c28980c1027258fc02183e303a2103c20a83c5174a0aec2919421284e50dc04580d9100e2c0c5fd89bf08fa07ec5e242bb83a2030409c8289284104e60e880430a26186409c853b0f1504e606080430d7a10541b98005027214543ce86d70916105c08b870e8273010c20a8373000a030423f83c503a219044eb861d081e1af430c82891602134c245837d027205740f48a470f3a0cac36b8a3d082e045c23e8bd305760b9c1a2834314620e744a187b90ae91e760e88043018219042078a0e8c832e940ba83c5082918769fd804281ff25d48b14043818207440219421286e022c403834516062112021c043098a132429e80c10a2a290caf385230c320744577840f01fe15b61a68a0e89cb23e42b685d681ff275c23e80ff120a085c4f195cd1789010e272861903a22bbc14480c100860d14a29840f069a1872272c04303a22c0430c8aef0182103c0ad8ba502ea0d5451792dd078a0d141a183532b2e084c4a1851909ca1e7433f8bfb1236280c2ba89a918fd010e02181d1051203042079421141d010e30c81d1269a2bbc060840f02b62e940ba8a2f078a174c36e92830b7e565c9fb891b0086481c83190cb0c8247fa68bd0a5034246c2689c47d12ea266430f897c994f09eca1b41d1898e0742387c3430e1d2f7e06e80e31ea92ed612d91a496db0b548624a6589f613d45ba49c597022db427c8b4683a319f434a86b3069603040e8963f078e103c30c846501f6283a495c241125526c680d819f2179187630e897c912b40cc0cf90d283a307440be80c08c3b18744cc47b98a524e144d883ab0f7246e20e8c695018219f4359834b112a1a5433e80c10d7a1464271889d022e139424e9527272e3f9c36e85bf03a2590c54a476586721d924bec9c522a92256b8186dd09c654c2104c3530d65030610488950a7a) (ReplayFast.packedGroup 6 0xe600293a71d65005e32f950f02ba19642ad855d0ca201041e38017274a5f6c14b8a37032a199c01c8057002a158e2b18e988ccf4e9400283730ab2369c52085639c3a238c73940418cbe543c2ad855d2fb60a5c0ca8563117e4e9400280411d323cd470e8e731b8e050c4a245638b92170431580050ab2156cb738eb31e96158c6bc986f1e4d197e32f866703261992738c07f00f2117a6d3c00f1cfa03946d348bf8cb2197c02c987d1d0622fa736c57b13a139ae01d8f5e8017092c0054a0d95ea28342c98a109cd3618cbc881b0987b09ac9204c1f883e307a583d1ef0a5647c2169cc3d05a62c1a718c60f1c611dae2f785f1145618ca184c22705321dac1844e658d7e4a8a6f7cdef034606747e94e63857e447a058c0b10bad2cbe59d8b2f09762cca5fdcbfb1cc63f5c0d290829cc7066c0cc8fb29cbb1a949134a27944e44ea62bd19d18ae42e26fac485146a0fbc4494dc3857e002a6d1cdf523e122064408dc31b4644d272ccb0116052c1e16b919a91672f7c4598f6c84bf2ac45418263160d097612e91b12332097c7ff4dcb875a0ecc8fd43979b9605241cb4dcba26e0514825485f90be2e6225fc4bf26ce112a1b8c37108bd23b61dd83b52289106620c88ed1cb122060a58dca890722043ef848308820cb45c94e59a26a05140a490489cab2bd45fa81f71741394e23984989c9f393c63d844119a9393e21c94e89c9708fcb5e44678976119a0eec1dd2e1d0c6614883189c8710c4bbe4e41a75a4ce4a734e3f8ce6119a60fc3ab183d38f62a986052f6538e6699830518850cee345833a9c6f19bc33b8bd69c671a4c4994e27a7f6389a718c5ef0c610cee304833b055e527cb974b7f87261e943f9842d2e262dfa145c603051538b630a82869c5319bc60886771b35077619581dc840f09141034e2792a65a4a712c66f0d4d38860a9954a85bf0acca43936d05bd0a2e1c9855308d64b2cbad8e150f96031411d87f31c0e0a2a22ac4551a8d38665d481f7181d217e59e81f71729188e0fb8ab28afb6034684443dafc620d21c7c1eb0d36217a175c5dd0cde165434198330c4620f441d87f30ffe1f94b63857d0c425b14353821b071e10f40a682ea8b7319fcb7f4087855e021a268c4d12d7513862dc84e09c2f1f3441f94e09c2b0f4496797b89c27007c11a86b89c23166ca684e0f983610cc6144e0d85462dfc0f582832481199e32c86669c171a2c9e34e098c220a8caf84e0783d62dfa701c52f1075374e9e486c30bd606c26dec5950c450fee1b983fa8f7319dca4a44638d260acc9bb41d383a6118a355c4cd099623120fec1fd0501194e329865b0d6508863dc86ab22e608848d5470f8e1e46c21b7d7db25620dba4e4cdbd13924502459cbdf01b63f92332c6510cca613c00246ab845222ca333c6510cce199435548018122374a059c0b3100127fe4ff90e5227e069c845481f903e45824d8c9b122c10c5e02b8153062e04d2410d3d10c52189c4104aef95de22cc8e24dbd939236f26ffd0112202069485a4dfd892e0f0ca3e4dfb856e56226fad1ef0a4a47ca17dc023004e092417d4dcf875a373a6f5cdeb033a4b4a6f5d10103463f424e4cdeb139137ce15180709393272483d4df1ad3600b49534defa1da3f940d491429bd706740cc90b49bc7565422e49ffa16627fa6efd1f70342435a6eecbc317a21da45f6495b9ed2256c7a94dd9a02242d40cf91409bab19dc15886f49ba702242324dcb8282372a6e7c3bb2299372e0a690829b87052409e90a89b7f487c86984a7241536f687481a7211d36e608197ae9b6f196c24a4db5866a4aea6d9c3d908b936be239820e9b5b0cbc55a4da9866e53aa6d2c0f9014d368e09f908a9b3f325c0968c249b2f05dc24b437187860efc1b849dd8bd62772103c2070509365618983110129364666581f71845362633794d29aeb28ac31745078a0e35d2294c5291f09349669292249b0b19f4a344911a4ae1bb44884d759aea456a6c1c0912f2935d690a852b243935ce2398d538a3e13aa696d1f10a4e450a294cd9722b214948aa45078a52141c8ab45298a4e14a49084d2781f202a2692d1610a4e488268dcfe10356423a689c5c50b9a18c21bdc00506f61c6c7534a2f945e35da126c343269a0934a8382f2910322045a943f5800a0fd41f78db898ff0cdc63f4cb7a49a5edc1664c7faac24964a71441d81ea1072634d0d12062444a532ca65168a13dc5a84bfba0de3f140cf90dc96db17ac5b64bd3878e18ba5d2c5eb05622db611f86f496733efc12d909a95f703a40718f8095df08a411391dc93f327e489680e51ecd27e607480e31efd07360e689f8952f3564c098d5c94fb0f1cb164a3d878e18ca0e8c3c503a128de00283b507523c8a519c2b126fe5bbc6054a3183fe0bca517c1f718b1288696c9622940705b41be49f5a416554c8d242a586b60d3445b805700aa283a14fc29f054a02524f8c5e909f610c414749e385660ac45cf49dd8bc606c2024c83d009254424ebc6070bda08fcab0933f25b218fc9f749b9865e031a136d3cd04d9008602a8020936306748fb49a9a44a48642949160934b0d341ad870286331774b1487b084bb0c6412c825d1fe9261e99486c692d725ac4bbc977034e06a47df49779fa606ac83f496ba02a42e40d29104924b1e341cc491f8c32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ac9c240eb81ae04cc04480eb236206740d190f928423ffa075cdef23820edc29580d70266054caf081371bd60bb48cc894300a203ac489905481af043c87c819b1ffe06d40158def01a2035c04480f5026a201c28f85210a0a153a6f7cdeb1bde37dc8e391b1081e5514a4190f9006600ac176819b2332250c7ff80512a2e034406b95e71f0603d440391bb237a147c1d58535072a0fcc8e140d981b203426fbcdef29fa46c26f7c19d081e43e26f5c13d02864294af09054815302a42f7952491e740cc80d902b076223ca292c5252441378e02b89d29b8f1a541a693a28087154433a80428f7708f43dd4da78c2e1b7264bcff505aa3efa2c7c69b0b1d32566b884bb0255324ea6787b48d474fac4e944b185b61a8c2584c91825a271245bc4c9098a22da647c16113a52896015813690471a4c512449f89ee0acc120849f0c7613dc0b38823257620d43bd86c90f9a16b499946e98dd24b12390c16707a21c82646c1d901fe1a9441c4c7b8a3251ba60bc30503b11aee35d9451116d2ebe87388be968712ac25090ce9573482425190c493af1ba409b496d866a275a4b4c5df2d6d204e2fc8dbc886b3254175c813192e2ebc55c8c9105d6324c948883716850bae55c8c9118f617f42ee8baf1026325c21a852312da25a417596f3191e072c5a14ab9975e2ae411f85eb0cee204c64b8c8d0d3a59bc60b4c8d8bd6204c64b843527460cacab092d910824af4a258c9290d719bc34096e2902731ec3038337002e2ae22a4c50f0a9110d65d78c95086a325c3c9c3370acf15dc377883524b510d621a8baf192a3234b778c91106e58645a1883d25221ffc6498c7b108616542028c8e88e313dc3c94435982e32545d786772dd22ae2058c4350161086e1e8860b01925354120833302ce21ac0d787790ef64d4c07487470f4a1c8c23882692976522c0d9821b075604f42b3452f8a5e204a6c4c5950fe92fc6120868f03e62fc23cac5930f29197609690cf0cba4c1c3fd91592222066c817490d88d62432693c441087231f21aec35d141d1986932938f1c21193e32786610931326e424928488130acc58c44038812100c2eb436193920d841bb49b19362445a613c6752e852aee12093ec952b345466e8d4d1ade2dc24f4c33313d1299619b8d88948307ac9db8d4e84ff17bc13f4a378bd2178c64d4a0d8bd617a455d49efa7ce33724c4c5ff13111b561e586d4938b1a1ca6e43198bfe0c624d0c7c90d2a558a4c6d77325fd262612094c50c8e5eca13fc23b0bad09e69f5827f04f125ee0b888a2928b059c9444005800a3992058c005016125060028e2085f7001417d4925800a378a483c0052bd12086002882091fb0014bf848e3800a349a45fc0052bd9139600284e4915f00144a0489d800a263213cc00504f102a600280a8883b001420e406f800a01ba372c0050dc9226e00296309013001495047c1800a59023ccc0052a15045e00281168f0f0014aca46e9800a552233dc0051011175e00285d68ccf17ac2f48ac68ccb0904a01465f872652ea2afc55f0255196610d92b28ca317ec3008d8a8c5f04dc09a802b011203422e8c66f1c1517260a988a8887b10f4a5845c1a60e283a2afcd5703ee31222aed80b1b25156e6138ce28ab317ecc0287b088271a0c20944f182960504849441ba1c209b600280f304d9104e2fc972287eb0ccc5cb437b98662f2c1828d0886ef0ddc6f590e903523f821bbcdeb22810c2e1958dee846f19a427840b7812602da00ac13f0029081e30a820683cb0f1454a40af815e51120e7c1cf0f81048e33c889a816f01f433d4043865e2682020ca651389005e2f58906802b0874185400f84461e62002c041083600141b985590ab6157c021807d00b2016c00797ad1d2e288c0f28e86801f010c02b8015002e016c02c804b00fa003c2ac855b0abe048c506823707c602dc0f081b706f508de11b8043001e048c03c807f008200141b985d106ee104cae183f48827010c03d807900fa01fc4f742378086003c00b8bcf0825048e021805700aa391c0cf8df6817f24943744043808200141b98043017e22bc09180411139010e2ae8043001e197c02086671139010e11b8f4b0b9217042ae83f500851576020818f1139104e02d805900ae01042ad8f431d923c7c7718e6c86ef005c2ac855b131225fc2c9897a801f003c32f853b1e8d003e32f855b0aba5f6c11b8041000a0dcc20985c90b82003c74b8e8b07de010e31580170ab615640218cb530da32f214bd6d306ed003e0078237000a0a5c29185c90b8218ac00283731e1a010420980170ab2156c7a58f350086005c00285590ab60fbc2b18cb5197a1eb4c3687872a7a3c8a2b1c3ef089908de0208f4483c701e403f8464808306340208181069a3a64739819d1e0d065607e83c7046d064e0ae88fc8083064c0c68665032a369c0c095a7146e156402081e32b523b042b1429787de3cd200bc017052e106e0c2889c852f063400b40398a76228a00bc0170cb219449b14017802e00141b9862f0836005c14b862f031e197c01c8667878e00141b985d12b8629f403c98708837063c20d462f802e227201cc5c10b9218bc00b800506e6104c32c85590ca21accb738f452a1e22740c783f5007232d214bc4c70cbd005e0c986590ca21acc0c08016808300141b985591cd1) (ReplayFast.packedGroup 6 0x1fa68f7841f23cd1f6e27c89448f6313ec61347998a1e5f0a3c8c0550026016c02c919f083e46821f0c34d0c6504a602a805b0252004c02b897d033e107c862427f804600a41f08c0900aa004c02d805704fe267c4f98393218a032409688bd100e24e213fc60f18121af49fa93f3269e26d451f86390cea1f2c30196cf04fe28b23c4c0550f0b0324009476fa3aa107c8e9476d80b6151c90589cf26de288a3b2c05900aa5c023adc02500464ec23a7c05500ae00940118a028e9717ccb6b472f8d2e260238cc05b00b2196630696508af35bbc3078c0900aa01f41518345288915869e586c68a6b17f4bc244ed8cfe0462275c0f901851026158840889132104b0c447b8ce619c45fe444d8a2a13b427585cd0cb655aa223c60f101110ee3048cac882317f41e5843308510f3e27d9401107a20d441f87a5246e1bc4a2e43b787821ac21d9c0c90c16525c32c82688753303c058c0b1038e2f941d4851528125f24a378b25174e300c1598bc90eca2f5a1d4cc1117920cdc30383b681630ea459280b10256071c5f283b3182217ec19b83b7802e2a6a1d9c12b15ea201c1a28ba717ae04b41978bc9217210e4b6d978687532bd4058812b038e2f941d48bb90a1211741e743a99536071c5f2825315ea02c40958901052230440499323069a1fdc0008161179215e41998b07251502c60e38be50162304457a9251122e0cdc1d48b250c222a6c92a857702c220d423d94f309f62ee21d4c1c717ca02c41d48c1081631afc928860f2dde2e9c5eb812d065e0ecc5928bc90162032480a8fbf069a5b6c09a8d830c610ece9289240838f1f1c60883b3164a201c1a28ba717ae059c197812d038e44121d9c2410f8e304419983b3174e0d0cb778bc91e0a04ac2ee97fc8767059c91d877b0f9a2f5c3a595908753240454d4379a69e13e470b42f989ee0bde3d88835261a49e423842ef89925f3a174d1472032067c85d406f85de01ba160c14901d21fa215ec1672eea1df441541a1866e27a20c1cb07228505461a7896a81db450c5fb910481d71df4bba40d982ce1cba06bc74f0d8502ee0249554806f19fc01b837f2dfd027e0879476803719346db4013802640141ac8fe50026401402b8fbf0696068480a40138036004c47b401b804e01f405d8057057e3ea40c2801582f2274a009c05900ae325c7fa821d1f7e04fc02d90231bf2080c25384ad095640bc81b8015013e006c217853b127e035c7d4848d0912406c81983a901b23fbc15e82c126ee1f6c0c78f5500262f7c29940d980f6015c7df805b2046129c81790370a7661cc03f8079210e4cb423240d7802a009c03e82bf017707847f7401b813e036438b80571f7e006c0398fa8803740ac02b8fbf00b6408c253902f00b23fd410e813f04061234244901b11e61e1400d82f71eaa060c7f2409f80ae3efc02d9023206e129c81780591fea087409f8203013e40ac1d580bb0a6a14f48198fe5136e36e47d4848d15ca406a05dc0571f7e016c81184a7205e0bfc5e786990df5027e02b8fbf00b6408c81b84a7205e01ec04f401580ae3efc02d9023206e129c817807b01ae027c06b80bb2036015c7df805b204640dc253902f00b23fd410e807b00fe080c815801509a614d429e88f31fca1e1417b40d980b6408c81583ab00b2015c64b88571f7e40dc253902f1fea087409f820308224c847f2853d127e10ec49740d780b2015c64b88e68177015c7df805b204640dc253902f00f602ec04fc53b013e61ca05dc0571f7e016c8119037094e40bc02c8ff5043a01ec03f820320560eac00a84d3091a14f47d48fe5020626dcbd7401580b6408c1d5805700b20bfc1798fbf1fea087409f82030d4200543b688552642104407683551fc9027e02b82ff00b21a6417c86550d650276028943e812702748998093214a027c87c81a70765027e04e9133013e587c7ff409f813a44cc04990a503560eca037c2e900dd024e0b980d7237a061482a8093028e05148e091ad078e02ea049c18520aa43e408280d7237a054404f91ad2392024c05dd0f906a6035c8de80fb00ae365405d4093a0aa024c1e183bf236a46ec08e87170f120de42b098172b1604ca04fd0f901ae46f406c87190ede027c1e383b6813f035c8de80fb02a2015c04f8ee5012a03ac87c80d90e321dbc1dbd1c1076e0b3ca7843b7ac8e47221d9c34f236103aea97867d0f3103660c2951d20a9035e0c2905502e643e40828359235a05140c4818d1f06470c1f9951f0eb502ee0a88131005646c40df81a901a23ffa04fc1c3226602760da80d7143626641db90a52c7e46f407580ad01b2013c68b8deb1dc20ecc65391c3133a4e1448981bb12963e0c393872b07e64dcc3c894c10176111c22685e1013e0274b6185fd2cfd329e06b81b50302286a4a5c225043e45b48cc82e11295244e06b81b52a2e26621d9c1b501ae286c1db83b3036a035c50d89992c7e267448943b7807a00ec82a81771f050ece06b90a5036a266450d80ad01b237acb1f91bd01d6013c68b9385194e250a075c3ab076246ecadf91b481af471c06b81b51dca5784099809101d646f41d9963f2a2e4f0c20e43b39bde470407591bd0766578406b813302a6415409b82031ffe03740cd81a321f246c41768943076e149c489c18123850ece1d983ad236a51648dd43b7807a)) (q (ReplayFast.packedGroup 6 0x61e50089f310fa267c4b88a0d127222f411e94b682470364307857900e6114c35e80790046009c014807f0c520d3498487a70492175a06cc1c300f20094011805500ae01f406c834d0556502428a816d0b39036603f807300f2118406c910903861d3a06cc07f00f2070c03d805500ae01f428a890501b20d2c2ce40d980fa145403d807f00f2070c03984610a22241429d8c090d7a0d7c36c834505f6065c08d93fb01b2048c0c389fb08d6276a06cca2313e6242c06c888a82471454091889110fa21e444c8d8910e9048e28a818713f6298c4ed8a2d038e048c095418780b6016402a8057191905de0bb813b00e6015402b8013030e070429d90cf033e45620e0c177030e015402b88a2830f04ec039853f0a8a48820bbc13b00e6016c02b817708a6265c0c3853f13ce06ae25e920c830f29c42f48055002612dc02d8057030e279c491819f1c9243142528b430f71061e02d8057030d05de09d84b700ae070c0d584f102ed06ae02a801300b6015c06e8187a8be279a0bbc073085e297409d8a71124619dc29181c302ee29a40c385dd096e218c03d805b00b2012c02b807d13ce1a14a2f93850b420c1c9f186a9063e20b43ff86210bee17e4b288a48830f0154009805b00ae0eb463741778276143c25b80730a4629c40e180550026016c01180570d42061c4f38a0702ee517c27c814b01ba06ec393872926e61efcb0584c303821c2c6e541878276143c6d78d85030e06960bc9322830f01cc03c8027005201fc2308e13071104ee039807900fe04ec0c3851308bd064621a812d1251061e0c38055002601cc03c807f08ca26ec064857911b5061e02a801300e601e403f818708ca268c06485791181061e0c38c0900e601ec03c807f13a2069426989db0cde06ac232860f032213dc4e39425264620244e78161047623dc15885e30de906ae7388072834b01cc03c807f08be01cc03c807f08ca061c307955f139e178c0d284f7138e4c8c40481610476375447b41a5981227440c8c05b00b227d20c3c073030e015c869805b241610bc253852d0fb21bb403d817730e6302403c807f03c6117caaf876c830f01cc03c807f030e119422f8d690a32183c4048023004e15e4124418789ee016c02b8187218a433c2939093181201cc03c807f08be062c0b99322830f13dc6048055002601cc03c807f030e12ac25684a71e7e119422f860f03165094404823b03220e4c210842325e6288a0c8c9a711e2178c3dc418b93e60e4c4cf418780b6015c904852728be0154009805b03560d3c8f3417780b6015c6df413b8252281c538813b143e13dc28b9224827701cc09d8513132d04ee03c807f2c6d04a6039807900fe1adc22f40818a3e503a039c073010204a452e8a550f26243a094c08100aa015c09484df0276228cc2389d282eb05dc46d413b810204a40c8813b09be0154009805900ae05d40c3818b12d6229c1a98355128624640498ca1034a015400980e100b2268c45a844504b609d47bd41a5819210e4460413b8bf6137c27980550026016c02b813b02ea25dc4b588a706a60d0455e868d0d9e211c1ed9257034a1e443fb82d50edd06964d18a17293658844cf419189be015402b8a1f027605d44538439138504ee02a805711461d6c4e941298102070c09489c300aa015c0e189d302c221dc09497f9108e495c9ab8874813b232c425408180e604ec4d7809d03220204497812d1335020602a8013181226ac02c805700fa201c52c8343116a26d42ca80808323015c85c8191068624ba0c8cc091356016402b90b921360d140f988b4827701cc04e813a82ef29140f989588277016c02a80130f2204a43fb87e901920d4c1a2834327061dba04ecc0900b6015404e813b0666233c46385950026483c90d841f116904ee04e8c0900ae01f419988d5065e2964456409d8656302402d8da70d2a027452a8a45137627840bb8a62813b30241958da70d2a015402c8281051a04ec04e41778b2a4f9209dc32b00aa01641408da70d2a0a344038c0902760cbc4a8413b82ee180c09d4177928e1e4416b87f6827736f4197894e813b26bc4d58813136901ce1f0885500e602749d1869d0eca24bc19c88b4813b270c19f8765116901ce1f0885510ae01cc9e29309034a064430c805b00b2015402b8013217247bc8ce91e701c20eac0bb844920ba1eb401e813b013a47e20d2c07b00fe14544cd89b51346134c25d91f083230f8c9e2827f133501ce42a89c307c247bc02d91e700aa004c0708059233a015c85c885710aa1864025802700fa0a5cab6819120ba00f409d8073183e08640f0917880e7016c8f3805721720eac02a801301c247dc30c80730f5a0694225910509f650648f984e313e61b0447d407380ae42e438a807283230f848f7805b23ce0eac02a801301c2015c85c88550c3205dc0c891e3091a12448f88da3094e050425f417781c211243d59373034a582c88281771f190a5e02d91e70756015400980e100b2467402b90b9009600a403f908722f200fc10c829723c60e241f18c1f0e3a050482e848d23e10a5e02c919d0432016c8f383ab00aa004c070805721720d8c473905d03220a5c224419187de0fc48f981911f19239e1d580e10e39215e42a89ba8fef0154009805b00ae1fda42ac3e100b6015402b80130fd206ac3fbd7cd2189) (q (ReplayFast.packedGroup 6 0xebc7748f0f09261fe43c683992bc238d2026c04f094e02fa00ec61901dd006600c818f2a2e37240be8e010312066c7024019809a006478784ad02fa397c00e8de7078e3674788853b08390076082803d0aae155425e4019807a155c2aa814702fa397c08280dd003a3af40288019012e0284b018de6803b040c78483bf028e041408e87170f5e367401e80f90aae155478983bb09263ba4118801d11524a7471a81590b06013c7428019034e025c0508ed5115e57046f341a7845203a438e4103820a051c01e85570aaa014c00c80a12a2e379a06ec14702fa397c082811d0e2e1ebc3888733059e040c75e80dd1dd2124c78941038aae154c0fc821f1e25037617282e11c6a069c77d404d8206545c385840b005e00b404b8a2b0cfe06242058a2b028e03e40be83c3007a155c2aa84a5093e08d4adf88d70a4612ac06e801900a601346f440dd828e00f400481051c9a374473780dd10b912ae01e85570aaa12ac72d81050031129620580f903aa1292255c051009e01346e68de10b92376a081c0f908160f0c38595212a4a00b40158097020612aa25ec04d01420062256c14303123a12255c67f081603e4252d60f01dd040e0c4817d007a155c2aa8235094a12ac00c8103020a387caa28e668957014c02694591bd112960a181451cfd127e01e85570aaa39446eb8e75020a01340a18018849f102c12743998aaa154c2538398817f15542a983ad017d124e2a985510d4a08ac1dd85a284db208422e93eb081a09b2248c6970df511963038428889717ecbcb44499dfe48fa222c4bb23d1109e7ae8f55033e3db2210c33307a2059cbfe86450c7218fc32397fa80330064ada441f93ae0fc6a4184372a650f86b8b833714410f5e28c9408875719bcbdd40b18cee19bc0584389abc2520c09b8135111a126424b8033012251ea1b1c6032d7e08ec5bf43558386114c2f8860f286209cc31842fb8c9a586a175c43918290b5e81594ef0ff650dc38642d5866e005a15cc23726b50ad60b382b10b0a5642155c33727410a7e03f8632852f19cc34090c2850b2bec89780e51ed109fe26386970ad20704bf3427582961302009c0130d7509ce00988b6806f004c01b41958026065212dc0130d5508de0098d948433004c14f41e3802608da0edc01303b5071e00983d6838b004c0e241c18026230a0c8c01310f5062e00982b882ef004c2b74175802623d209ec01311dd04a600988ea819b004c47240958026237a03fc01311b101ee009849280f3004c46940738026231202dc01311750166009809480af004c2134055b102174a025c439051d00e64d99142804b55dc95e40238c1e175a009c025002601e40e1802300aa015c02587650b3a058419b889126ae4b64427803880970094009802306560d04025894f03ee04ac3978a3b25fe211c92b93ab1121012e009805900aa0a8c3089361050900e6011807b0d161b42012c055002601cc217802300f61a2c02585dd0072016c2fd86cd10961ffcbc08229108e1bb492b825300f2070c2918057004a228c29d945f01b21204066404b804601ec34585fb0d9a211c92b8023113e5c5c48e40398bf609ca012c16100f2070c01240138026236c01c8a5500f626ec011833f2eae212c3a394db113d00e603d89bb00460cfc345807900e610bc22986d51321004e0118337007201e4039801308a61e2445883cb0046181c03d842f00b65d5c42587a5084a0e4c463871912ba22b40fb88d4807323c4011807b0d1615fc45a4013802626bc3c488ce8027008c03d868b00f2070c039842f00aa015c2fd85dd2636212c3ff86250c4208a400980df00fe22d4428803900f601e40e1852300b6012c02b945f01b24e141c6897281b304f40a590ce80fb426c03e919e80ff0154009807b00f201cc02d805900ae2ce412d91a7233e14ec03ec4a7234501ee03c81c300aa015c6478023066e49544f04079832201e406c89c680f3015402b819100461b2c28d833700fa01ec03f8079120a37fc1be835306aa05d409486a100b209840b389e11fa221bc878907b21ee43ec15a873681b3008c0c8812900e60364365805b0a2e062c90641759396008c0c889eb08d601cc09480d9142218042a9868b143223fc33b881a8253008c3658129004605d44ed868113c219bc4e586cb00e610bc4e384f7248a491c2988161036a145c0bb417580460644365807b00e661cc28b8174835719dc058419180461b2c09441878386228a0bbc05500ae0df20bac05b00ae06ac91040d980f2016c03f80d882772d0c55c40d992ba1192032c5930d063894c2b882680530cb424f40238276008c0bb40278a0a1132011c1c301b2008c032807d00f601fc03c8905004b01546f1402381b24a4402b8c0900fa29640e1807300f201fc230851102ea302403d8079004a008c013802900fa01fc48285150a96000451d89d5129e292c6b788ce82eb036402b81c300aa1674091c34b04a1036606c860f2dde15e40398453024605d428297ab0c5905d66048187032229144dd89e102ea16020c8cc09038225fc175887112ce064445885eb0f7507062f484f9038e078c0e088b5133638f43e5934e8383154c27c85e90c0638540e094b71269078e02a8057135627444a388c7025a182c0648dcd1c29071e0e388b5047a21d20e3c0550f0a070645c93f511a9) (ReplayFast.packedGroup 6 0x3194631851528122cd41f5c3eb2de62e8a25ec4bd18c512fe0a98c62897b17ec16a81b082a71e4c5d140e781ce454a076c30b01d9025e0a9809684eb17741e885fd108610e429a97b90852109429685310452037c1d78274838b071435c44ad8c322002143c247113a1f0414344ab89b22e5a252cb990192343224fd4370ae9124e5f38c4d060a35621b3c3b506cd1236c2a929f3072333a011c6bd0045102e009835e838b0714205985e89170714a0e84c709e6153c205c45b08b2015a1fac435190e333c6118b510ed233021dfc50f0a990e66198898c870b19bcabf8375a7f627721aec23f02ce4a1c23883270f9a18f441f943286a3059ca739287106a4c342384339aa66126424b84ed0b0d0b86b77812d219e55e469f865c85a7435c3c79220857b1a549e042a58786006a0a5c57f1509037606a851f11450106b7786952522172c0a582bd008210d406e82a516562d2c09683930cfa2ebc156c3b721890a960a58041086a0af434a93c5065605dc15296ef00821a540a58177183a4f14195867d173601dc55042a584824eb4112812d0eee330465995630bc659ba06ec14b2dde4a440208435057a2d0460a82251901010615e96ef2522010434a93170a2a03741528cd116aa339c1128c28854b037415e96ef25220a9406e82bd2dde05dc94882d3055a2d745ab87b116590b4e6788c2d0f6233fa156c0dd02ee1814156822519b21ec466942c789f65d0a156c23f01ba5bbc0bb8c3318560dd45ce42a594ee2b245518225159d037606e85e50aa20f2c15e929100821a5498b8515278a0cac152867b055a0b1c120823f14f50b1e19087792d7e20143058b7a857b5bbc94880410d2a4c5c28a814b0c1e004cb6893b70c660efc1ce845f006a150a152c0dd0bca154413883cb25220a945b48b8b0c06202c9a4971f15090a9606e85e50aa209c41e592910cea13ec364883d106a1e9493c82a51c96202c53c42a5adde4a4459b949914fd03760bb80dd036109c61e582412922182c40140ddadde4a440208695262e14549e2832b02ee08fc2f6827118a234745bc94b7025a03744418d5e84e317b411f929102ee5bbc34a93170082145413893c5065613ecc1b8ceb16420f2ca48860b0e121e82138cc631ac62e14bd193ac8087118c3bb404180860b1c15e814b278a0cacb77929104e201044f1978b0eee4dec152843509f6343a152c2a509f631141129493110634ea152cc19044a0a94a494043858e0af40a596ef02ee13dc27c8271086a34e40218c1a858f0b1c15e814b2dde05dc9488271008253543bb877b0f9a0b4c21a84f51a450b4ec0e846b079a32e46118e33157d0b1eb77929116ea31349d6877726f634641128a4129250af615e82c71a320b1c15e814b02ce0b4ca6a877b0f9a13741e6843485a74a445b442c782964f1419596ef25220b1c0b382c1250e600ca438b2a858f0af40a593c506565bbc0bb9291146e30dc6888b61056619d4ba242c18bd20f343ed42bda52205dcb7793c50656052c15e82c70c920acc16982c112562cf2169c2c70c7a4a440bb96ef278a0cac0a582bd27e6278a163c14b0d2a4c5c9e2832b2dde05dc94884db058228dc1638b3116de04b4349867529861d8416d82ff2fce1462163c4db04825e2cba087770cea14e462342c1adde4a445ba8c4d025a1a549e2832b04824eb411280dd0eee07acab193b71046353a15ec2bd18462d44a408ca2857b0af45958abb18310af615e8b49168a19d441142bd825a090411293ed01ba0a964418c9c84e319f426386b48297004c30797b08027371c153835b05520a8c009835700b6052c28f834901aa06041bb426d8a6e09b20e9c65503a508d619782bc84570d441ae422586722fc2111c3b10ac507e607a95f4829f19fc0a741e58ce60b1a05bc08b016d069e24581e4833313940f44191992e40120a5c2a90546069c1ab835b069a05f40cc82a7032207e40a58155124d052e2f882a7054a052c1e2968b0c5507e66f8801f0ca619f426689e4834f0644009819906b6065c3c7834d05520a8ca298a0e833306440ab84cb054906461ab86b880b7016c35c4013862a1a64009415986662cf20a7c3852dfd052e0c886b8828f0b4c62b41098aba363a082d1cd23e21a948fc4103866e0fd2077d1db1cba487a071cb09080a188a06ec6930ee902fe13890e08137045c0b6409785ca04d2026d62f1455006678b804d00323712026c019012e386caf080bf030a05e40268e7b1cae0664715404d9c92039401d85570aaa013c0a0804d013606640848e950dce0eec11486f6809b05047378229009a56fc73040bf817e05e42468e3b0332399a05fc185091a3a32050c053075a0b0204bce1b012e123478b4097812e3c5ca2c8f24812f0d5c07e80971b823c4c79d8ef500760f0c0a680bf0142038c0c28e94817f088c10e8eaf2b923b2a050c3ad00a6155c2a986f9009a1ce4722814f086e28a416781f91d95025e1ab80fd0aae154c1d780970786028405f8db11b7608ac24987f90f1a1ccc1cc8da1029e10dc51482cf03f236aa05fc0dd075e014c07e803b01c63cfc05f80ef043e089475b95c91d4103be02983af017e155c0268e2f029e10dc51482cf2b8e3ada06ec14902963bc205fc22b0faa124a050c0a1030a3a32050c3af030a39fc24987f90f1a0e64af08e22812f)))) (q (q (ReplayFast.packedGroup 6 0x60741dc821f0f961f243e787cd0f4a1edc96c883f085a12bc25a8481018a03840a08127112e283c2dfc35b012516ce064833302ce4054a1b91048b5734146978b911b160f4432f93db30390fbe2df8b7119ba16ac19980c92b7e2034807900b200e0fbc64f45ab9a2a2dc466e856f1a99162e0b385aa85fb000426b850f0a8e162c34e81c301da283ca6f95e1011e27f443f930f05f9162e00084d70ae3070c20945478a2a1b7c370865b2f49135e287809e893f4574bef91f288f334bc0638b911a0a35bc6c5444798ea363c5ca8d6f1a11104e2e080ec87f703b4a78896a87ab004caf843bf92ba1a5c33e8a392bcd0c5e30685ef0cfe5bfc2b8955d0b15088e2878196822304cc09a8317022223a40ff950c801b00343d68222876732ac64f84f7198d0e16319856d1956327c4ca8cc686bb13dc1ae43659a6e192468642958386617a145d3cd2842258a118c60f26bd070618f835e835f0acc63840db8d7e11e451c40b984622c0a04cc09901b61c1405c413d8ff650dc4e440cd8bd6009a04fd3eb29de153a013c295156a0d94554809f155e183c0e1802709e62acc0668aa1071213e45538515089a50244bd83be819b070ca1882732f35027e04f8aa5156a2acc97288470dda1774aaa8a88813f027c1b280cd1549027e544809f156a2ac455985dd027a2ab42fc8595156619bc55282b11c06555209ecab30d364d34941832b0ee629d204fcab3156219bc2fd85dd154a1a1497c4027954a2acc0138ab5013e2abc1b28aa91546461c9f38aa71096211c3cd86ed2e76151c336866f03622ac49fc84c708e6140455083fb0929027e04f8365155204f4ba98aa0827b2a9409e8027156a2accb268aa2827b0d945548ab30cde2ac426381c4813f29d40138ab5154a1a2ca66884724ae2734544402786ca2aa40e1850f027a2a9c28a80272812027c24f413d827a2abc5528ab315460704342866f10d221b40b398230f961f243a387a50fe61f941458a7504820ccc0d794bb0b7a0e341d9428b954a0d149a68e0d155904f61b28aa903862acc2ee813d154e2a8c2108a750c2e0d149a68aa505162ab21b2c177156a0a565598793151105de0bb8295155d05de0bb8aa706ca07020bbcaa5156605dc5508aa3070a07020bbcab327ea4fcc558867502ee06c21b2caa515660d9455083ab15450d96223823b15664fec4ee932302c22acc6ea8a88852b2a8c14a8a7525222acc5588aa5075604bc55093fb03610a5655988371511086627b973b107a1ffc3d285dd08724b0441486452d99028e30882190c5901d63f287ff0fe617ac11f86f50bf21a0c2ca88132c4a532420996c50d4e16cc149829506ca028c26b83ad029a0f5403a4525a44a149490c4649973231e43a08d928c831f1c5ee42878c2e0a1a027c053009e12d231fc51b22c118160b09620889f055430242e792c657742e2871e8583612c2f493f9199107060208ab082b30b9cb8740cd8c7e190402080c700024a440e1850f0a9e10bc0668c4d02b22cf46198ba908d6059ca4582b1299e1e82066c041018e4a442ee80cd16322e742108b9e819b010406386770002070c287854f2522033459893f31656094422781c0819b070c287854f0666094418d831d019a0b043d982bd02a50b0655082c1154d190631f929116662e846228333056a0f44614463f8082031c948863f166630a45d08333249e1de43a396f1155118fe02080c7000214542bc463b941e50dc4b746318aa6610a173c1d70bce19e411f82b10ef21ddc9c9873f0eb249349c598110ffa0b341da822705cd18960eb877f0eb232da311c4731ca605e40c540f9811203e42e540a1a41e02848b1462182aa172a302d4830d3222fa25fc82127d612fcb0145e5865655822e5d4df2bc2065a2e4c7592d0e079215dc64128420aea2d8c2bb286e19022d5c7ed0efa56422d1d7f52b7616aa04ec33f013a10ea2d0d64930bd1616342846b2d5a60722c1d27b297d15e60e18c548adf0ccc269c3930192402215bc67305621fc209ec51509a5045633482b7022a04f22b4cc77162a5ba46cd4563b01236622aec147018d15166ef9160813f027c3c78c54808b1b14363863b0c7a16bc02283268a8740a4295902c8a734c34235981d0b6e1e0a28bc2b3065e145a296c6ef0ec2271228bc46b2e4e6074235972489e32d645c484ed87a20e4c2d89590804b177401244e582f254ca26fd0fb2002066c89c44dd865e324226cc2b11c2208fcb8844c38aa65d2a260c7c5282512fe308828687d72ba40fb8aa686ab45d48c586a52329054e61d8c6306aa054c632435598c60fac62f804118c219bc4ee8355097e154c3238c5d0d364d34bf7832b01ae2cd21aac46b188e19242348c6313ba06c41aa83eb18be010463084bb0cde14246159443047e307493886f4897f0fac62f804118c21a1463189dd0f722e8a1aac35518a112f62638c5486ab318c1f58c5f097e31941aa804118c10d5633784bf18ca0d5460e84bf18ca4fcc62385152f8a51bc6159231262231721aac3eb06aa317a1f5c4bd18ca000425e8c650986130462884bd18ca4d3462e83eb18c2165491184bb18750fae25e8c6525222cd41f58c6289a7000462a44c1897a319426084c3868a0d3459a8093052206c2260c4c1188e12f4632934d1876317461587f50b2a512c63044c1897a) (ReplayFast.packedGroup 6 0x17e065843700a209ec1298009000e12dc05f9517006200ac08780d12be6022c07a82110a92039c371972d0a565724005400980a2025c065400780a2032c00382cf05ca017cc3f8009078210143fd400980a641848e7805300a20024030811f057e041202fc0cb2bc20144065800705ca475c167800900c2419408f82bf2b92462202ec05d00be018c1258dc2800f014405f95170196001c03080530b2e094c0a38b0d237e3e640ad92e12311056eae48050828f46dc7c8874d04960416ae4918280a301448d3400fa20e473c830800f230504064558101066a257a080c32d1155002e02e805f00c63da4897908d0016448207ec9dd0d9103de6c38b1703ae304a067c6850d263082038d7f929c604aa009c15b0026147a025c4410872321a009c34d0026033c009804b21c20d5c1ad824d069a03b40be818111a2172a025c013069a0d6c46880708027004c1a6934d06ae0d6c14682a3100e012c20980f7028e520c21b9307026e00c408092a7286a04140ce81ce8097031c01385e10096204c0e88c5280974dfc5d48c6b188619cc2ca85f90a5e5a52009c357069a0d6c146801300960a8c150880725222bd409585dd082603dc1d49619107a1ffc29a8c310826051cb02813680970d3402580cfadde0aa41ad84131be6033c512896e80970d349a6828d042e09b4095804b000203f440e825e81fb1af41a6835b0b9e173487080ed02fa060429480fd0fce2492136c34d269a0d5c1ad86b9000209b412692930ab909b62039482843b283c20780ec842f0d349a6835715ea1a544fb86b900020f046908b7d1ace15bc6744013869a0d5c1ad801315ea102c1688d7080271af40ad834d06b6004c1518807252231d4095832f0002060c696841304da47ca009c34d06ae004c10b869513ee08745c882d180021ae210ed34d06661ae400083c11a5e362c2698d04842f04ac0258b1280274d3400996ef088e07020fec62b078660620e8c5e10cde498c409883d2d1e30b20e7d0f321fa410c88290ef043a0b44b9a415b86b60d344d8815b069a0d6c0e797d30e05073e1a6835b0a89056e4d280f328425772099caf514ce356427a8cca8223070c2d0851f1e9216840e1815b03a205cc0c6952f0cfa06141ac81bf07de0dbc28f818900b2085c1a7835b089e032c9cb81110266472c82d91af1f1647d43a291e501ca2aaa099c6a10342184470481cf026504460e181bf294e0442099c5bf20ce477c2cf830e8223056c1ad81bf03a218cc02c834f070a0444099881103f904ce09981c303a254bc33e835905e64e5c24842f3822216840e181d12a5e0e1433e834f06b20bcc1ac844f29e2198ca8642f385e60f12088c5a103860744a9783850cfa0d3c0889397034247da088c34f03a206fc0ad8059038654bc088838506b618cc1ac8a3103fb15b40fe4133805a57cc09941fd937247da099c1bf02b6074402c834f06b607f40e1952f06b200c40998dfb0b420e141e2c173034237fa1c2c1c30b42147a0e8c3c5078e16840e1835b031a06240b9851f1236074429f83848b4316840e183590dfa54ba2d0c173078a0d3c0c281c3031a174c2d040958a3e0252248c20d042a1244580451b8a3615b22d5c51f0ad91686b8186dd0b9a57e22c0c9d92c7e18722b8c1c31b360ea41588e29162a15a45b6834102c225bc07695e12a2e088a2a3c0b12dd11436284820f02f2354a240c23f090109fe286827e86d7139c1b580b48a7f14246b9453d8bd213ec4c345278c0e55d201fc03f1cd513c65f98b1f17ea2404549404d806a013225fd7d501a112be01681e089030cc4c1e934688c33f6452f900a8807094c80687fb286e53bc4ff43ef8d2e1aca1dcca0928010e063bd87230f9a1ddc3db948d2682149c93440eb81d649aa0a0c0e116260504541407180e2284c076407191a201c4079987712dd0a0e1a6809281c3012c07085e10506366c17ed6f307510a0e2ff81ab87c20ea2070c04b172e0fa45ca404b8bc218640d580e115ea0a0c5ca83a92c3220f441a87a5261a49e411f95611baa058423881a9033a2dcc5ad85fd0872012c21484f3079257da141c14107520cccab087790e8e5bc468441ab869a0d0c0498291172a2cec0d596e8838334cc56e81c11a6a0b540e08d350c0e335a10fc23f0bd65ecc27c8779107a5e2c31e94328383087c0e08b66843f34cc403821e848f0d1405b41c19a66070409596ef043f310456e8e372dd107066998141906e0ea2025c12b0bba012a05bc0b701c2501c403934d0d7a0a8c61e86330a7e12fcb018d3f050600b495440b781c2501c10f853d098a13240a08073038202dc56641c181c2501c10f853d098a13240398141100e185cb3681c101720a0a0e0c0e1280e087c29e84c5099201cc40386bd0c2e59b414380d10116070210fc21f01c2201c2b8421f81c2369c32d850f0c9a125430b86bd052a0f0cb0180f508c2091c201414180e60d7a070c0e10c1e5b042b887fb286e53bc4b740e181c20bf49a681410a1e151c54a8d1516e23534063839301925b04aef821f29de14fc1f7421f843e0f042d0421fa046453c3fd94370701050607082fd19ba143c2a340e1a69a0bf42d580e119f62d64199850f23e613e464191f927f6512c67940e1a69a0bf42d583d10b662e244648b65119a059c30187f50d1e11ac27883930b02)) (q (ReplayFast.packedGroup 6 0x62e095833729c505fe303860119f505de034817703ea05fc6838c0d172610141a0819527f633242f48d8d1a622c4411f818a832b34c46c6812b1b02205c3f787e32df22c420c5cd070aa6180c0c5816112c60f242ea85cd07be48fc99387ef1c0d062e03482b1025619bc37a417f82ee05fc1298da903164b6442081828317493c606418380d230349328b1082ff05dc03482531b5218242b38017802e2a620bbc5152f91056e0e1805a821f043c034847317de0ac42848677142a2bcc5b69265009205846b081478cfe062a087c1470686002c0958069021e2f545e384bb07562edc99193fb02c22fe454c88673036300419984051645043e0a3815b028e0d0c005812b00d219bc087817702fe5284b79417f80d22d641d58b4c82ef0ac4034932327f605845b6806915022774b79410f80d20ac428481470686002c095866f0c2e043c99193fb080a05846e989dd16da375441e8b0515a216ec1b1410f897601a433794a12aaa20f43d28405021e2c14568880b1581043e03494a12aaa20d493c82b108e62db4ab08161033a062c29e867f021d056e0348343001604ac3378cd50a120ac40bb843508ba393c27d89f123d606740ad417780d24c8c0b0815b96da2b6a0a3c069028e303499d853e828f01a433b853f02c2051c5d28b10828f1e4c034405b862a0d041af829d0542016a08fc21305c6477a087cac1196a260c0244105856219cc2c2406980d2043c6cc4069820a2e440348c711a5e101c0958685023e355415b8c0a823f04145c8806918e20d0c68280c9016e34bc2038c951ae2100c19981110512529c28480d508c1043e6058105172234bc345857e820b34bc60581051b321a2c19b8b0f28da5c5a082c069100e31c2052c46b0b0501a616780691b32043c6b88105023e04aa038c1610a7d01a6038833d1a5e1b2c0968693149e294c60582af02b6362c32892ff1092211c9bd87b724ae0b6c9958303060207c4052847302ee35c40a3850d02c212dc91d955b00d212cc12181b908da11bc1c8883282b734bc0388c0b067a1b2c349817f172253340ad884708d6495c6aa81771ae2051c0b0866482ff01c469786152d12302c157833d03d64cac9bd8c9a82ef0abc19e812d0d26131c68294a910924dec16d816d85fe1ae2038c33d1a5e04ac6058c9126f62124038415b855e04b434982cf299a21249bd87b71c6621cc25a8d7f0b1a362a052cd2f014a35520a3c5230a7d047e29180c705660cbc697812d0d4212ec08f85631aaa051c0b093231a0a117472185090712431c858811105120d1406a8892828f04b434981470966056c5c8824103da0324682415b87160cbc30b8b0f10561ddc9bd94931a0a07ac1c9858f1b15051e19787b524ae20ac587411f865e11ac49d81671925043e05b810f0d360d1423c410f9a0a34bc063810f1aaa1454ab5946f0c2e11e2087c0b707a20d142c58b90820b1a5435e810f001651bc28c83450209036e06d839c821f34140638d2f025a362c1c9867d13ae0ab2082c0c7172209040d781051a0a058430580c91a5e11e4afc838f03dd04161208d05019207b469740f182fe365a073d42f02d900e601c91f3032a34b202fc34d00bd032e340868b0381013615182a706b6004c139985f08a6143c314862700fe152c065817905de193c1b5889b0f0e066402682488197004c153835b04e6617c03f86270c52114c28781250446193c47140bf88b2617a057cd2d093d01f670c8c1280df36d4b70832880c71a2c621406187764ad2007c06f086d002e05b934d278a1a546d3800f001600042d08b651a52025c18a8c3f017e5fb2005c6951b4e017c95b94ad016e5c0c005863b29de0fec0b784e31b5d014e06482d6801f101c0578061001e1a546d3934d111e5fb40318053001e017c049829102ed018e05786951b4e4d34203888f00c2003c9e286bd00c6032c1c98c2f03e619f403e97e480c71a549a680628197467c0f980c6817f51fc37d40af8d2a02dc2d080970d5e0c5435e86e90b42369c31d409780260d7a030c061269a4f140008cfb1b1612dc029800f180219dca218cbd1b16300433e93fb272e35e463385e30f0101f618a8941111e01f2030c6b90d2a4d34029800f1b4e4adc18e831b111e017c049825d00c2016407880f5030609648d191a10a56449a030c08d01a9017e05b801280a71a549a68063001e018405b934d278a014c6b380010d2a339c0078da701920ccc8f89015094e1fec85c40538d2a4d34031805300be4f1405b800127ca33a2031cfe70745017e05b93c50d2a017c007944707264d341e080618666479a02fcce90002164415e8ce4801f003c02ec00100a71a54a234051a7c2479a007c6951b4e4f145ac934d17120e4c33e8407076e26e48f3400baaf24b0a004c149029a455a003c0cb0ff60144003820b03fe032c17882cf04f6002402995e1001600bc05683a505ea003a005c0cb00160144003820b00a60344af9808d01120e8ca6f9107033a452a005c051000e082c13d805323ca0e8c1d2808d2d05001e028827b04a6002405f9517019610dc00391cb235e3e2c82d805d2b9245da003c0cb086e014413d827d000e02fca8b805f28ee04c4048808f0112508406880af0dc6002c03081970a1e1cd420e4061896e1524073852b2e59002e0288253001202fca8b84af0015) (q (ReplayFast.packedGroup 6 0x4c8cafc85c507ba0d6c17a41fd82de14240ff956b0222125c0b993232bf217140fe437186e228aa0b7c17902de102cafc44018b8a106c200440babc2171412f823113a505be0b795f906b60afa201c69d042d09e604580d484631af413c823088034f4418e43ad875a37621f8cb81019233b205ec97d084e192c1f984fd0179002600484172271052628f8149075b15cc68d41498a3e37620a2cc5b2dd22be209fc5f90b2a0092007c3ad07764742004c149027e00240a28e93211e003c82643ef945e2bd21eac0e116250f4ec168b168793164c0a181e302a50f1e239850c802f5d7400b40bf817e005a0fec1fd002d01360268016878b5d3c00b4317862e005a1e0d62f002d0efe1df8016825704ac00b42318462005a173c2e7002d0ede32c80168147028c00b424f8c32093a170c2e1002d0ece24580168047008c00b41c5838a005a020c041002d0eaeb6c8016829f053c00b40db81b6005a14fc29f002d0ae615c8016815302a400b43a59c12005a01bc037002d0e8e30c979287234d6c00b438fa62a005a1c6c5b9002d0e163b58016818f031c00b43798c32120a1b7c61913d90dae30c8e2686c7585400b4351a612005a19fc3d5002d0cd630c8db2865323f400b431d9a26005a187d355002d0bd66ba801685e71864b7642f197a6005a177ca3d002d0b9630c89de85af186420042d19292005a033c067002d0b06b7f8016857f5d5400b401f803e005a15ed39f002d0ade9b08016856b257400b42ad8c320f4a154d7b1002d0a9ebf780168547140c00b42a1af36005a14ed431002d0a1e98c801684fb5d3400b4273adde005a136d73f002d099e939801680ff01fc00b425fa746005a12cd55f002d09463158016849b4ecc00b4243a76e005a117d241002d085e98b80168423186494d420f8c22005a0ffc60f002d07ee306801683e317c400b41e38bde005a0e9c457002d07462298016839f116c00b41b988a2005a0d7c459002d050e316801681d318cc00b405180a20702055c50f0a46153c23e84c9012603a40dc8bc5028602ac0a181ae837357840bc85f4815731cca6f80ab0fd506be0748598834b19cc3378b2683332e545ba8b6901062d42078c0f10829065609a8137011223a20c3c439085103ee1a1818680d3059c03440f981f603e20c8c4f706a1062e05b9702830f02dcb8240bf898a02fa0c1c6bd050d05fe30184ec82ef143c177412b809a4eca08ac11503c5042e19f843a81b70134ba740c7809a38c2034d287064a16bc27440658292099a022c6010ba1005e00b806500d201140c1883502ce4c3406384f93046341a063c01714b6036c58880491819011603284d500d2011427b84f9018e4f2408581770765042e06380b7065604ac08540c780ca059c41a927902fe02dc1958343290e031a0bfc06500d2011427c84f709aa28541d993fb1ac22bcc0248bee808b01940b38069008a20d4986927930461344238832b016e33a2095c06500d20de448688352792062c15a85ad2aa9042e0348bd524ca2b6a06dccc927f63602032c17f02164c8c0b0818700d2036c095866f00ca0acc197935082170644085806501b604ac034866f2dd22bca0c8c0db00d204ac3378065032213ecb748ac0832305fc085845d00ca0b3c28483892fae393c90b418780d252841ba806882ff345406d812b021634f4034866f00ca066441d87e508ce2f8a085c10b00ca0b3c06d855f025601a405b834516e20904195866f259a4b6442081948217036c03282cf021626e409581f700ca0744096806901b604ac2968c0c82171454280844d00ca0b3c08583f1281250dc0c340db82fe002c1a5817f00ca0b3c0d2929100160d3434a86bf012606445b28b59119a232433e810b0cf65f94a28812d13ae2df40e98111215e250c11781490372036ca11838d218906460bf8065059e069494886950d7e06bc66a867d0cf603244eb81d303f606420d7c17f00160d340498065059e069494886950d7e04b433e867b13ae074c0fd8b3882ff073c263806503a204b434981cf059e26e40d286bf00d219f42808daf1b0a107c08d95bf02fe341c15981af05b61d843ab8c0d0cee0b220d7c12d05fe5f9c34b95711b1905fe03281d1025a1a4c16789b9056605fc17f81af05b505fe0f881cf00ca5f9c34b817f24fe211c92b949915a107c603282b303a204b434981cf059e26e4a54884926f60b6c0f7c2ff283907460328d3119aa52a4423925729322b6a0e7c065059e26e40d2853f02c2521c03481cf05824b6442095551819073e03282cf1372069403495590a7d06965f18065034a355c16e8068835f1d849bd925710924d1c2da958c834b06bc69e825105fe02dc1958d1500ca04b434982b305b61d8492b81a4835f0664291867d1a2a01941678835246e4a146ab86bd0d2a275c28c9312834b5264573410f834a083a00bc0690f260cdc42d801680cb043c624840717c634540d78343016e34f40cc883524f20194b8e8b7080cb02dc69e80690256066441e87a5097610146a680651a8a4fec64f880b19b906be0348be31a2a19dc6ab8195106a48dc4f7419580d24f243618d450bd206520ccc069279261246a28195a7f6327a0c5cbb727f62fe2085c515021655aa0bbd3fb1ac1043e063810f03ea04ac0bb818b108e1bb4034866f00d21b0c6e993fb2941) (ReplayFast.packedGroup 6 0x36457a86db027e20dc41d8ca9168e4dec20284dd1835083628a812883b70cdc0ed84070419076e0ed85670752538c42389111515089633e8624844719f423986bf0d2e0efc358420d83b6083416e8bad0c0e49dc545401d8cfa131c2828473092a00743cc420d83b61e4c5cd41db841a076a10ad607009647ba106cbbb080e332c63f8ac483b7364436581db009a2eec10683a504da0fd2106cac51846321c3038cb90d42263c4c596b924fd076e5dd8c2306624c1442392572ac22b120e5c3c3093506b603a8518828f072c670410f866e16a2025c04b05e503ce0f8828680eb11cc03a80f302e64d92079c42f00ea142c9b2817d082a56fc3a5953102f20014000852901e62bd4a99922d0026207494189ad08fa5b6ca1b897481e701d428580050002043a05ec1791b5d01d603a800514a2001417985dd01b2028441a927910764dec57a850908e602f426e8e0f132651cc3308161028e2bf206cc05d000901d600284410872321c5288677000a110421c8c870bba25944b082b12c325bcc41e883b106a205406c832b065e0834005840512622adc03a8c8081b300142208439190e586441a92792ac2264a05ed6e50869026633e81110fa61262045c04d06bd00ee013833d162d00de30f8092806b0004006402f83861414045812901e600bc29d8621017a274a017c02f08e61414045985f1bfa578400a402f825200cc282803503b602f429d816107ba00bc04580f31166003c26a8523009a024c0e280cb006e57841c4961d08ea394c3369707024e024c19586d1108e2134376872305c606cc0d682ed0832250c0dd87270e56374c3e8875109fe2ed414c40379166080c21396df01fe00ec1dd8229006e0a6c04c80d91fc900de125803703ce218205ec16101e61414045800f09aa148c2a787990992087420780cb042a0cac21380bd12fa1b441f9884724ae4954b8b8bba81e714140798033006a05f40ed40f388e6141404580f312c6274c2e683df2bc2104c18e82e71bf903ce6d280b281170a2c044808b01e60a7a050c0b10d85003e02680e9039e0afc4b1816b018604a402680e90a76073c14582bf12c611cc0d781c30a0a05e4a3e803508ea079c523800f30561c4a007c50502520134074853b2a66125cadf836308e606bca3e8475006a079c729866d0386024c0e7828b129a080c0e2800d0a460d7c20c822104460b3c1c8824905da0894050913d001e4e12112c839205e34040648b8c81430894050424981fe5b7c0ec8225ac721f0cb234223871215a407f96df0d4a076210ac64b29be1cf2094c1c30a0a0854094802d01a203d42a64215914604a40189545282108361758c1a83fb07f428c946f0396059c0fe851901c25024a57820c83fb00042bc80b70002072c07086d703fa290c94181c301f6617c9bf842f2c0248b4106948b2f425312106cb691b122e2a0fec0b70dae143c00081fd2506027a0fec50f0386617c4e995e10446093c24b41cb99b203840d380fb1865069e0b3846b0d0a0acc28b812d065e533c3b087b50961038606980e105f22bd405b8345028103860698ae901c2069c2a396f51895069e574824701c1055e0b383812475034e06981cb07a9034e06980b7068a0f52069c0d31ab2363c1b58af51626178468483d12f1e392c40740d3999635640ab80d31b1d055e6848d5902ce332c219817f0381034e1e6869b0c26342406987cb303a070205ac773172d008e01584ea801b070c05b81ff0d7a008c28780b502ae065ca8b804d04e60d2c15081a72906003424241a780ce153c0d780a98152125a006c1ff009a0a8413980b70dae143c29186bd0a76520c0638707112619ac4df8bfb034e089c51a8df5076200320abc0b72bc202d402683450d4603a205ac179000a290c28780b50a9e580491689fd0a9e06bc03380b703fe0134139834502864c1c10a81e30696079c0af823900b104361588884816b008c29d80b3809a03a2011c00508063154a41802301660434be888a28167100c62a802302ae520c1be804d281209e414f40238046100c62a948306fa5024ad582228047100c62a948304fa02dc0028a43009a50240c0817d069602cc4df94370b6202d4011857512b6597430e8227070a22541b382e883d327243178376800b07a402680050dae142415f940e83d307a4002869d0c9a1af4284841f016e1a540ff81fd041a05e4a998e59012d0836afc84010b3907f62398111293a05cc2054005800a07a60f181ff009a050a002c1ff000a077602682a882df44a47b18fd7223a092c04c40058d7a07fc0b781fd0a1255ac10b82f1009a0bd4adf816b02c211cc0be858104be09cc02082a706960cac98381a7286e26fc4bc8371011a022c3ae81e9006a291c2c38249041a00144a185d903ba089417081c1088e29b40e08693025a424c1fe90d9075e5f842bd82de85c309cc60b8153004e075c1aa4225808209cc1d4822509760b840a9802730362ea2112c435177e2f643cf8b1c83bb2bd40ee8ba1163e2f441128bec83bb077460b83c918a507760ee8a2686e3085c17a81ff2ad605bc0fe82f109ce0134239837101d10776182815303ba009a17ac04d03fe55ac0b78509092e11cc24e867d05125e7c07442f18a1211cc0ff93232bf217141ef83dd08260bd424e84970cfa0bc414487a701d1104eb4d81968817))))) (q (q (q (ReplayFast.packedGroup 6 0x148c28f8d371a1a00642188d9b0976027c908853f08e614240bc96711bf9019600c8d0d086234dc25b809f0a46147c90c851f2b4629f4bcf850901f2228a029c48f0f2e364a005c019001600cc291806500ea581c69b8d0d0882148c2ef851f055a3cb404282711aba2e640b38052810b34dc29184bb078e366a041c5090a510196088801900661104291800b00ea021416b80831b360d5c90d80930b2a01941e9409f8a4600646ae848d0981021603a80330a46002c18a8083812e0a0c1a083d280eb002c0198d3700ea148c63c832f0566020c25b83c70109020e00580330a4634dc63c832f0566020c042cd5d091a136a041c00b1a6e31e409680330a4614fc28f82d280eb31e46cd80d309761d9c609882f1c7d00ce005844b0065014e1e68053010a4f6cac84033801635dc00580191a6e01d463c832f0066027c3b092570105027e63c832f292607ac686809f0ef2020a069cc79065e366c6488c12813f1e94042838b0726593c6c94083962e55846094033869200ca03ac00b1a6e29ac53780190bbe0b3c03a832b06822e6412080831a1a12941e584110f421ea492b923f0de615542ab8647292e09a495d950902ca058c375408384821b4c6864075801634dc00c80331a1a0f2c219815b1b360954032c4051b25014e1c583932466364a019cb9904820ccc2ef8d0d094a0f2c21984110f4248fc77f93eb1bc9002e00c85df013e00cc03280750106014c691834300162bd4b038ced079609546b5840507e22e042088241066611243d040838bfe17f42fc8cff080a2d72029c09f00ca01d401980190686581c40380010016014c66c8b5d1a120ccc2224053801600042ef805316d22e5425d921280cb00cc1a18019013e00cc03284410bbe581c28c83470016051c029819880cb35041a1800b03f900ce04f808318b2019403a9607006655ec691403398b2348c09696070002034c00c94f122aa04dc019813501220e74317930718b2348c0968ced01c2443c35e87bd03361b5c2088ded203a275c3d184a10cda118a070d0c9260e53c4317910d22a6066c81440d3ac0e0382041c09f2c0e020c04f806500ea006406985090712432a070d0c7260e53c4317910b22a2066c81240d380ea0004909812700ea034c0708c43065e47ba070c249097631d2069c0010bbe142403a8f330a520d4c8ea837b068a09c4597812d16d1020e34a809f00ca000400596070a1219f4104852880cb027c0008065189a59a400c8d410882581c28c90c9260e53c4317910d22a6066c2a14065813e00640418d2318860acc069832d00c9034e0418b69252207f2041c09f0032177c0698c592826020c3e587cf18ea4b64005898901f5034e00c83cd065e034a04fc019041a02dc195809f01c203ec1238b6916ea2984069c693025a069c28b80d31342607207dc3451679038610680fa813f083407d800104a6135c00c820d14c2177c0258295074604d404f8ce10b16336204fc2410bfe177c0648421082259a43d08dcd247d012e626804b1865019612080ea80a70ccc77f82708097108459e40198032076c667804b000a09cc6518c23013e10d2025c1db0032333c0298343001610d4000801900ca32bc66584bb0096581c909405383b600646678c2300ca0cbc21a8001013e328c03a80e116a2321cb03805281c3076c00c8ccf00ca01d46579291068a332c25d960723d1027e0ed8019199e0cbc0328caf02ae069c1208ccb25222d42032c1db0032333c10680b731060d0c1a28c2316a2321c12080c903da10d2027c4c7038900660278019016e0d141a1832b001a070c106850f000204341c4809f00ca048c07040658bba19bc9fe89d28033076c5de801900ca076c0e18667021e022c1c8832b0ee62d4a087c04d01b30c4c188829e80cb006433b81db021e30940328ccd158e076c61295610eee4dec6cf89c480cb076c1d997a88033076c032810f184a367c00c81db0a5a333200cc065021e0364282838903b6309421a86930bba070c33e84c70f32394c6c2811b06e656fc00c813b0f7103660ed85dd056219dc5f08ca4819f0ccc92793a92de101960ed8c89086a07d466686db106e20f45a987f3080a1cc4661404f83b6013c03280cf177a586441a9279158e01c4a3940cf83b632c4652848d05ed01960ed8065194a033c203810f177a043406c8b530cce1dca06cc1db177a19dc2038c25074a32ec5639743293213cc3bb84730449033e0ed8065194a33343378bbd05622b1c0388b6c80cb076c658835d158d013e06c812f02ce10d4235824b008209cc067824f06ba13dc9a087c90f6e013c013816709ee4d043e787250f921edc9bd835d009a0acc19781a724d25234a6b8093130a12e4032424f95ea069c60d424b886a0be41259291168e20dc5d9424b81c22ecc05886850562586429c8834825f036464c843518fa1464097946f281232745a28d6f04e63062097d6071a4e486206cc00500ea1424b038435000203641258343049e12ec8f4833304be2d040978b490cfe188a12fc435000a00042848075080a04fc6408623025e19fc659424f80024adc0588435190a0ea42fe82b12c3220dc41e8835169e1e9493c8405158632fc5b69561072606a4215424b800210d42ee838924263ccc865812d094612a43dc8b9a84930cbc09690b081b300145d98075086a) (ReplayFast.packedGroup 6 0x8c40f8801903c601541398041001a0014055813301a202dc014808680370004020803d0036070201ec069007a13ec04d403d80362f64000800504e6015402e803d069628cc195803106421ddc9bd875900362da40738c4d18660c3410d40e7860a5abc4e2406980d2031e0008005003609cc02a80c680d301741958055000209cc020801b001a001428c946f00d203765ec8e3901f1031e68c8b611c8230da043c2351505017e27d87dd291d0176000800d000a017a02ac001001a00141eb401b80aa000400680050082021c00d80190266037200dc001018e010400680050a260e1c00d805c81bb0004020827300aa001405580d101ba2ba4058974281bb00040028055008209cc055858901a303746ac4087800201041398055001a00140438019026602ac05b80d101bb08d458940d1800200140208273001a021c09980ab016e0064484835d0cea06c205bcae91ab2309c6a340ab989631d41ae802680bf14641a8405580be026a00dc001001a015400d405f8156017c00081ff000a0134139814303c602da060c42f04cd02de6a48153036219bc16340ab80be12ec00081ff000a013413980ab010e03a40a18019085e176435089e3015a353c5758be709261e52056c4fb0ac102ae000800d000a31ea02fc05f0cde4fcc04dc019010f00040ff81dc81074fec00c406d858256fc1b1405f8002017c02681a700da0064a0987cb0f4a000400680050a3230cc1a8949101f501b600081ff0551017e000827280bb146410b403583021392000c05f00da000405b8345006a135a000c0830002017c03686bd00ba2bd40438161015a06040bc849706e602ac04d867f01821b6c5f984d91ac5030641e8835272649e42b2947317d5026ea998e53013502ae02e80870302000404181792a662a4c57b8837250629ea043c08701060d0c1a2828301562a4c57b883714f502ae57a8291034a2e04b748b32810f021c05580c1007a025a060c05f007a0d2c387819d08f902ae043805f0fd5021e02f806d27a2021c9f5963f2c06581c1a28183081a2482043c05f00da03d40559421010d02ae1a393ea810f021c01e89c900be18bc036408780be01b407a803d06860d14a2981950425020e02f806d007a021c04184ad2c7e03d425f896e8107000401e80870156020c28c40ab80be01b401e8507027a06041a381e8810f017c036803d06860d14a1b862f27d6084c0d6870c80e755840d4947280db00f403680b7012e283cc1580ec80db0d141a1834b065600f436580010d72024c0a0806d0b36165430d80732d4e07acae480870db6002c9338a4c810f20d493c883b26f60d141a1832b0156009c0439493151d02ae148823f08120c82039c0c1052208fc0d28b8b2cde2cda036c0ff260e2e3a01ec34f007a06fc0e1818d02e601b4a7793cd25064d7428c406d82e606340de8151022601b434e881d0b9a13bc0c5406d82e60fea01ec173069e5024be494ef07f500c611f824115090086036811100620084a41840f05c626c2010c0210062057403681110156228a010c03100da00dc0888001098e19f418a84cb0d5a0c6ca4188a30326008428d403180da044401888a3006204440368037000200f410991df02c205e44fe80d1011e022426481e128a6211403940d1822201b4018803d0157084c2a2834d030202acb1f854c815700dc00080d0807b00c4088806d006e0004263867d0996025c00980090426477c141863f1e9206040bc817d2fa2045c1138afb0bb6419c1b48717007a48a4119920c806301b4018954508ee103ca41815502223d244d889070682121cad585ca8063551423b8031081e520c0aa811100da00dc00088f909be0ddc483834d0cfe19f40f3828301560346c39851a815757842919161108a0484833406d806e00042904037800201b429f816b02d211cc01b83350a3e039a01bc0370156096c03680010b5502ae000806d006e19f408880ab019f4e5c1a480968157000435f80370cfa113c26581110d5a0c541a481a10156008450740ab8636044450781930e1d00de036811100020a2429f840f01ba0444000806d0a7e05a40b58037012e0cac0bc80130156103c0b08473051216ac16b941727f608440fc822d038e03fc0ec839b040e0b0ca0a8952806f103c1448111006d02ae000806d0a7e05ac207816105120444039803782ba61cc068803680e70ea404b832b068201f4058983310d620d4443832280db0444094853b00da057426280730a76044409b80aa80db033c094853b0a460444000810f026e0d7c1a482cf012611f4036878a819f04a429d81110002049c097810f019e1774b0c883524f204dc1af847d06565ffc3b98a86826f0d34870821c825f04a429d811106ae02aa093c3372ff2211c37685fb021e586409140cf8896048c6868b99019e2c5a091c337024633645b480cf15bd048e3458cad108e495c08fd5610295043e094853b02221324262807380e602aa086c11f136100de07f897d045600da07ccd2b188621645b440e194420c82069d3f90031027e3b19498810b1544abe82af0eaa05b43fe4075a80220d493c883d0ffe1e6c22084fb0bba0cbcba192cd290e16d42dd978307720ffc11494a280cb366c69b8d77097631e460984dd104a38fa029cd37003234340328075010a357433e8052810b148c1e3407580ca)) (q (ReplayFast.packedGroup 6 0x3b60008d5c81d7000460940e780022f32068c001180d031e0008a9e8177000458a40b780022a1a055c00115d902960008ae081470004585409b8002229204ac00119f102460008b86811b00046a5408780022ffa040c0011af901d60f880a280e3117c33e81ca80db023404884bf29be1ae4a7e837680d30004b10832902c208ec91d4045841e01340228005001a0ea41d289dd00d201ae154801880d313ec5324045801a0114024801911126122024c04d041e0aa2022c3e9000a00341308037152100163c98001008a17ac33b800d24ca20d493c806913820d74b7482b116da5ffc6718c3502c2588400c84fb051e1104024800519f101a6000804524ca19dc006806900320d741588b6d02c258840008a0500924fec6a54069801a0114932883524f25ffc4f8404580d201ac1a0804480d701a41ba8001056200343c98069007a555441e883500e21ffc03580c500da08ec13582811c5a0c3cae48b0b108610e42c8813f0362590c58a40718002003441e88350f4a4c3493c806b08e208ec2da85bb15da061c194406b80020034986927908e20c9c3028aec80d30004006803d0cee006427d85e9079e1b2441e87a500d201ac93685b50c0633ac585820b1b5901ae03581a313e101ae27d86770bd21b2441a92792872066c4f84069801a00f400c85e909f619dc364883d0ffe01b4129806b06560d040348ceb004e031411d8075002d01ae00680190bd213ec33b86c9107a1ffc035806d851a14d4026406b89f619dc2f486c9107a1e942188281018a49b42da8ceb1baa06741474069800217a427d867706560d0401382b1296a2b5467594c30b6a1e84936405980b215d40c0837c80b305cc0c68c68808b000433b800d05621e4c6d6948515da58840b08375282900f6000879315a9006e0008ad4801b0034000801b1a821f1c6bb400d807a011400d8bdd001a2a4c11f8bc307a2181c979404580022fd201ec03d001a4f2441a92792e2e006c3e38ae2807b000450e8af900b2003200dc00d007a011403485e70036316449e80ba803701a411f80450562003433c801b08e6142433e86250eee4d0a034c001008a003433c803d15ee2be4b548026808b000401e8ba117ea2f4454984811785006e000801b007b000401e840715ea01146bb8d2315ee5c545c0806910924f9c6764069801a1dfcb7c84051ad50116000803d080e00342f180a1008a28740248af8808b00342f18407014220d493c9237007a0ac4065833724bd00f6000803d080e003457a8509009a2fd45f98bd109e201141a08bed2a8e025201ec001006e01a45fa803d17e501a600080691aee2bdc2fd83e080d300040068af50cc201ac57c405d80020f1a01bc001006d01662f180ba80372bd4006972d0036316c72a976b15f1006e000800d0036178cb968af50ce21a040fb972b18510156000851e807b17ec16a8a92801b00f4203800100aa2fd4158800d15ea19bc57c9265047e2db441a816124f252fc29f8d4280ab00040068af50cde01642f586c3106a49e402a971709e1015601e805515ea1a04006866f00ba09dc002405d801a01642f58af50cde1b0c41a92792e2e190202ccaf50d020034337966b152501565f582b1001a2bd4340866f055501060a78058807b003401e804080970abc18286870eb24dec0f282c905b6072416c404180822bd4000866f028901060008e5500022bd4340866f05625cb49d0403d801a010401e403788e600da020c00100962fd457c804100aa558496c848880ab0004b96404b8002012c02085fb00aa19dcb96965a80ab49dc549404b804e000402083e918b500de01b850c8083000402681e3067e0e9412685cd0bee1f7c02584f300ba01045fa8af9170635b467785eb047a07cc348839e80830134126804100aa17ac346804d049a19dc0348d1f16c6334411e81f3073d01a6000804d049a60fc5aa8ce7067611ac0408cda80bb00043ef8c5b004e30a461c983f1741012e00087df0096316c0138c29187210f45d0404b8002012c5fa80559bba2c7a025c0010cee0abc025826f15f1012e02094b1106a48dcac6404195e22b2c53d876915ad00f600081531aca2fac16e800d9ac600040068d770bf62fcc1f08af6801b00045f98d77001a350401e840715ea1a0415880411702059c3a44041800200f40068d411aee10146b58601080e2bd4340943a807b0e9457b80011aee2e0462c8ced10320c5c6b5400d83c6003462c812b1ad633b457b803d074a2e0201ec001103235da00dc00107dd00360008bf31aee101c57a8681056200145c080710e91001633f81e3009a0d0400285d5048a57e4c10807a800b000410786bf0bae0e3c1ee820500f614fa000c001001a006c002804115e9001600d8001001a001401e804b00aa2f7426e876124ae526457140558096069c01e404b809619bc0008273007a1a1400d800d000a31145d08167056211ac27085bb0b6e0292025c001001a006c0028d41007a09cc0d38c58807b00f400d8001001a2f4201ec03d0ce6006c000800d04e630e4b748ad6807b006c000800d1a4500a633f806c80370004002827300aa0174195801b046217640f881e3003200a4018803d056603ac5ba8d490aa209c4670403d8002001402540298052000402e801b046207c400c948f09f620d49869775018d00a6000805d0036) (q (ReplayFast.packedGroup 6 0x4fe400c82cb02021a8400681e904ea0c640a5404b816e06a4bc5401d8bf2154c00985dd047e5ecc04140138042001c95b8015000e004c00e81c30a1e617c9f5816b019e55e405e859c803b001c00e83590d7100760068015007202640ec804b0039026600a816a8097003428591432c0e2c1a00ec52902d64fac0574013802a00e409780ab0522012c0098092802b001c04c81c3002a04f425e40158132070c003850f02b60084c2f809b074604d46d780150039026604c809d03f1038e09d881e813b003401c85dd000e10bc04c80e3003213ec363883524f2039457f828f006e027409940e58d8e20d493c80a502ae5ffc1474099800e06140c6809881c7008400680d70042003428580551a49035e09d85131a490276bff80aa80e7021c0a982c50121016e2ee803902d20344162816c8073016c01c87c70bf60cdcbfc88470dda586416a8a9080b7016c039852303e501ce00c833700b600e427d8558807300840678337069601cc02d97f910961ffc01c828d0a4608540ed870f000e0c54a06963f06b2283a01cc05b0bf616fc0499783069a0064285803880e71f1c2fd80e515d5016e19b8073013a5fe442392572e2e2b7c00680d705fe027419b807300b65fe442392572e2e21249bd82b129ae009a06bc021019f1ae4003409d80e6003419b800717962f64bab884724ae2a7404e93ab164e056c5d44073800e008419b85fb05aa1e4cbfc884926f601cc35c82ff004e2a3c15994d6802b03d400a409b800e512401a93228097070c025405b800e070c2fd805b024501ce0038021256d018e5e5971715a5012e010813d18a900ce3468062804b049c09787810265001e01980b1000e0cdc019856b2ff2001e01280330162001c0c396e9018d001e012809b034a001c0f28033016260cc41e883b106a1e9493c80730fca0714025802680e7526411f947300e652fc0b0812702a2104499180188147061ca4c80c6813700cc05880250bba06940d0809b0146035c09b40a3804a068401985dd2de6555437781831076209cb74804a813702d41d440258066177404d802505fa051a012c0330cde026cc19883d106a1d1c3d29279004a006405180b7026e052c039841081471774b798333018e536c0734025800e00cc04d802527f619bcc19883524f220f49c985dd019e02dcb7980c6804b14443379833107a4e4c2ee819900424fec99180a30b3615940128373085e03c2051c0912de6021a04dc033000e0794337825301c60064c19883b0fca04140ca809b018e101405186830b2a04fc40996c51c4a110c21f814d060e225a082c0190cde60cc41e87a5106a49e408684050209043600c866f306620f43d287f3106a49e4086883b0fca0d0416781c30a46154c2fc813f10265b1414682930502143ca9084432ece0f941f38f672ffe4c7a086c1eb04165b1c051810581a201cc208814e81c7001c01981e5068202c4c19883d272620d493c93fb00424c3441d80e3019e00cc0589833106a49e441e87f3264610140b0947302ae021c07397f501a1038e3f28511018e02940d88685020a166c2b289370d5202ac1b9846905fe0f64277946902ee537c17d40cf847e033c1588e11297e0232067c133010e240c0734033800e148c06780e300660434291803327f603ac07c818b01f6043c20285a301fd043607c811702420cbc0759561125a1ddc0c5867f0be61722071c0cf0226077419980f904ca1d0c92b956101d5033e0678b130bf606aa067c681019e0cdc1d0884724ae04342ca8a9d01c6047a086c3370742211c92b884b0ffe1fcc0fb80cf004e2a7415887c715d62b4c56f873112d22c2400c83d9080a57e40b0806e819f0cdc2fd83e1019e0e8442587f300fa2c9c5ec8bcb080a1cc460240e587c22f9a067c3a110961d1ca6d86810afe2f2a025d6670ce6012a04bcd5917ce31fc5754007819e07f40ff813b000e0d641b783c324060d6c0499229045206fc108920d05ca48841f191df029a06247cf80e50e35001e0ff813b1e9207f406783e3001a45840db810d012e477c14182270302445c0cd90372a2e10740038f9f074e0e520c0c4ad2c7e06040be85cb114504360ff813b03fa247c25682ff063e0434b1f89bd114507fe0f980ce83fb033c0fc81fd02e6076a0fec1f9001a04ec0c681110a4907e60678513001a01544d440cf801a0064b03844100aa4862000c001019d07ce00086b680cb000403240538002014a05ac001016900ee000803a83db00042554149800205220f4c00106f101f6000807c81ef000407b41e5800215c20f0c00106c90426000810883bb000425241a1800206820edc0012c41076600089e88207000408141cb8002156a0e4c001152d071e000885e838b00046d641c1800211fa0d6c00115b106a600084ce834b000444341a380020e0a0ccc00110a504060008100832b0004450418b8002361a0c3c0011755060e0008b3e82db0004636416b80020d220b4c0011719059e00088e082cb000446e416380022daa0abc00117b505460008c34829f0004680414b80022d7a0a3c001172d05160008d0a828300046ad413d8002148209dc0010a3904de0008b28826700045f4412f80022dda095c0011aa1049e0008c4e8243000463c41178002366a089c0011731043e0008d3681ff00046c940fb8002343207cc001162d) (ReplayFast.packedGroup 6 0x340c880a30266008417f835f07220cac09b83250f3e058400d4021803a007c00680010cde498c41d87e5122a055a00fc007000219bc931883524f220ec3ac823f0bd6013400a8dd52ac20584195835f05fe21940ea819d000a0c2cad58f88803b004c1d480130002001408180b50bd602ea00ac007000200540228005036a003400e801913e2039a00ec00700920056003801d009a06fc06a801503120d3c12e95c900aa492200ec00d0026000400a85eb036a0d740b980a1106a15dc0a5812f13e2006e0ed8018802b001c0df8001002a083c06a801b003a0324199834f2029007601e8a8c803702dc3c98a72802b001c0da8013009a0004006801b085e0054035401b800e03a200ac4fb00be14c405d87d90fae0cdc3769237280218dc3684013802a001c02680e90026101ca41811106be0c6c0c98148802b001c02680e9085e00340098407099a12dc000816b074a006c4ee80ad0031004e02e80070cfa013400981a3002a06fca4e80e9078601e200ac013080e003400a80e3011204d427980f50276016200ac0130346144c006813b103e117c038806d02f6084a009c00d003a001c33e804d037e03a435882a500f10006003800d0026005401080190a2604ec000801f0a4a06fc0dc80788003001c00a867d00420064289804d002604ec014800d05de04444d481d300ae0002010c00d0042002c19b86430f9a5dd2014c0210016003419b86430f9a00a4bba801880530054009800d0036144c09d81bd099a3492010c007002a19f4203801300162f9c626833d00420e946a48aeb00ee0e6434b8d4e80432dd40058407189a1a342bf401f8026035c006401d8276349200ac0150f8e002a00ac013012e002a009c007002a002c009840717522a74198823f044607cc5e58635180a006430384c28027001c00580cb009a005400681f300322f645e583a900fa12ec21883cb198a07dc0498d03109621244268c050f4a1f94378869f002611942998bfd08f6037c2de97770612245200ac007002a101c350800b009a007419b801f12ae5c5c96c8159109e054c97f826d18d5007e005801f0eee2124a548062803f002c19b970b000e4dec3ac82af00161a3419b927f25fe17dc19f801f05b207ac12187fd1af5007e003800b24fe17dc19f833725fe52a434687590efe0abc3508303060233dc33c81d71266534492682cd076a041c2d295930239005600e801f2e16005200fc3370015007600f80070016101c013804d001a00749428b09109607ec15a87a505520e2c56985270031007e589800b003e07dc013401f80160cdc00a884b108e1e9492b80070562002c19b8ad3003e00640ed816100de500c11d8328803f001c0058607001a52449368a85018a0d04168401d804e0abc003800b00764bfc423925710961e940138ad3003a00640ed816100d201ba00ec00d10162b7a00ac00b29c6169a005c007002a007419f8007002a007400f800b2b92090c01080f9003217b407f85530bee083c08981e101f608f496a83cb0dfd0086003801504b20076003810f022e00540058121034e019407693fb001d006e003820f03e201d40dc8250802b043c0c580150016048407c80eb022e011c3aa875f09b900560c580f7002a03b407580f9003619e40058121055e11a4284867d0c4a1ddca4c401b800e013400581210d2619e4157855126ee55f43bb87550ffa0bfc35c81110bca0d7a00ac00b024203ac33c82af01f21544235957d0fc21d549268373008e045c33e87fd059a20c417f811b0d2e174ca0e80ff0a26003431880188017002c20381168017043c00580ed08d603ac1588673002a03fcb5587c9276a03ea00ac007057a043c34280eb0ce6002c07682b104161fc40894013800e00a2005c0fb000e004c08b800b01fe005400d95f902c200741db95bf0546003a00ec0eb03d6082c08981dd0482182c19993df0cc9006e00383d9001d005600681f300a5004e284869928921b9402a8114801703ac087800b0316205c3f787e32df203e2005c0eb021e4fec00c80f9000e0f2c33f83930c06154c28482b1047e17b4725959f0e021cec0b093492bee17340608424800f00e4009801501da001c0058021013600da00ac013007203ac07c80150072001c009867d021e11ac33c85510562006c3ac84630ffa048417f802104ad006e11f82b10eee52fa00ac0130072062c9fd800a802700e4009801d00860054006805b0036086404a401b8072016c009801d0086005400682190096598c00d404b802600e400e8043002a003402d821901cd010e33a8677010d005601c8013003a001c0fa81a500b60054025823d00e6061c0438157065e010c966404b8362009c052804b00871544235804280e700e4009801d000e07d402d80150bba0a44042807302a613e4131801904fe0202042c05b052208f401c800703ea06942ee81d703de4efa02dc0390026007400a8007016e04dcacd809100b600340fa84c70306058c235808480b700e400a801d2b36059c0b2800700261a8427b80fd107a20d441f87a50ffe4c3437882750295007600396530026007427c8082803b00e40098015000e007431c8677030e04dc063832f0bfe087c069401d8072177400a81a5000e1b2441e8835107e1e6c3d287ff261a49e4378804b04de007402d86972892004c01c8015000e)))) (q (q (ReplayFast.packedGroup 6 0x3c0058bd8801f000c0048001002a001c007807d01b20e42005c0030016101c5d48a9d09022f2a007c00317b2003c001800d003217b454e400f8006002c5938609001e0cdc085884704825b52007c003001a00641e58bca801b000400380da8013070c0004005800e00041d5817d2645000e0038001009a036c07482bf039e00140538009027a000c27995f68013001c000804d01d2073c06d8005018600ac05381c30026004400184f30a9655141be4005800e000402680e90026070c008800309e600140078009001a0fda004c0070002000c1d981c3001201340098391003e022c19582b12456038200fc607300d003e0038001000a0134074842f0026070c00880090722036c00c8003076613cc01087790f4a003c1fb8147028a07b41e59488801f0004006c53b0c42256a002c001000e013400981c300060024002800b0722036c00c83f901160cac27c800f00510016000800701b6006400183f903860134009808b065600143bc82b100190016000800701b6006400183f903860134009808b06560ac400292d9001b0c842da800c800b000400380db0032000c1fc804d0386002400983910766210400280a12ea100160008007109e0134002814303c6036c00c800307f20fb40e1801301160cac1d9800d100a589c2a896fb036233dc14b8cf4801b001c00081c3009a004c045832b00120e4400183b3006248ac33b83bc800b000400380db0032000c1fc83ed03860134009808b065600241c885f703f60ac4002800b00620c84b6a877925b2211c40296270aa65bec67f40058002001c15881fb0bee036c00c800307f20fb40e1804d0026022c195800907220ecc33b8005077a48ac19096d50ef24b6442388052c4e154cb7d8cfc800b0004003800d03f617dc06d801900060fe41f681c3001201340098391003e00843bc880504820012010c0070002070c026801301160cac00483912ac2008200fc0070002013407481cf057e000c2798553035a04ac1c6803706fe01041e081df00f6258a00dc7a108510036000800703f617dc06d80190006070c026801300120e441d984f9001600e4344943a80070004287801500260034af08001002a070c008873d0002001c004800d0386022c1768015039a004415f801703a236944fc8003003e4892001c0070002002415e8397059e03bc9138203243e476c0018060802f001c0594015800e0132006c007009a0034009c001000e0364004400d800e0004006804d03860046003800907224fac074400d800e013400081c3000e000407480590a6e192a004c0070002013c00380010386036c02680e90012022c00680110002143c21b819709d600ac9f440118002070c004896f001b0004003804d01d2003429d850f0012073c21780db00320584a10817905a200d424b95bf06c600440098673176200542f4877103965f640124015801607242be80dd02fe0422009c001000e01340e1800901d2003429d808b281a073ca1081790a1e125cadf82d103820142008c007005e0002006c007000201340e18009011603a415b8c5502ba02e41c7836102e20032004c34b000e000402680e90386004462a854101b600246d29521031e1324011837c8013004c000800701b6006400481c3038e17a433b82b10022315402680e90a8204a4195801502364ff464540138002004400481290026005c00d800b006600ea00dc0070002036c00c84f915d2337c4b68140802f00040038009002204a419580db003219cc00b85e909f2072c30583bd0051005e00580330afd004e0038001009a03a40e1801118aa150491240098002001c0e1804d0022094c11781e3050a001c000804d01d2070c0088c550a82073c06d838915de002415d80010026001c0e182990ea61cb40dd91608023001c000804d01d2070c287834b02d608bc0f1801b002258fc13d9603032e00b40f38239024a01fa008c0010026001c1a5816b003608bc0f18253009a03a429d82b701b6070c00b861d2b9208840138881002205e433582990ea61cb40dd8a0b007e295ca1183bb075e23b408c914880230004003801306960134074853b038605ac00d82b7002e009c440822f03c65724110861d04a6291c0af807f040259244bc80110cae171c09c9385033e0eec1d790be80230004009800712f2291c0e18881009a187414c94230ea61cb40dd801102de373c7318954804f00042878437260e322a00dc001000e08bc2e1820f009a03a429d850f035e073c06d818f01510056003867705620054137956109f21ddc3ac82cd03aa075c1e0801a802b17a4013803d09f2005201ec2b10cee5d043ce8305245500ee2bf8b948073363cb8a8b8a806f00040478473024a05d2014c773025d008e20781310046322a00fc1552c3a04f200ec001000e013a00dc455011900561f580aa8027148c000400daaf20eb2002c23f016d00060038001001a013400a8005002607dc00d835f003a006427d85e914c9007600381f1009a03a40a181b903a617dc11b80cd2c2d006e0068001000a004c0fb832b29c6159c42383db24ae1bb4488948f0032009c546834114e61c84548955903b5004e00983a900021e4c002c01d0002006c063801f25b20014010d71d016d007e337800d1082523c0418dd28037001c00e801f01ce00043379263106a49e411f8015009a) (ReplayFast.packedGroup 3 0x140078187072204dc30580c92daa1d0c3d08269085a07ac1c58393076e0342002c00307960f4400c80050265003e004800b00060004003801501160cac063823f259a4b64420877b0e461ddc3db8779003a0ea400781570d0a12dc2f596bf01a207ec13682a1010e00642a8982f2d9e04cc1738161025a06cc21184b2801f00240058003000e005400080c7047e17ac045832b003a02c4287829d00320f2c0078187034a4b34137877909f25afc09980d108e607ec15f833902f2258a007c00b000200240038003053a00641e5850f30be10bc03380c7047e17ac045832b017e0ae409b860b01925b5400d400b8006)) (q (ReplayFast.packedGroup 2 0x2e741c88b1a801f005400080070022002400380030016001400080bf07c600bc00b81cf178208dcab98b9c800b000c073800f000900461e28018800b000c063800302ae000c0c3800505fe0694197809e801f00240008015000e001405f8237039e03a2002c00b0012001c001808b018e0cac2f5823f02ae) (q (ReplayFast.packedGroup 1 0x1e006801880030004303800480030004003800300160014004801903a203cc54689011635002600580050006002400385e9001e00741d481f706da) (ReplayFast.packedGroup 0 0x740018007000a000400596170751001e00385e90015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33001 : (runProg 6 (evenMask 217) (s33001,get4 s33001 0) p33001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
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
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [33] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6029 := (m.poolC false [6, 9] [48] 0 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6049 := (m.poolC false [6, 18] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 33] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6601 := (m.poolC false [33, 34] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h47 h64 h78 h94 h96 h103 h106 h107 h116 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s33001 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3801,(R Z6989 u47 47),(R u1 Z5 1)⟩,⟨Z950,(R Z4644 u126 126),(R (R Z7814 u64 64) u128 128),Z950⟩,⟨Z1949,(R Z5408 u90 90),Z1949,Z1949⟩,⟨(R u53 Z2817 53),Z6105,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z164 68),(R Z4165 u86 86),Z7190,(R u68 Z164 68)⟩,⟨Z1176,(R Z5069 u86 86),Z1176,Z1176⟩,⟨(R u106 Z2166 106),(R Z5658 u103 103),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3000 57),Z6306,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z387,(R Z4289 u90 90),(R Z7367 u47 47),Z387⟩,⟨Z1396,(R (R Z5181 u86 86) u126 126),Z1396,Z1396⟩,⟨(R u106 Z2375 106),(R Z5746 u103 103),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3359,(R Z6592 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4498,(R (R Z7545 u64 64) u128 128),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u106 Z1749 106),(R Z5296 u126 126),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2639,Z5859,Z2639,Z2639⟩,⟨Z3620,(R Z6826 u47 47),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3840,(R Z7020 u116 116),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z4674,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u4 Z982 4)⟩,⟨Z1990,Z5451,Z1990,Z1990⟩,⟨(R Z2880 u64 64),Z6170,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4185 u86 86),(R Z7235 u47 47),(R u1 Z186 1)⟩,⟨(R u96 Z1216 96),(R Z5090 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2191,Z5684,Z2191,Z2191⟩,⟨Z3052,Z6357,Z3052,Z3052⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4310 u90 90),(R Z7408 u47 47),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5202 u90 90),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),(R Z5798 u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,⟨Z3462,(R Z6642 u47 47),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z711 15),(R Z4526 u103 103),(R (R Z7622 u64 64) u128 128),(R u15 Z711 15)⟩,⟨(R Z1815 u107 107),(R Z5320 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2684,Z5961,Z2684,Z2684⟩,⟨Z3682,(R (R (R Z6883 u64 64) u116 116) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,(R (R Z7052 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R Z4701 u126 126),(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z2044,(R Z5478 u107 107),Z2044,Z2044⟩,⟨(R u57 Z2921 57),(R Z6222 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z269 78),Z4228,Z7274,(R u78 Z269 78)⟩,⟨Z1303,(R Z5134 u86 86),Z1303,Z1303⟩,⟨(R Z2266 u42 42),(R Z5700 u126 126),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3179 u61 61) u64 64),Z6422,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),Z4345,(R Z7458 u47 47),(R u4 Z555 4)⟩,⟨(R u96 Z1584 96),(R Z5247 u103 103),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2491,(R Z5821 u126 126),Z2491,Z2491⟩,⟨Z3534,(R (R Z6686 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z799 78),(R Z4551 u103 103),(R (R Z7681 u64 64) u128 128),(R u78 Z799 78)⟩,⟨(R u68 Z1853 68),(R (R Z5365 u90 90) u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2738 117),(R Z6021 u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3729,Z6917,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3966 u126 126),(R Z7155 u47 47),(R u4 Z146 4)⟩,⟨Z1150,(R Z4722 u126 126),Z1150,Z1150⟩,⟨(R Z2079 u103 103),Z5496,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2940 121),Z6265,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4251,Z7299,(R u4 Z341 4)⟩,⟨Z1372,(R (R Z5164 u86 86) u107 107),Z1372,Z1372⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R Z5730 u103 103) u126 126),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R Z3261 u128 128),(R (R Z6489 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z599,(R Z4469 u103 103),(R (R (R Z7487 u47 47) u64 64) u128 128),Z599⟩,⟨Z1659,(R Z5277 u107 107),Z1659,Z1659⟩,⟨Z2560,Z5839,Z2560,Z2560⟩,⟨Z3574,Z6781,Z3574,Z3574⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z4616 u107 107) u126 126),(R (R (R Z7732 u64 64) u116 116) u128 128),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1919 u103 103),(R Z5392 u90 90),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2757 53),Z6057,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3775,(R Z6943 u47 47),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3808,Z7002,(R u1 Z9 1)⟩,⟨Z958,Z4649,(R (R Z7826 u64 64) u128 128),Z958⟩,⟨Z1962,(R Z5412 u90 90),Z1962,Z1962⟩,⟨(R u53 Z2821 53),Z6118,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4170 u86 86),Z7196,(R u68 Z168 68)⟩,⟨Z1180,(R (R Z5073 u86 86) u90 90),Z1180,Z1180⟩,⟨(R u106 Z2175 106),(R Z5662 u103 103),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z3010 57),Z6322,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4294 u90 90),(R (R Z7382 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R Z1415 u32 32),(R (R Z5185 u86 86) u126 126),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R (R Z5750 u103 103) u126 126),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3376,Z6601,Z3376,Z3376⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4504,(R Z7558 u47 47),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1761,Z5303,Z1761,Z1761⟩,⟨(R Z2661 u116 116),Z5863,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3637,Z6850,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3860,(R Z7024 u47 47),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z4682,(R (R (R (R Z7852 u47 47) u64 64) u116 116) u128 128),(R u4 Z989 4)⟩,⟨(R Z2001 u47 47),(R Z5457 u103 103),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2901,Z6182,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z207 65),Z4194,Z7243,(R u65 Z207 65)⟩,⟨(R u96 Z1228 96),(R Z5095 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2199,Z5688,Z2199,Z2199⟩,⟨(R Z3074 u64 64),Z6377,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z500 15),Z4324,Z7423,(R u15 Z500 15)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5207 u90 90),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2469,(R Z5807 u107 107),Z2469,Z2469⟩,⟨Z3471,Z6654,Z3471,Z3471⟩⟩,⟨⟨(R u15 Z719 15),(R Z4534 u103 103),(R (R (R Z7632 u64 64) u116 116) u128 128),(R u15 Z719 15)⟩,⟨(R u4 Z1822 4),(R (R Z5325 u90 90) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2721 53),Z5974,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3688,(R (R Z6900 u64 64) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3883,Z7077,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4708,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2053,Z5484,Z2053,Z2053⟩,⟨(R u57 Z2928 57),(R (R Z6229 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u15 Z301 15),Z4237,(R Z7280 u47 47),(R u15 Z301 15)⟩,⟨(R Z1311 u30 30),(R (R (R Z5139 u86 86) u103 103) u107 107),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u106 Z2281 106),Z5704,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R Z3183 u30 30) u61 61),Z6434,(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨(R u4 Z563 4),Z4353,Z7469,(R u4 Z563 4)⟩,⟨(R (R Z1605 u79 79) u93 93),Z5252,(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨Z2502,(R Z5826 u126 126),Z2502,Z2502⟩,⟨Z3542,(R (R (R Z6708 u47 47) u64 64) u128 128),Z3542,Z3542⟩⟩,⟨⟨(R u1 Z814 1),(R Z4594 u107 107),(R (R (R Z7687 u64 64) u116 116) u128 128),(R u1 Z814 1)⟩,⟨Z1871,(R (R Z5370 u90 90) u103 103),Z1871,Z1871⟩,⟨(R u117 Z2742 117),Z6029,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3737,Z6924,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4129 u86 86),(R (R (R Z7172 u64 64) u116 116) u128 128),(R u4 Z151 4)⟩,⟨Z1155,Z4728,Z1155,Z1155⟩,⟨Z2083,Z5500,Z2083,Z2083⟩,⟨(R u121 Z2944 121),Z6274,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4265 u90 90),(R Z7304 u47 47),(R u4 Z351 4)⟩,⟨Z1379,(R Z5169 u86 86),Z1379,Z1379⟩,⟨Z2342,(R Z5734 u103 103),Z2342,Z2342⟩,⟨Z3323,Z6501,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z632 78),(R Z4477 u107 107),Z7506,(R u78 Z632 78)⟩,⟨(R u65 Z1689 65),(R (R Z5283 u107 107) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2583,Z5844,Z2583,Z2583⟩,⟨Z3581,(R Z6790 u47 47),Z3581,Z3581⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4622,Z7782,(R (R Z916 u86 86) u90 90)⟩,⟨Z1929,(R Z5396 u90 90),Z1929,Z1929⟩,⟨(R u53 Z2761 53),Z6073,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3782,Z6947,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,(R Z7006 u47 47),(R u1 Z13 1)⟩,⟨Z967,Z4656,(R Z7834 u47 47),Z967⟩,⟨Z1968,(R Z5416 u90 90),Z1968,Z1968⟩,⟨(R u117 Z2836 117),Z6142,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4176 u86 86),(R Z7200 u116 116),(R u68 Z172 68)⟩,⟨Z1186,(R (R Z5080 u86 86) u90 90),Z1186,Z1186⟩,⟨(R u106 Z2180 106),(R Z5676 u107 107),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3014 57),(R Z6338 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4301 u90 90),(R (R Z7391 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R u96 Z1425 96),(R Z5189 u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u78 Z2389 78),(R Z5790 u107 107),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3412,(R Z6617 u47 47),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z696 78),(R Z4508 u126 126),(R (R Z7563 u64 64) u128 128),(R u78 Z696 78)⟩,⟨Z1773,(R Z5308 u126 126),Z1773,Z1773⟩,⟨Z2667,Z5867,Z2667,Z2667⟩,⟨Z3647,(R Z6866 u47 47),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R Z7031 u47 47),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4686 u126 126),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2032,(R Z5461 u103 103),Z2032,Z2032⟩,⟨(R Z2909 u128 128),Z6190,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z214 65),Z4208,Z7259,(R u65 Z214 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5099 u86 86),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R Z2212 u47 47),Z5692,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3099 u116 116) u128 128),(R Z6394 u116 116),(R (R Z3099 u116 116) u128 128),(R (R Z3099 u116 116) u128 128)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4333 u107 107),(R Z7432 u116 116),(R Z540 u79 79)⟩,⟨(R u29 Z1566 29),Z5214,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z5813 u107 107),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3495,(R Z6666 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4541 u103 103),(R (R Z7659 u64 64) u128 128),(R (R u15 Z730 15) u47 47)⟩,⟨(R u4 Z1831 4),(R Z5355 u90 90),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),Z5985,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3696,Z6905,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3906,(R (R Z7081 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1101 u30 30),(R Z4714 u126 126),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2068,Z5488,Z2068,Z2068⟩,⟨(R u121 Z2932 121),Z6237,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4241,(R Z7287 u47 47),(R (R Z329 u79 79) u103 103)⟩,⟨Z1346,(R (R Z5144 u86 86) u103 103),Z1346,Z1346⟩,⟨Z2287,(R (R Z5718 u103 103) u107 107),Z2287,Z2287⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6450,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4360,Z7474,(R u68 Z577 68)⟩,⟨(R u96 Z1637 96),(R Z5256 u126 126),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5831,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3548,Z6725,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z845 65),(R Z4604 u107 107),(R Z7716 u116 116),(R u65 Z845 65)⟩,⟨(R u53 Z1885 53),(R (R Z5383 u90 90) u107 107),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2747 117),Z6037,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3743,(R Z6929 u47 47),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4144 u86 86),Z7179,(R u4 Z156 4)⟩,⟨Z1161,(R Z4732 u126 126),Z1161,Z1161⟩,⟨(R u57 Z2102 57),(R Z5504 u126 126),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2948 57),(R Z6286 u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4272 u90 90) u103 103),(R Z7329 u47 47),(R u68 Z365 68)⟩,⟨Z1387,(R Z5173 u86 86),Z1387,Z1387⟩,⟨Z2347,(R Z5738 u103 103),Z2347,Z2347⟩,⟨Z3337,Z6513,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z680 78),Z4484,Z7518,(R u78 Z680 78)⟩,⟨Z1706,Z5288,Z1706,Z1706⟩,⟨(R Z2608 u116 116),(R Z5848 u126 126),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3587,Z6800,Z3587,Z3587⟩⟩,⟨⟨Z932,Z4630,(R (R Z7790 u64 64) u128 128),Z932⟩,⟨Z1937,(R Z5400 u90 90),Z1937,Z1937⟩,⟨(R u117 Z2782 117),Z6082,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3787,Z6965,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R Z7013 u47 47),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z4668 u126 126),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u4 Z973 4)⟩,⟨Z1974,Z5446,Z1974,Z1974⟩,⟨Z2859,(R Z6162 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z176 1),(R Z4180 u86 86),(R Z7224 u47 47),(R u1 Z176 1)⟩,⟨(R Z1207 u32 32),(R (R Z5084 u86 86) u90 90),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2185 106),Z5680,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z3029 121),(R (R Z6346 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z436,(R (R Z4305 u90 90) u126 126),(R (R (R Z7397 u64 64) u116 116) u128 128),Z436⟩,⟨Z1430,(R Z5193 u90 90),Z1430,Z1430⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R Z5794 u107 107) u126 126),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3418,(R (R Z6626 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4518 u103 103) u107 107),(R (R Z7577 u64 64) u128 128),(R u15 Z706 15)⟩,⟨Z1789,(R Z5312 u126 126),Z1789,Z1789⟩,⟨Z2675,(R Z5871 u126 126),Z2675,Z2675⟩,⟨Z3671,(R Z6875 u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z35,Z3875,(R (R (R Z7036 u64 64) u116 116) u128 128),Z35⟩,⟨(R Z1018 u116 116),Z4694,(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z2038,(R Z5474 u107 107),Z2038,Z2038⟩,⟨(R u57 Z2916 57),Z6210,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4220 u107 107),(R (R Z7264 u64 64) u128 128),(R Z249 u14 14)⟩,⟨(R u121 Z1277 121),(R (R Z5129 u86 86) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,(R Z5696 u126 126),Z2247,Z2247⟩,⟨(R (R Z3103 u116 116) u128 128),Z6406,(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨Z546,Z4340,(R Z7441 u47 47),Z546⟩,⟨(R u15 Z1570 15),Z5218,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2484,Z5817,Z2484,Z2484⟩,⟨Z3505,(R Z6678 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4546 u103 103) u126 126),(R Z7671 u116 116),(R u15 Z767 15)⟩,⟨(R u4 Z1837 4),(R Z5360 u90 90),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),Z6006,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3721,Z6910,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3915,Z7124,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,Z4718,Z1134,Z1134⟩,⟨Z2073,(R Z5492 u126 126),Z2073,Z2073⟩,⟨(R u121 Z2936 121),Z6246,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z334,(R Z4246 u126 126),(R (R (R Z7292 u64 64) u116 116) u128 128),Z334⟩,⟨Z1363,(R (R Z5159 u86 86) u107 107),Z1363,Z1363⟩,⟨(R (R Z2316 u47 47) u61 61),(R (R (R Z5723 u103 103) u107 107) u126 126),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3257,Z6469,Z3257,Z3257⟩⟩,⟨⟨(R u68 Z589 68),(R Z4364 u126 126),(R (R Z7482 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5264 u103 103),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5835 u126 126),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3566,Z6742,Z3566,Z3566⟩⟩,⟨⟨Z885,(R Z4610 u107 107),(R Z7728 u116 116),Z885⟩,⟨(R u117 Z1905 117),(R (R (R Z5388 u90 90) u107 107) u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,Z6046,Z2753,Z2753⟩,⟨Z3759,Z6937,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4156 u86 86) u107 107),Z7184,(R u68 Z160 68)⟩,⟨Z1169,(R (R Z5064 u86 86) u107 107),Z1169,Z1169⟩,⟨(R u121 Z2126 121),(R Z5508 u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2955 57),Z6298,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4282 u90 90),(R (R Z7342 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1391,(R Z5177 u86 86),Z1391,Z1391⟩,⟨Z2356,(R Z5742 u103 103),Z2356,Z2356⟩,⟨Z3352,(R (R Z6530 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),Z4491,(R (R Z7538 u64 64) u128 128),(R u94 (R u78 Z684 78) 94)⟩,⟨(R Z1736 u42 42),Z5292,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2613,Z5853,Z2613,Z2613⟩,⟨Z3594,Z6812,Z3594,Z3594⟩⟩,⟨⟨Z941,Z4638,(R (R (R Z7796 u64 64) u116 116) u128 128),Z941⟩,⟨Z1944,(R Z5404 u90 90),Z1944,Z1944⟩,⟨(R u53 Z2807 53),(R (R Z6097 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3793,Z6976,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,(R Z6990 u116 116),(R u1 Z6 1)⟩,⟨Z952,Z4646,(R (R (R Z7816 u47 47) u64 64) u128 128),Z952⟩,⟨Z1951,(R Z5409 u90 90),Z1951,Z1951⟩,⟨(R u53 Z2818 53),Z6106,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z165 68),(R Z4166 u86 86),Z7191,(R u68 Z165 68)⟩,⟨Z1177,(R Z5070 u86 86),Z1177,Z1177⟩,⟨(R u106 Z2167 106),(R Z5659 u103 103),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z3001 57),Z6314,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4290 u90 90),(R Z7368 u116 116),(R u1 Z389 1)⟩,⟨Z1397,(R Z5182 u86 86),Z1397,Z1397⟩,⟨Z2376,(R Z5747 u103 103),Z2376,Z2376⟩,⟨Z3372,(R Z6594 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z689 78),Z4499,(R Z7549 u47 47),(R u78 Z689 78)⟩,⟨Z1750,Z5297,Z1750,Z1750⟩,⟨Z2658,(R Z5860 u126 126),Z2658,Z2658⟩,⟨Z3629,(R (R Z6828 u64 64) u128 128),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3854,(R (R Z7021 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z4676,(R (R (R Z7848 u64 64) u116 116) u128 128),(R u4 Z984 4)⟩,⟨Z1996,(R Z5452 u126 126),Z1996,Z1996⟩,⟨(R Z2881 u64 64),Z6173,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4186 u86 86),(R Z7236 u116 116),(R u1 Z193 1)⟩,⟨(R u96 Z1217 96),(R (R Z5091 u86 86) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2193,(R Z5685 u126 126),Z2193,Z2193⟩,⟨Z3068,Z6358,Z3068,Z3068⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4312 u90 90),(R Z7409 u116 116),(R u106 (R u78 Z473 78) 106)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5204 u90 90),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2454,(R (R Z5800 u107 107) u126 126),Z2454,Z2454⟩,⟨Z3465,(R Z6646 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z713 15),(R Z4528 u103 103),(R (R Z7626 u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z5321 u90 90),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2690,Z5962,Z2690,Z2690⟩,⟨Z3683,Z6889,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,(R (R Z7067 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R Z4702 u126 126),(R u53 (R u29 Z1043 29) 53),(R u53 (R u29 Z1043 29) 53)⟩,⟨Z2046,(R (R Z5479 u107 107) u126 126),Z2046,Z2046⟩,⟨(R u57 Z2922 57),(R Z6224 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z277 u86 86),Z4230,(R Z7275 u47 47),(R Z277 u86 86)⟩,⟨Z1304,(R Z5135 u86 86),Z1304,Z1304⟩,⟨(R Z2268 u42 42),Z5701,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R (R Z3180 u30 30) u61 61) u64 64),Z6425,(R (R (R Z3180 u30 30) u61 61) u64 64),(R (R (R Z3180 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4346,(R (R Z7460 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R u96 Z1586 96),(R Z5249 u107 107),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2495,Z5822,Z2495,Z2495⟩,⟨Z3538,(R Z6694 u116 116),Z3538,Z3538⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4552 u103 103),(R (R Z7684 u64 64) u128 128),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u68 Z1857 68),(R (R Z5366 u90 90) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),(R Z6022 u116 116),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3730,Z6920,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3970,(R (R Z7162 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1151,(R Z4724 u126 126),Z1151,Z1151⟩,⟨(R Z2080 u103 103),(R Z5497 u126 126),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u121 Z2941 121),Z6266,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4253 u90 90),Z7301,(R u4 Z345 4)⟩,⟨Z1373,(R Z5165 u86 86),Z1373,Z1373⟩,⟨Z2325,(R Z5731 u103 103),Z2325,Z2325⟩,⟨Z3263,(R (R Z6490 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u29 (R u15 Z611 15) 29),(R Z4470 u103 103),(R (R (R Z7488 u64 64) u116 116) u128 128),(R u29 (R u15 Z611 15) 29)⟩,⟨(R u1 Z1663 1),(R Z5278 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z5841 u126 126),Z2576,Z2576⟩,⟨Z3575,Z6782,Z3575,Z3575⟩⟩,⟨⟨(R Z913 u86 86),(R Z4617 u107 107),(R (R Z7775 u64 64) u128 128),(R Z913 u86 86)⟩,⟨Z1924,(R Z5393 u90 90),Z1924,Z1924⟩,⟨(R u53 Z2758 53),Z6058,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3776,(R Z6944 u116 116),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3809,Z7003,(R u1 Z10 1)⟩,⟨Z961,Z4650,(R (R Z7829 u64 64) u128 128),Z961⟩,⟨Z1963,(R (R Z5413 u90 90) u126 126),Z1963,Z1963⟩,⟨(R u53 Z2822 53),Z6122,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4172 u86 86),Z7197,(R u68 Z169 68)⟩,⟨Z1181,(R (R Z5076 u86 86) u90 90),Z1181,Z1181⟩,⟨(R u106 Z2176 106),(R Z5672 u107 107),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z3011 57),Z6326,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4296 u90 90),Z7383,(R u65 Z415 65)⟩,⟨Z1418,(R Z5186 u86 86),Z1418,Z1418⟩,⟨(R u78 Z2383 78),(R Z5751 u103 103),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3378,Z6602,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z693 78),(R Z4505 u126 126),(R (R Z7560 u64 64) u128 128),(R u78 Z693 78)⟩,⟨Z1765,(R Z5305 u126 126),Z1765,Z1765⟩,⟨(R Z2662 u116 116),(R Z5864 u126 126),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3641,(R Z6853 u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3861,(R (R Z7026 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z4683,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2002 u47 47),(R Z5458 u103 103),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z2906 u116 116) u128 128),Z6185,(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z208 65),Z4195,(R Z7245 u47 47),(R u65 Z208 65)⟩,⟨(R Z1231 u86 86),(R Z5096 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2204,Z5689,Z2204,Z2204⟩,⟨(R Z3075 u64 64),Z6378,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4325 u103 103),Z7428,(R u15 Z506 15)⟩,⟨Z1553,Z5210,Z1553,Z1553⟩,⟨Z2472,(R (R Z5809 u107 107) u126 126),Z2472,Z2472⟩,⟨Z3472,Z6658,Z3472,Z3472⟩⟩,⟨⟨(R u15 Z722 15),(R Z4536 u103 103),(R Z7641 u116 116),(R u15 Z722 15)⟩,⟨(R u4 Z1825 4),(R Z5326 u90 90),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),Z5977,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3690,Z6901,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z88,Z3884,Z7078,Z88⟩,⟨Z1088,Z4709,Z1088,Z1088⟩,⟨Z2055,Z5485,Z2055,Z2055⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z6230 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z304,Z4238,(R (R Z7282 u64 64) u128 128),Z304⟩,⟨Z1312,(R (R Z5141 u86 86) u103 103),Z1312,Z1312⟩,⟨(R u106 Z2282 106),(R Z5705 u126 126),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3211,(R Z6441 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z564 4),Z4354,(R Z7471 u47 47),(R u4 Z564 4)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5253,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R Z2503 u128 128),Z5827,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3543,(R (R (R Z6710 u64 64) u116 116) u128 128),Z3543,Z3543⟩⟩,⟨⟨(R u1 Z823 1),(R Z4596 u107 107),(R Z7702 u47 47),(R u1 Z823 1)⟩,⟨(R u53 Z1874 53),(R (R (R Z5371 u90 90) u103 103) u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2743 117),Z6030,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3738,Z6925,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4130 u86 86),Z7173,(R u4 Z152 4)⟩,⟨Z1156,(R Z4729 u126 126),Z1156,Z1156⟩,⟨(R u57 Z2095 57),(R Z5501 u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2945 121),Z6278,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4266 u90 90),(R Z7305 u116 116),(R u4 Z352 4)⟩,⟨Z1381,(R (R Z5170 u86 86) u126 126),Z1381,Z1381⟩,⟨Z2344,(R Z5735 u103 103),Z2344,Z2344⟩,⟨Z3325,Z6506,Z3325,Z3325⟩⟩,⟨⟨(R u78 Z634 78),(R Z4478 u107 107),(R Z7510 u116 116),(R u78 Z634 78)⟩,⟨(R u65 Z1692 65),(R Z5284 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z5845 u126 126),Z2585,Z2585⟩,⟨Z3583,(R Z6791 u116 116),Z3583,Z3583⟩⟩,⟨⟨Z917,Z4624,Z7783,Z917⟩,⟨Z1931,(R Z5397 u90 90),Z1931,Z1931⟩,⟨(R u53 Z2762 53),Z6074,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3783,Z6953,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,(R Z7007 u116 116),(R u1 Z14 1)⟩,⟨Z968,Z4658,(R (R Z7836 u64 64) u128 128),Z968⟩,⟨Z1971,(R (R Z5417 u90 90) u126 126),Z1971,Z1971⟩,⟨(R u117 Z2843 117),Z6145,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4177 u86 86),(R (R Z7201 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1195,(R (R Z5081 u86 86) u90 90),Z1195,Z1195⟩,⟨(R u106 Z2182 106),(R Z5677 u107 107),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3015 57),(R Z6340 u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4302 u90 90),(R Z7392 u47 47),(R u65 Z428 65)⟩,⟨(R u96 Z1426 96),(R (R Z5190 u86 86) u126 126),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z5791 u107 107),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3413,(R Z6621 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4509,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u94 (R u78 Z697 78) 94)⟩,⟨Z1782,Z5309,Z1782,Z1782⟩,⟨Z2668,(R Z5868 u126 126),Z2668,Z2668⟩,⟨Z3649,(R (R Z6868 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R (R Z7033 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),Z4689,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2033,(R (R Z5462 u103 103) u126 126),Z2033,Z2033⟩,⟨(R (R Z2910 u116 116) u128 128),Z6198,(R (R Z2910 u116 116) u128 128),(R (R Z2910 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4210 u103 103),Z7260,(R u65 Z218 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5100 u86 86) u126 126),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R Z2214 u47 47),Z5693,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3100 u116 116) u128 128),(R (R Z6398 u64 64) u128 128),(R (R Z3100 u116 116) u128 128),(R (R Z3100 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4334 u107 107),(R (R Z7433 u64 64) u128 128),(R (R Z541 u79 79) u107 107)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5215,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z5814 u107 107) u126 126),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3498,(R (R Z6669 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4542 u103 103),Z7661,(R (R u15 Z731 15) u47 47)⟩,⟨(R u4 Z1833 4),(R Z5356 u90 90),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),Z5986,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3716,Z6906,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3907,Z7112,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R Z4715 u126 126),Z1129,Z1129⟩,⟨Z2070,Z5489,Z2070,Z2070⟩,⟨(R u121 Z2933 121),Z6238,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z330 u103 103),Z4242,(R (R Z7289 u64 64) u128 128),(R Z330 u103 103)⟩,⟨Z1347,(R (R (R Z5146 u86 86) u103 103) u126 126),Z1347,Z1347⟩,⟨(R Z2293 u107 107),(R (R Z5719 u103 103) u107 107),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6458,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4361 u126 126),(R Z7476 u47 47),(R u68 Z580 68)⟩,⟨(R u96 Z1638 96),Z5257,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5832,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3550,(R Z6728 u47 47),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z851 65),(R Z4606 u107 107),(R (R Z7717 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R u53 Z1887 53),(R (R Z5384 u90 90) u107 107),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2748 117),Z6038,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3746,(R (R Z6931 u64 64) u128 128),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4146 u86 86) u103 103),Z7180,(R u4 Z157 4)⟩,⟨Z1163,(R (R Z5057 u86 86) u90 90),Z1163,Z1163⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5505,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2950 57),(R (R Z6290 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4277 u90 90) u107 107),(R (R Z7331 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1388,(R Z5174 u86 86),Z1388,Z1388⟩,⟨Z2348,(R Z5739 u103 103),Z2348,Z2348⟩,⟨Z3339,Z6514,Z3339,Z3339⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z4486,(R Z7520 u116 116),(R u94 (R u78 Z681 78) 94)⟩,⟨Z1712,Z5289,Z1712,Z1712⟩,⟨(R Z2609 u116 116),(R Z5850 u126 126),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3589,Z6802,Z3589,Z3589⟩⟩,⟨⟨Z935,Z4632,(R (R Z7793 u64 64) u128 128),Z935⟩,⟨Z1939,(R (R Z5401 u90 90) u126 126),Z1939,Z1939⟩,⟨(R u117 Z2785 117),Z6086,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3789,(R Z6969 u116 116),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R (R Z7015 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z4670,(R (R (R Z7842 u64 64) u116 116) u128 128),(R u4 Z976 4)⟩,⟨Z1975,Z5447,Z1975,Z1975⟩,⟨Z2872,(R (R Z6165 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4181 u86 86) u126 126),(R (R Z7226 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R Z1208 u32 32),(R (R Z5085 u86 86) u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2186 106),Z5681,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z3036 121),(R (R Z6348 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z440,(R (R Z4306 u90 90) u126 126),Z7399,Z440⟩,⟨(R u96 Z1438 96),(R (R Z5197 u90 90) u103 103),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2450 u79 79) u107 107),(R Z5795 u107 107),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,⟨Z3420,Z6630,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4520 u103 103) u107 107),(R (R Z7587 u64 64) u128 128),(R u15 Z707 15)⟩,⟨Z1790,(R Z5315 u90 90),Z1790,Z1790⟩,⟨Z2677,(R Z5872 u126 126),Z2677,Z2677⟩,⟨Z3675,(R (R Z6877 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3876,Z7038,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,Z4696,Z1023,Z1023⟩,⟨Z2039,(R Z5475 u107 107),Z2039,Z2039⟩,⟨(R u57 Z2917 57),Z6213,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z250 u14 14),Z4222,(R Z7269 u47 47),(R Z250 u14 14)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5130 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2248,Z5697,Z2248,Z2248⟩,⟨(R (R Z3104 u116 116) u128 128),Z6414,(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨(R u4 Z548 4),Z4342,(R Z7442 u116 116),(R u4 Z548 4)⟩,⟨Z1571,Z5219,Z1571,Z1571⟩,⟨Z2485,Z5818,Z2485,Z2485⟩,⟨Z3527,(R Z6681 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4548 u103 103) u126 126),(R (R Z7672 u64 64) u128 128),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1838 4),(R (R Z5361 u90 90) u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),Z6009,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3722,Z6913,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3950,(R Z7142 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,Z4719,Z1135,Z1135⟩,⟨Z2076,Z5493,Z2076,Z2076⟩,⟨(R u121 Z2937 121),Z6249,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4248 u126 126),Z7295,(R u4 Z335 4)⟩,⟨Z1364,(R (R Z5161 u86 86) u107 107),Z1364,Z1364⟩,⟨(R (R Z2318 u47 47) u61 61),(R Z5725 u103 103),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R Z3258 u128 128),Z6470,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4365,(R Z7483 u47 47),(R u68 Z590 68)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5265 u103 103),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5836,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3568,(R Z6761 u47 47),Z3568,Z3568⟩⟩,⟨⟨Z887,(R Z4612 u107 107),(R (R Z7729 u64 64) u128 128),Z887⟩,⟨(R u117 Z1907 117),(R (R Z5389 u90 90) u107 107),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2754 53),Z6049,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3760,Z6938,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4158 u86 86),(R Z7185 u47 47),(R u68 Z161 68)⟩,⟨Z1172,(R Z5066 u86 86),Z1172,Z1172⟩,⟨(R u121 Z2128 121),(R (R Z5654 u103 103) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2974 121),Z6301,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4284 u90 90),(R Z7350 u47 47),(R u68 Z378 68)⟩,⟨Z1392,(R Z5178 u86 86),Z1392,Z1392⟩,⟨Z2362,(R Z5743 u103 103),Z2362,Z2362⟩,⟨Z3353,Z6569,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z685 78),Z4492,Z7540,(R u78 Z685 78)⟩,⟨(R Z1738 u42 42),Z5293,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2623,(R Z5855 u126 126),Z2623,Z2623⟩,⟨Z3595,(R (R Z6817 u64 64) u128 128),Z3595,Z3595⟩⟩,⟨⟨Z942,Z4640,(R (R Z7802 u64 64) u128 128),Z942⟩,⟨Z1945,(R Z5405 u90 90),Z1945,Z1945⟩,⟨(R u53 Z2808 53),(R (R Z6098 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3797,(R Z6979 u47 47),Z3797,Z3797⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,(R (R Z6991 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z954,Z4647,(R (R (R Z7817 u64 64) u116 116) u128 128),Z954⟩,⟨Z1954,(R (R Z5410 u90 90) u126 126),Z1954,Z1954⟩,⟨(R u53 Z2819 53),Z6109,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z166 68),(R Z4167 u86 86),Z7193,(R u68 Z166 68)⟩,⟨Z1178,(R (R Z5071 u86 86) u126 126),Z1178,Z1178⟩,⟨(R u106 Z2173 106),(R Z5660 u103 103),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3002 57),Z6317,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4291 u90 90),(R (R Z7369 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1398,(R Z5183 u86 86),Z1398,Z1398⟩,⟨(R u78 Z2378 78),(R (R Z5748 u103 103) u126 126),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3373,(R (R Z6597 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),Z4501,Z7553,(R u94 (R u78 Z690 78) 94)⟩,⟨(R u106 Z1752 106),(R Z5301 u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2659,Z5861,Z2659,Z2659⟩,⟨Z3633,Z6833,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3858,Z7022,(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z4678,(R (R (R Z7850 u47 47) u64 64) u128 128),(R u4 Z986 4)⟩,⟨(R Z1998 u47 47),Z5453,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2883 u64 64),Z6174,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4187 u86 86),(R (R Z7237 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1218,(R (R Z5093 u86 86) u107 107),Z1218,Z1218⟩,⟨Z2197,Z5686,Z2197,Z2197⟩,⟨Z3072,Z6366,Z3072,Z3072⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4321,(R (R Z7410 u64 64) u128 128),(R u106 (R u78 Z479 78) 106)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5205 u90 90),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2465,(R Z5801 u107 107),Z2465,Z2465⟩,⟨Z3467,(R (R Z6649 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z716 15),(R Z4530 u103 103),(R (R Z7629 u64 64) u128 128),(R u15 Z716 15)⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z5323 u90 90),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2691,Z5966,Z2691,Z2691⟩,⟨Z3684,Z6895,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,Z7070,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1062 117),(R Z4704 u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2047,Z5481,Z2047,Z2047⟩,⟨(R u57 Z2926 57),(R Z6225 u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z281,Z4234,(R (R Z7277 u64 64) u128 128),Z281⟩,⟨Z1308,(R (R Z5136 u86 86) u126 126),Z1308,Z1308⟩,⟨(R u106 Z2279 106),Z5702,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R (R Z3181 u30 30) u61 61) u64 64),Z6426,(R (R (R Z3181 u30 30) u61 61) u64 64),(R (R (R Z3181 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4350,Z7463,(R u4 Z560 4)⟩,⟨(R u96 Z1588 96),Z5250,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2498,Z5824,Z2498,Z2498⟩,⟨Z3539,(R (R Z6698 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u96 Z803 96),(R Z4590 u107 107),(R (R Z7685 u47 47) u116 116),(R u96 Z803 96)⟩,⟨(R u68 Z1859 68),(R (R Z5368 u90 90) u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),(R (R Z6025 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3733,Z6921,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4122 u86 86),(R Z7164 u47 47),(R u4 Z149 4)⟩,⟨Z1153,Z4725,Z1153,Z1153⟩,⟨(R Z2081 u103 103),Z5498,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u121 Z2942 121),Z6270,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4254 u90 90),Z7302,(R u4 Z346 4)⟩,⟨Z1375,(R Z5166 u86 86),Z1375,Z1375⟩,⟨Z2334,(R Z5732 u103 103),Z2334,Z2334⟩,⟨Z3317,(R (R Z6492 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u29 (R u15 Z613 15) 29),(R Z4471 u103 103),Z7494,(R u29 (R u15 Z613 15) 29)⟩,⟨(R u1 Z1672 1),(R Z5281 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2581,Z5842,Z2581,Z2581⟩,⟨Z3577,Z6787,Z3577,Z3577⟩⟩,⟨⟨(R Z914 u90 90),(R Z4618 u107 107),(R Z7779 u47 47),(R Z914 u90 90)⟩,⟨Z1926,(R Z5394 u90 90),Z1926,Z1926⟩,⟨(R u53 Z2759 53),Z6065,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3778,(R (R Z6945 u64 64) u128 128),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3823,Z7004,(R u1 Z11 1)⟩,⟨Z964,Z4652,(R (R (R Z7831 u47 47) u64 64) u128 128),Z964⟩,⟨Z1964,(R Z5414 u90 90),Z1964,Z1964⟩,⟨(R u117 Z2833 117),Z6126,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4174 u86 86),Z7198,(R u68 Z170 68)⟩,⟨Z1182,(R (R (R Z5077 u86 86) u90 90) u103 103),Z1182,Z1182⟩,⟨(R u106 Z2177 106),(R Z5673 u107 107),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3012 57),Z6329,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4298 u90 90),(R Z7385 u47 47),(R u65 Z418 65)⟩,⟨(R Z1419 u32 32),(R Z5187 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u106 Z2385 106),(R (R Z5752 u103 103) u126 126),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3380,Z6606,Z3380,Z3380⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R Z4506 u126 126),(R Z7561 u47 47),(R u94 (R u78 Z694 78) 94)⟩,⟨Z1770,Z5306,Z1770,Z1770⟩,⟨(R Z2663 u116 116),Z5865,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3642,(R (R Z6855 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3862,(R Z7028 u47 47),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z4684,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2003 u47 47),(R Z5459 u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R (R Z2907 u116 116) u128 128),Z6186,(R (R Z2907 u116 116) u128 128),(R (R Z2907 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z212 65),Z4196,(R Z7246 u116 116),(R u65 Z212 65)⟩,⟨Z1235,(R Z5097 u86 86),Z1235,Z1235⟩,⟨Z2209,Z5690,Z2209,Z2209⟩,⟨Z3088,Z6382,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z512 15),(R Z4326 u103 103),Z7430,(R u15 Z512 15)⟩,⟨(R u29 Z1564 29),(R Z5211 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z5811 u107 107),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3473,(R Z6661 u47 47),Z3473,Z3473⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4538 u103 103),(R (R Z7642 u64 64) u128 128),(R (R u15 Z728 15) u47 47)⟩,⟨(R u4 Z1827 4),(R (R Z5352 u90 90) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),Z5978,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,Z6902,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3885,(R Z7079 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1098 u30 30),Z4711,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2056,(R Z5486 u126 126),Z2056,Z2056⟩,⟨(R u121 Z2930 121),Z6233,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z310,Z4239,(R Z7284 u47 47),Z310⟩,⟨(R Z1313 u30 30),(R (R Z5142 u86 86) u103 103),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u106 Z2284 106),Z5706,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6442 u116 116),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4355,(R Z7472 u116 116),(R u4 Z566 4)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5254,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R Z2504 u128 128),Z5828,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3546,Z6716,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),(R Z4598 u107 107),(R (R Z7704 u64 64) u128 128),(R u65 Z840 65)⟩,⟨(R u53 Z1879 53),(R (R Z5372 u90 90) u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2744 117),Z6033,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3739,Z6926,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4131 u86 86),Z7176,(R u4 Z153 4)⟩,⟨Z1158,(R Z4730 u126 126),Z1158,Z1158⟩,⟨(R u57 Z2097 57),Z5502,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2946,(R Z6284 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4269 u90 90) u103 103),(R (R Z7306 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1384,(R Z5171 u86 86),Z1384,Z1384⟩,⟨Z2345,(R (R Z5736 u103 103) u126 126),Z2345,Z2345⟩,⟨Z3331,Z6509,Z3331,Z3331⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4479 u107 107),(R (R Z7511 u64 64) u128 128),(R (R Z651 u79 79) u93 93)⟩,⟨(R u65 Z1698 65),Z5285,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2605,Z5846,Z2605,Z2605⟩,⟨Z3585,(R (R Z6792 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z924,Z4626,(R Z7784 u47 47),Z924⟩,⟨Z1933,(R Z5398 u90 90),Z1933,Z1933⟩,⟨(R u53 Z2763 53),Z6077,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3784,(R Z6957 u116 116),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R (R Z7008 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z969,Z4659,(R Z7837 u47 47),Z969⟩,⟨Z1972,(R Z5443 u103 103),Z1972,Z1972⟩,⟨(R u117 Z2845 117),Z6146,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4178 u86 86),(R Z7212 u47 47),(R u68 Z174 68)⟩,⟨Z1198,(R (R Z5082 u86 86) u90 90),Z1198,Z1198⟩,⟨(R u106 Z2183 106),(R (R Z5678 u107 107) u126 126),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z3026 121),(R Z6341 u116 116),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4303 u90 90),(R (R Z7394 u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R u96 Z1427 96),(R Z5191 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2430,(R Z5792 u107 107),Z2430,Z2430⟩,⟨Z3415,(R Z6622 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4510,(R (R (R Z7566 u64 64) u116 116) u128 128),(R u94 (R u78 Z698 78) 94)⟩,⟨Z1787,(R Z5310 u126 126),Z1787,Z1787⟩,⟨Z2671,(R Z5869 u126 126),Z2671,Z2671⟩,⟨Z3651,(R Z6872 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R (R Z7034 u47 47) u116 116),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),Z4690,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2034,(R Z5463 u103 103),Z2034,Z2034⟩,⟨(R (R Z2911 u116 116) u128 128),Z6201,(R (R Z2911 u116 116) u128 128),(R (R Z2911 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4212 u103 103),(R Z7262 u47 47),(R u65 Z219 65)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5101 u86 86),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨(R Z2215 u47 47),Z5694,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3101 u128 128),Z6402,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z4336 u107 107),Z7439,(R (R Z544 u79 79) u107 107)⟩,⟨(R u29 Z1568 29),Z5216,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2481,(R Z5815 u107 107),Z2481,Z2481⟩,⟨Z3501,(R (R Z6670 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨Z758,(R Z4544 u103 103),(R (R Z7666 u64 64) u128 128),Z758⟩,⟨(R u4 Z1834 4),(R Z5357 u90 90),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z5994,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3718,Z6908,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3910 u90 90),(R (R Z7117 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1130,(R Z4716 u126 126),Z1130,Z1130⟩,⟨Z2071,Z5490,Z2071,Z2071⟩,⟨(R u121 Z2934 121),Z6242,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z4244,(R (R Z7290 u47 47) u116 116),(R (R Z332 u79 79) u103 103)⟩,⟨Z1349,(R (R Z5147 u86 86) u103 103),Z1349,Z1349⟩,⟨Z2295,(R (R Z5721 u103 103) u107 107),Z2295,Z2295⟩,⟨(R (R Z3237 u47 47) u61 61),Z6461,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4362 u126 126),(R (R Z7478 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u96 Z1640 96),(R Z5261 u103 103),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5833 u126 126),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3563,(R (R Z6730 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z864,(R Z4608 u107 107),(R (R Z7722 u64 64) u128 128),Z864⟩,⟨Z1893,(R (R Z5386 u90 90) u107 107),Z1893,Z1893⟩,⟨(R u117 Z2751 117),Z6042,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3756,Z6934,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4148 u86 86) u103 103),Z7182,(R u4 Z158 4)⟩,⟨Z1165,(R Z5058 u86 86),Z1165,Z1165⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5506 u126 126),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2951 57),Z6293,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4278 u90 90) u107 107),Z7334,(R u68 Z367 68)⟩,⟨Z1389,(R Z5175 u86 86),Z1389,Z1389⟩,⟨Z2350,(R Z5740 u103 103),Z2350,Z2350⟩,⟨Z3341,(R Z6525 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z682 78),Z4489,(R (R Z7521 u64 64) u128 128),(R u78 Z682 78)⟩,⟨Z1724,(R Z5290 u126 126),Z1724,Z1724⟩,⟨(R Z2610 u116 116),Z5851,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3591,(R Z6803 u47 47),Z3591,Z3591⟩⟩,⟨⟨Z938,Z4634,(R (R Z7794 u47 47) u116 116),Z938⟩,⟨Z1942,(R Z5402 u90 90),Z1942,Z1942⟩,⟨(R (R Z2805 u86 86) u126 126),(R Z6092 u47 47),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3791,(R (R Z6970 u64 64) u128 128),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,Z7016,(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z4671,(R Z7843 u47 47),(R u4 Z978 4)⟩,⟨Z1976,Z5448,Z1976,Z1976⟩,⟨Z2875,(R (R Z6166 u64 64) u128 128),Z2875,Z2875⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4182 u86 86) u126 126),Z7227,(R u1 Z181 1)⟩,⟨(R u96 Z1213 96),(R (R (R Z5086 u86 86) u90 90) u126 126),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2187 106),Z5682,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z3038 121),Z6350,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4308 u90 90) u126 126),Z7400,(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 Z1439 96),(R (R Z5199 u90 90) u107 107),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z5796 u107 107),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3422,Z6634,Z3422,Z3422⟩⟩,⟨⟨(R u15 Z708 15),(R Z4522 u103 103),(R (R Z7604 u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R Z5316 u90 90) u103 103),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨Z2681,Z5922,Z2681,Z2681⟩,⟨Z3677,(R (R Z6880 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,Z7042,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),Z4698,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2040,(R Z5476 u107 107),Z2040,Z2040⟩,⟨(R u57 Z2918 57),Z6214,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z254 u14 14),Z4224,(R (R Z7271 u64 64) u128 128),(R Z254 u14 14)⟩,⟨Z1290,(R Z5131 u86 86),Z1290,Z1290⟩,⟨Z2249,Z5698,Z2249,Z2249⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6417,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4343,(R (R Z7443 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R u15 Z1572 15),(R Z5220 u126 126),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2487,Z5819,Z2487,Z2487⟩,⟨Z3530,(R Z6682 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4549 u103 103),(R (R Z7677 u64 64) u128 128),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u68 Z1848 68),(R Z5362 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6010,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3725,(R Z6914 u47 47),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3954,(R (R Z7144 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1137,Z4720,Z1137,Z1137⟩,⟨(R Z2077 u103 103),Z5494,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u121 Z2938 121),Z6250,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4249,Z7296,(R u4 Z339 4)⟩,⟨Z1366,(R (R Z5162 u86 86) u107 107),Z1366,Z1366⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z5728 u103 103),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R Z3259 u128 128),Z6474,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4366,(R (R Z7485 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u96 Z1649 96),(R (R Z5266 u103 103) u126 126),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5837 u126 126),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3570,(R (R Z6763 u64 64) u128 128),Z3570,Z3570⟩⟩,⟨⟨Z888,(R (R Z4613 u107 107) u126 126),(R (R Z7730 u47 47) u116 116),Z888⟩,⟨(R u117 Z1914 117),(R Z5390 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),Z6050,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3762,Z6940,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4160 u86 86),(R Z7186 u116 116),(R u68 Z162 68)⟩,⟨Z1174,(R Z5067 u86 86),Z1174,Z1174⟩,⟨(R u106 Z2163 106),(R Z5655 u103 103),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6302,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4286 u90 90),(R (R Z7352 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1393,(R Z5179 u86 86),Z1393,Z1393⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z5744 u103 103),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨Z3355,Z6574,Z3355,Z3355⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),Z4494,Z7542,(R u94 (R u78 Z686 78) 94)⟩,⟨(R u106 Z1743 106),Z5294,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,Z5856,Z2634,Z2634⟩,⟨Z3596,Z6823,Z3596,Z3596⟩⟩,⟨⟨Z944,(R Z4641 u126 126),(R Z7806 u116 116),Z944⟩,⟨Z1947,(R (R Z5406 u90 90) u126 126),Z1947,Z1947⟩,⟨(R u53 Z2809 53),(R (R Z6100 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3799,(R Z6980 u116 116),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3806,Z7001,(R u1 Z8 1)⟩,⟨Z956,Z4648,(R (R Z7822 u64 64) u128 128),Z956⟩,⟨Z1961,(R Z5411 u90 90),Z1961,Z1961⟩,⟨(R u53 Z2820 53),Z6110,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z167 68),(R Z4169 u86 86),Z7194,(R u68 Z167 68)⟩,⟨Z1179,(R Z5072 u86 86),Z1179,Z1179⟩,⟨(R u106 Z2174 106),(R (R Z5661 u103 103) u126 126),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3003 57),Z6318,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4293 u90 90),(R Z7380 u47 47),(R u1 Z396 1)⟩,⟨Z1409,(R Z5184 u86 86),Z1409,Z1409⟩,⟨(R u106 Z2379 106),(R Z5749 u103 103),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3375,(R (R Z6598 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z691 78),Z4502,(R (R Z7556 u64 64) u128 128),(R u78 Z691 78)⟩,⟨(R u106 Z1755 106),Z5302,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2660 u116 116),(R Z5862 u126 126),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3635,(R (R Z6838 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3859,Z7023,(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z4681,(R (R (R Z7851 u64 64) u116 116) u128 128),(R u4 Z987 4)⟩,⟨Z2000,(R Z5456 u103 103),Z2000,Z2000⟩,⟨Z2895,Z6178,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z206 65),(R Z4190 u90 90),Z7242,(R u65 Z206 65)⟩,⟨(R u96 Z1226 96),(R Z5094 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2198,Z5687,Z2198,Z2198⟩,⟨(R Z3073 u64 64),Z6374,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z493,Z4322,(R (R Z7422 u64 64) u128 128),Z493⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R Z5206 u90 90) u126 126),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2467,(R Z5802 u107 107),Z2467,Z2467⟩,⟨Z3470,(R (R Z6650 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u15 Z717 15),(R Z4532 u103 103),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u15 Z717 15)⟩,⟨Z1818,(R Z5324 u90 90),Z1818,Z1818⟩,⟨Z2692,Z5970,Z2692,Z2692⟩,⟨Z3686,(R Z6899 u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,Z7071,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),Z4706,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2052,Z5482,Z2052,Z2052⟩,⟨(R u57 Z2927 57),(R Z6226 u116 116),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z296 15),Z4236,Z7278,(R u15 Z296 15)⟩,⟨(R Z1310 u30 30),(R Z5137 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u106 Z2280 106),(R Z5703 u126 126),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R (R Z3182 u30 30) u61 61) u64 64),Z6430,(R (R (R Z3182 u30 30) u61 61) u64 64),(R (R (R Z3182 u30 30) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4352,(R Z7465 u47 47),(R u4 Z561 4)⟩,⟨Z1597,Z5251,Z1597,Z1597⟩,⟨(R Z2501 u128 128),Z5825,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3540,(R (R (R Z6706 u47 47) u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u96 Z804 96),(R Z4592 u107 107),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u68 Z1862 68),(R (R Z5369 u90 90) u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R (R Z6026 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3735,Z6923,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4126 u86 86) u90 90),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u4 Z150 4)⟩,⟨Z1154,Z4726,Z1154,Z1154⟩,⟨Z2082,Z5499,Z2082,Z2082⟩,⟨(R u121 Z2943 121),Z6273,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4256 u90 90),Z7303,(R u4 Z347 4)⟩,⟨Z1378,(R Z5168 u86 86),Z1378,Z1378⟩,⟨Z2336,(R Z5733 u103 103),Z2336,Z2336⟩,⟨Z3319,Z6498,Z3319,Z3319⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),(R Z4472 u103 103),Z7501,(R u29 (R u15 Z615 15) 29)⟩,⟨Z1680,(R Z5282 u107 107),Z1680,Z1680⟩,⟨Z2582,Z5843,Z2582,Z2582⟩,⟨Z3579,Z6789,Z3579,Z3579⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4620 u107 107),(R (R Z7781 u64 64) u128 128),(R (R Z915 u86 86) u90 90)⟩,⟨Z1928,(R (R Z5395 u90 90) u126 126),Z1928,Z1928⟩,⟨(R u53 Z2760 53),Z6069,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3780,Z6946,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,Z7005,(R u1 Z12 1)⟩,⟨Z966,Z4654,(R (R (R Z7832 u64 64) u116 116) u128 128),Z966⟩,⟨Z1966,(R (R Z5415 u90 90) u126 126),Z1966,Z1966⟩,⟨(R u117 Z2834 117),Z6134,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4175 u86 86),(R Z7199 u47 47),(R u68 Z171 68)⟩,⟨Z1185,(R (R (R Z5079 u86 86) u90 90) u107 107),Z1185,Z1185⟩,⟨(R u106 Z2178 106),(R Z5675 u107 107),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3013 57),Z6330,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4300 u90 90),(R (R Z7387 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1420 u32 32),(R (R Z5188 u86 86) u126 126),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z5789 u107 107),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,⟨Z3382,Z6609,Z3382,Z3382⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4507 u126 126),(R Z7562 u116 116),(R u94 (R u78 Z695 78) 94)⟩,⟨Z1771,Z5307,Z1771,Z1771⟩,⟨Z2665,(R Z5866 u126 126),Z2665,Z2665⟩,⟨Z3645,(R (R Z6862 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R (R Z7030 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z4685 u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,(R Z5460 u103 103),Z2030,Z2030⟩,⟨(R Z2908 u116 116),Z6189,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u65 Z213 65),Z4206,(R (R Z7247 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u57 Z1239 57),(R Z5098 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u47 47),(R Z5691 u126 126),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3094,(R Z6393 u116 116),Z3094,Z3094⟩⟩,⟨⟨Z517,(R Z4328 u103 103),(R Z7431 u47 47),Z517⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5213 u107 107),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z5812 u107 107) u126 126),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3491,(R Z6662 u47 47),Z3491,Z3491⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4540 u103 103),(R Z7657 u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u4 Z1828 4),(R (R Z5354 u90 90) u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z5982,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3692,Z6904,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3886,(R Z7080 u116 116),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1099,(R Z4713 u126 126),Z1099,Z1099⟩,⟨Z2067,Z5487,Z2067,Z2067⟩,⟨(R u121 Z2931 121),Z6234,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z328 u79 79),Z4240,(R (R Z7286 u64 64) u128 128),(R Z328 u79 79)⟩,⟨Z1341,(R (R Z5143 u86 86) u103 103),Z1341,Z1341⟩,⟨Z2285,(R Z5707 u126 126),Z2285,Z2285⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6446 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4356,(R (R Z7473 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z5255,(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R Z2506 u128 128),(R Z5830 u126 126),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3547,Z6719,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),(R Z4600 u107 107),(R Z7715 u47 47),(R u65 Z843 65)⟩,⟨(R u53 Z1883 53),(R (R Z5382 u90 90) u107 107),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2745 117),Z6034,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3741,Z6928,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4142 u86 86),Z7177,(R u4 Z154 4)⟩,⟨Z1160,(R Z4731 u126 126),Z1160,Z1160⟩,⟨(R u57 Z2099 57),Z5503,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2947 57),(R Z6285 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4270 u90 90) u103 103),(R (R Z7319 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1386,(R Z5172 u86 86),Z1386,Z1386⟩,⟨Z2346,(R Z5737 u103 103),Z2346,Z2346⟩,⟨Z3335,Z6510,Z3335,Z3335⟩⟩,⟨⟨(R u78 Z679 78),Z4482,Z7516,(R u78 Z679 78)⟩,⟨(R u65 Z1700 65),Z5286,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2607 u116 116),Z5847,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3586,Z6798,Z3586,Z3586⟩⟩,⟨⟨Z930,Z4628,(R (R Z7786 u64 64) u128 128),Z930⟩,⟨Z1935,(R Z5399 u90 90),Z1935,Z1935⟩,⟨(R u117 Z2780 117),Z6078,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3786,(R (R Z6958 u64 64) u128 128),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z7010,(R u1 Z16 1)⟩,⟨Z970,(R Z4666 u126 126),(R (R Z7839 u64 64) u128 128),Z970⟩,⟨Z1973,(R Z5445 u107 107),Z1973,Z1973⟩,⟨(R u117 Z2847 117),Z6150,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z175,(R Z4179 u86 86),(R (R Z7214 u64 64) u128 128),Z175⟩,⟨(R Z1203 u32 32),(R (R Z5083 u86 86) u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2184 106),(R Z5679 u107 107),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z3027 121),(R Z6342 u116 116),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4304 u90 90),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1429,(R (R Z5192 u86 86) u126 126),Z1429,Z1429⟩,⟨(R (R Z2448 u103 103) u107 107),(R Z5793 u107 107),(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3417,(R (R Z6625 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z700 78),Z4512,(R Z7576 u116 116),(R u78 Z700 78)⟩,⟨Z1788,Z5311,Z1788,Z1788⟩,⟨Z2674,Z5870,Z2674,Z2674⟩,⟨Z3670,(R (R Z6873 u64 64) u128 128),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R (R (R Z7035 u47 47) u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),Z4692,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2035,(R Z5473 u107 107),Z2035,Z2035⟩,⟨(R u57 Z2914 57),Z6206,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z225,(R Z4218 u107 107),(R Z7263 u116 116),Z225⟩,⟨(R u121 Z1276 121),(R (R Z5127 u86 86) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,Z5695,Z2242,Z2242⟩,⟨(R Z3102 u116 116),Z6405,(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4338,Z7440,(R (R Z545 u79 79) u107 107)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5217,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2482,(R (R Z5816 u107 107) u126 126),Z2482,Z2482⟩,⟨Z3503,Z6674,Z3503,Z3503⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4545 u103 103) u126 126),(R Z7670 u47 47),(R u15 Z765 15)⟩,⟨(R u4 Z1836 4),(R Z5359 u90 90),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),Z6002,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3719,Z6909,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3914,Z7123,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1132,Z4717,Z1132,Z1132⟩,⟨Z2072,Z5491,Z2072,Z2072⟩,⟨(R u121 Z2935 121),Z6245,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R Z4245 u126 126),(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R Z333 u79 79) u103 103)⟩,⟨Z1358,(R (R Z5158 u86 86) u107 107),Z1358,Z1358⟩,⟨Z2313,(R (R Z5722 u103 103) u107 107),Z2313,Z2313⟩,⟨Z3256,Z6466,Z3256,Z3256⟩⟩,⟨⟨(R u68 Z587 68),(R Z4363 u126 126),(R Z7480 u47 47),(R u68 Z587 68)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5262 u103 103),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5834,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3564,Z6734,Z3564,Z3564⟩⟩,⟨⟨Z882,(R Z4609 u107 107),(R Z7724 u47 47),Z882⟩,⟨(R u117 Z1903 117),(R (R Z5387 u90 90) u107 107),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z6045,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3758,Z6935,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4154 u86 86) u107 107),Z7183,(R u68 Z159 68)⟩,⟨Z1167,(R (R Z5062 u86 86) u103 103),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5507,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2953 57),Z6294,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4280 u90 90) u107 107),(R Z7340 u47 47),(R u68 Z372 68)⟩,⟨Z1390,(R (R Z5176 u86 86) u126 126),Z1390,Z1390⟩,⟨Z2351,(R (R Z5741 u103 103) u126 126),Z2351,Z2351⟩,⟨Z3351,(R Z6526 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z683 78),Z4490,(R Z7536 u47 47),(R u78 Z683 78)⟩,⟨(R Z1734 u42 42),Z5291,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2611,(R Z5852 u126 126),Z2611,Z2611⟩,⟨Z3593,(R (R Z6805 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨Z940,Z4637,(R (R (R Z7795 u47 47) u64 64) u128 128),Z940⟩,⟨Z1943,(R Z5403 u90 90),Z1943,Z1943⟩,⟨Z2806,(R Z6094 u116 116),Z2806,Z2806⟩,⟨Z3792,Z6971,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,(R Z7019 u47 47),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),Z4672,(R (R Z7845 u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z1984,Z5450,Z1984,Z1984⟩,⟨Z2878,Z6169,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z182 1),(R (R Z4184 u86 86) u126 126),Z7229,(R u1 Z182 1)⟩,⟨Z1215,(R (R Z5087 u86 86) u90 90),Z1215,Z1215⟩,⟨(R u106 Z2188 106),Z5683,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z3040 121),Z6354,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4309 u90 90),Z7406,(R Z464 u42 42)⟩,⟨(R Z1444 u90 90),(R Z5201 u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),(R Z5797 u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,⟨Z3430,Z6638,Z3430,Z3430⟩⟩,⟨⟨(R u15 Z710 15),(R Z4524 u103 103),(R (R Z7617 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R Z1814 u103 103),(R Z5319 u90 90),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2683,Z5954,Z2683,Z2683⟩,⟨Z3680,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3878,(R Z7050 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 (R u29 Z1032 29) 53),Z4700,(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z2042,(R Z5477 u107 107),Z2042,Z2042⟩,⟨(R u57 Z2920 57),Z6218,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z263 78),Z4226,Z7273,(R u78 Z263 78)⟩,⟨Z1302,(R Z5132 u86 86),Z1302,Z1302⟩,⟨(R Z2264 u42 42),Z5699,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6418,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4344,Z7456,(R u4 Z554 4)⟩,⟨(R u15 Z1573 15),Z5221,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2489,Z5820,Z2489,Z2489⟩,⟨Z3531,(R (R Z6685 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4550 u103 103),(R Z7679 u47 47),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u68 Z1851 68),(R (R (R Z5364 u90 90) u103 103) u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2737 117),Z6014,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3727,(R (R Z6916 u64 64) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3963,Z7153,(R u4 Z145 4)⟩,⟨Z1146,(R Z4721 u126 126),Z1146,Z1146⟩,⟨(R Z2078 u103 103),Z5495,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u121 Z2939 121),Z6261,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4250,Z7298,(R u4 Z340 4)⟩,⟨Z1367,(R (R (R Z5163 u86 86) u107 107) u126 126),Z1367,Z1367⟩,⟨(R Z2320 u61 61),(R Z5729 u103 103),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R Z3260 u128 128),(R Z6486 u116 116),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z595,Z4367,(R (R Z7486 u47 47) u116 116),Z595⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5267 u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5838,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3572,Z6779,Z3572,Z3572⟩⟩,⟨⟨Z894,(R (R Z4614 u107 107) u126 126),(R (R (R Z7731 u47 47) u64 64) u128 128),Z894⟩,⟨(R u117 Z1917 117),(R Z5391 u90 90),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),Z6054,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3763,Z6942,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4162 u86 86),(R (R Z7187 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1175,(R Z5068 u86 86),Z1175,Z1175⟩,⟨(R u106 Z2164 106),(R Z5657 u103 103),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6305,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z384,(R Z4288 u90 90),Z7365,Z384⟩,⟨Z1394,(R Z5180 u86 86),Z1394,Z1394⟩,⟨(R (R Z2371 u14 14) u42 42),(R (R Z5745 u103 103) u126 126),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨Z3357,Z6577,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z687 78),Z4496,(R Z7543 u47 47),(R u78 Z687 78)⟩,⟨(R u106 Z1746 106),Z5295,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2635,(R Z5858 u126 126),Z2635,Z2635⟩,⟨Z3613,Z6825,Z3613,Z3613⟩⟩,⟨⟨Z948,(R Z4642 u126 126),(R (R Z7807 u64 64) u128 128),Z948⟩,⟨Z1948,(R Z5407 u90 90),Z1948,Z1948⟩,⟨(R u53 Z2810 53),Z6102,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3800,(R (R Z6981 u64 64) u128 128),Z3800,Z3800⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33001 ok33001)
