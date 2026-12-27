import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s22486 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 139648580960286) (lf 155659) (lf 155659)) (node (lf 11611234467) (lf 1022425978875985968) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 7674692301558441803812) (lf 44535388872717) (lf 44535388872717)) (lf 1712305)) (node (node (lf 5435957261) (lf 125356405981236) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 8190993956846249820172) (lf 99517816152213) (lf 99517816152213)) (lf 1728707) (lf 1040507)) (node (node (lf 14563942553) (lf 1130481581190922252) (lf 14563942553) (lf 14563942553)) (node (lf 12953559227) (lf 6493992582353198022670) (lf 12953559227) (lf 12953559227)) (lf 1794139) (lf 3227927)) (node (node (lf 122606218043535) (lf 1022418280549646358) (lf 122606218043535) (lf 122606218043535)) (node (lf 13356277955) (lf 6789140491931134230550) (lf 13356277955) (lf 13356277955)) (lf 16577781959) (lf 3342681))) (node (node (node (lf 1188989886728962064) (lf 7527136367765052981292) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 103915728511141) (lf 855787289937690684) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 7674692308155511570480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056371)) (node (node (lf 1543675923) (lf 125356808634426) (lf 1543675923) (lf 1543675923)) (node (lf 4228177943) (lf 8117288045344570212364) (lf 4228177943) (lf 4228177943)) (lf 16443285653) (lf 1139548160517701820)) (node (node (lf 981886983952547978) (lf 1022425976460066828) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 4362592287) (lf 7305793436785970806798) (lf 4362592287) (lf 4362592287)) (lf 14832853197) (lf 3440941)) (node (node (lf 1335331) (lf 1130494776672829472) (lf 1335331) (lf 1335331)) (node (lf 1026932878649893058) (lf 7305757412386998288406) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 909411) (lf 3506533))) (node (node (node (lf 13624270987) (lf 1474612) (lf 13624270987) (lf 13624270987)) (node (lf 1369121227708629008) (lf 1022431477373730878) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912858267791) (lf 7674728341350577111096) (lf 114912858267791) (lf 114912858267791)) (lf 16980549813)) (node (node (lf 12147957909) (lf 117661435084876) (lf 12147957909) (lf 12147957909)) (node (lf 864792845361676440) (lf 8191183108030599725068) (lf 864792845361676440) (lf 864792845361676440)) (lf 103367511432038389123694614) (lf 211114689232960)) (node (node (lf 14832607381) (lf 1130504671069667342) (lf 14832607381) (lf 14832607381)) (node (lf 4362592317) (lf 7969714097152671875092) (lf 4362592317) (lf 4362592317)) (lf 140202699612367) (lf 3440955)) (node (node (lf 125906229502117) (lf 1130522264463933472) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 6789194540624220913696) (lf 5436416071) (lf 5436416071)) (lf 1859787) (lf 3391869))) (node (node (node (lf 1215988393138315274) (lf 1884262) (lf 1215988393138315274) (lf 1215988393138315274)) (node (lf 12550840499) (lf 1130522267014070342) (lf 12550840499) (lf 12550840499)) (node (lf 12396576851988690042896) (lf 8191345264005464424508) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17114783975)) (node (node (lf 3825410071) (lf 139652339056726) (lf 3825410071) (lf 3825410071)) (node (lf 9224227824150620029098) (lf 7674512145478718750734) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9076770979996205891734) (lf 3260685)) (node (node (lf 10551960982613777367054) (lf 1022413882368851988) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691421873) (lf 8191201126827155750932) (lf 106115691421873) (lf 106115691421873)) (lf 1892579) (lf 3260743)) (node (node (lf 3825541159) (lf 1130522264732368932) (lf 3825541159) (lf 3825541159)) (node (lf 5302231115) (lf 8117414157129253093408) (lf 5302231115) (lf 5302231115)) (lf 15906480301) (lf 138549069316126)))) (node (node (node (node (lf 1204363) (lf 113261241024556) (lf 1204363) (lf 1204363)) (node (lf 12550758539) (lf 1130524464560963632) (lf 12550758539) (lf 12550758539)) (node (lf 100344827885064449117683724) (lf 6936804525309719674918) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 111830139851395718072385586)) (node (node (lf 9731956877) (lf 8486529193584326639668) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025317) (lf 6789077436038792790028) (lf 134702591025317) (lf 134702591025317)) (lf 14430134419) (lf 2089211)) (node (node (lf 1302667) (lf 1130491476795719692) (lf 1302667) (lf 1302667)) (node (lf 139100906021045) (lf 8191147080333092323342) (lf 139100906021045) (lf 139100906021045)) (lf 12765696389844703002698) (lf 3178785)) (node (node (lf 1318945) (lf 1130507970141470742) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 6936723451720333836310) (lf 14161633475) (lf 14161633475)) (lf 1892581) (lf 3473755))) (node (node (node (lf 1384601) (lf 113261241024556) (lf 1384601) (lf 1384601)) (node (lf 130304812916909) (lf 891816086956720188) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854107422429315212) (lf 7674728336952530599984) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9224480056518695862450)) (node (node (lf 12013723795) (lf 9372080998813587701818) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 8191093036038052151308) (lf 4362543157) (lf 4362543157)) (lf 1098997070428668052) (lf 115457101795695841518534718)) (node (node (lf 1810593) (lf 1022435872064864268) (lf 1810593) (lf 1810593)) (node (lf 8523341855) (lf 6124994653782087483412) (lf 8523341855) (lf 8523341855)) (lf 52232909938767) (lf 3375413)) (node (node (lf 12013838499) (lf 1130504672277626912) (lf 12013838499) (lf 12013838499)) (node (lf 12027664488512367419458) (lf 8191201127926667378710) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 811051) (lf 3285391))) (node (node (node (lf 1206988890464952330) (lf 1572928) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 106114751766697) (lf 1022439173955239998) (lf 106114751766697) (lf 106114751766697)) (node (lf 113813078204559) (lf 8191291218610912624696) (lf 113813078204559) (lf 113813078204559)) (lf 8523817079)) (node (node (lf 1237015) (lf 139651667968076) (lf 1237015) (lf 1237015)) (node (lf 1116998273120665752) (lf 8117423153333391573004) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 135804653084887) (lf 3260675)) (node (node (lf 18144022421519) (lf 1022424877082640398) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362592289) (lf 8117306064141126238228) (lf 4362592289) (lf 4362592289)) (lf 140202699514015) (lf 3244349)) (node (node (lf 1026919682631049378) (lf 1130525562998865952) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5973352521) (lf 8117360113933724549152) (lf 5973352521) (lf 5973352521)) (lf 9224444023323630321834) (lf 3539325))) (node (node (node (lf 86871083442314) (lf 7084387492795500675124) (lf 86871083442314) (lf 86871083442314)) (node (lf 12550824083) (lf 1022435876628267088) (lf 12550824083) (lf 12550824083)) (node (lf 14027448525) (lf 8117540274411494113342) (lf 14027448525) (lf 14027448525)) (lf 2039929)) (node (node (lf 5972893717) (lf 9372081016405773746266) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504365) (lf 6936651389728249266190) (lf 33539064504365) (lf 33539064504365)) (lf 1549304248486510664) (lf 3211535)) (node (node (lf 14966595743) (lf 1022424877485293588) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 8191210134026410508308) (lf 106115691323553) (lf 106115691323553)) (lf 13134604257418382426180) (lf 3440975)) (node (node (lf 11342766245) (lf 1130507971215212582) (lf 11342766245) (lf 11342766245)) (node (lf 13893214411) (lf 8191210140623480274976) (lf 13893214411) (lf 13893214411)) (lf 1958119) (lf 112160789856286)))) (node (node (node (node (lf 1597587) (lf 6862999537914772619308) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 1022420481854636088) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 7969840207837843128358) (lf 112713566560397) (lf 112713566560397)) (lf 2007251)) (node (node (lf 10805715085) (lf 105565599039546) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424759956) (lf 7305586270103599759372) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14832787605) (lf 8389566525)) (node (node (lf 1794195) (lf 1130500272888872972) (lf 1794195) (lf 1794195)) (node (lf 12953559213) (lf 7969822180245194080270) (lf 12953559213) (lf 12953559213)) (lf 14967070923) (lf 3293473)) (node (node (lf 1297071879269629976) (lf 1130517865746268182) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1459208065542299714) (lf 6936804516513626652694) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 2040037) (lf 3244381))) (node (node (node (lf 1138699) (lf 126455380754476) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 972880880249536572) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 7010609525898806263864) (lf 44535523106831) (lf 44535523106831)) (lf 8121131061)) (node (node (lf 1220629) (lf 117660629778496) (lf 1220629) (lf 1220629)) (node (lf 94300641436780481642561560) (lf 8117360102938608271372) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 52232775721043) (lf 1148555360443547838)) (node (node (lf 1548429) (lf 1022398488803180558) (lf 1548429) (lf 1548429)) (node (lf 140200551866527) (lf 7305586274501646270484) (lf 140200551866527) (lf 140200551866527)) (lf 52232909873183) (lf 3424567)) (node (node (lf 1351717) (lf 1130507970812559392) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 8191210135125922136086) (lf 118211393151171) (lf 118211393151171)) (lf 1941731) (lf 3506547))) (node (node (node (lf 11610988683) (lf 125358150811726) (lf 11610988683) (lf 11610988683)) (node (lf 11879686289) (lf 1022431477776384068) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 8117423179721670639676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523800663)) (node (node (lf 86871620378770) (lf 119860592590926) (lf 86871620378770) (lf 86871620378770)) (node (lf 11585104751533025091634) (lf 8117450174931155845132) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 135804250415255) (lf 3178761)) (node (node (lf 52229017165839) (lf 1130522263255973902) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221944865) (lf 7010591491709087449108) (lf 35738221944865) (lf 35738221944865)) (lf 1144036915530023070) (lf 3178821)) (node (node (lf 11275657378) (lf 846766896543399972) (lf 11275657378) (lf 11275657378)) (node (lf 1646791) (lf 7231952427191074488352) (lf 1646791) (lf 1646791)) (lf 8389501005) (lf 3473791))) (node (node (node (lf 113260302033034) (lf 7527136372163099492404) (lf 113260302033034) (lf 113260302033034)) (node (lf 33538930286629) (lf 1130525566756962392) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027432137) (lf 8191291225207982391364) (lf 14027432137) (lf 14027432137)) (lf 16712130777)) (node (node (lf 10268893333) (lf 138553901154406) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311925) (lf 8191029986742780477454) (lf 68723839311925) (lf 68723839311925)) (lf 12691900403601495359512) (lf 3178773)) (node (node (lf 122606352326799) (lf 1130517865612050452) (lf 122606352326799) (lf 122606352326799)) (node (lf 7121298999747529801888) (lf 6936696430122569564182) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16443547813) (lf 3260753)) (node (node (lf 11879653541) (lf 1022438072832983078) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 8191291205416773091360) (lf 13893198019) (lf 13893198019)) (lf 16040911055) (lf 9371873817837565493278)))) (node (node (node (node (lf 335889) (lf 9371756731943835041836) (lf 335889) (lf 335889)) (node (lf 97318390292645) (lf 1130517868027969592) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 6936804530807277813808) (lf 121510062301325) (lf 121510062301325)) (lf 2023635)) (node (node (lf 14027071633) (lf 9150512904345811009594) (lf 14027071633) (lf 14027071633)) (node (lf 4228325415) (lf 6789122472035066576908) (lf 4228325415) (lf 4228325415)) (lf 16443449541) (lf 114852565098911132447113276)) (node (node (lf 12550660243) (lf 1022420478901846028) (lf 12550660243) (lf 12550660243)) (node (lf 9298023808194401697964) (lf 8191201123528620867598) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 191321265094732) (lf 3260709)) (node (node (lf 12953329823) (lf 1130525562327777302) (lf 12953329823) (lf 12953329823)) (node (lf 15369543875) (lf 8117396137233185439766) (lf 15369543875) (lf 15369543875)) (lf 2039977) (lf 3514795))) (node (node (node (lf 11476770955) (lf 9372080991117006307372) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 999902478013808700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300615) (lf 8117414170323392626744) (lf 114912858300615) (lf 114912858300615)) (lf 16980582645)) (node (node (lf 151736094466066) (lf 136352327729216) (lf 151736094466066) (lf 151736094466066)) (node (lf 136901614280873) (lf 7231952416195958210572) (lf 136901614280873) (lf 136901614280873)) (lf 48934106488855) (lf 8523849793)) (node (node (lf 12684894357) (lf 1022407284896333838) (lf 12684894357) (lf 12684894357)) (node (lf 1144019871287689374) (lf 6051252713483388846100) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 69825364418591) (lf 3309881)) (node (node (lf 10773348927599102173218) (lf 1130512368859136032) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1035945575865450695) (lf 8191291199919214952470) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 1958115) (lf 3449251))) (node (node (node (lf 13758505101) (lf 1785946) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 1022438074846249028) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 7969930291925018607676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 974935)) (node (node (lf 117658348609682) (lf 119861129461846) (lf 117658348609682) (lf 117658348609682)) (node (lf 12819341499) (lf 8191345237617185357836) (lf 12819341499) (lf 12819341499)) (lf 135804653068439) (lf 3293449)) (node (node (lf 52231030431767) (lf 1022405086275698708) (lf 52231030431767) (lf 52231030431767)) (node (lf 4362543153) (lf 7010609506107596963860) (lf 4362543153) (lf 4362543153)) (lf 843875) (lf 3342661)) (node (node (lf 15436406946) (lf 1022425978070679588) (lf 15436406946) (lf 15436406946)) (node (lf 14564335817) (lf 8117396142730743578656) (lf 14564335817) (lf 14564335817)) (lf 1941709) (lf 6641602572536254922782))) (node (node (node (lf 3288473615) (lf 112162266251316) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 6493893502061884063756) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107619411) (lf 8191345275000580702288) (lf 6107619411) (lf 6107619411)) (lf 16711884985)) (node (node (lf 10805780629) (lf 139654889193596) (lf 10805780629) (lf 10805780629)) (node (lf 11658900736126696767540) (lf 7010483402019495477262) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 136903762043033) (lf 3293461)) (node (node (lf 14966579351) (lf 1130491477466808342) (lf 14966579351) (lf 14966579351)) (node (lf 869299194036617376) (lf 7674566193072293806102) (lf 869299194036617376) (lf 869299194036617376)) (lf 13208400242012121219142) (lf 3178841)) (node (node (lf 1450153) (lf 1022420481317765168) (lf 1450153) (lf 1450153)) (node (lf 14698504331) (lf 7010591500505180471332) (lf 14698504331) (lf 14698504331)) (lf 16040730801) (lf 119857371365406))))) (node (node (node (node (node (lf 286731) (lf 98967589650476) (lf 286731) (lf 286731)) (node (lf 12550774955) (lf 1022435874480783408) (lf 12550774955) (lf 12550774955)) (node (lf 51132727140365) (lf 7969840206738331500580) (lf 51132727140365) (lf 51132727140365)) (lf 130857723101360)) (node (node (lf 3288604689) (lf 126455917625396) (lf 3288604689) (lf 3288604689)) (node (lf 103916265447573) (lf 6789068428839538032652) (lf 103916265447573) (lf 103916265447573)) (lf 1728659) (lf 1007707)) (node (node (lf 14564139161) (lf 1022398488668962828) (lf 14564139161) (lf 14564139161)) (node (lf 139101174472891) (lf 6936714440123032567822) (lf 139101174472891) (lf 139101174472891)) (lf 104576584825608357357961290) (lf 3326231)) (node (node (lf 122608365592727) (lf 846759199962005526) (lf 122608365592727) (lf 122608365592727)) (node (lf 13624713411) (lf 6936714444521079078934) (lf 13624713411) (lf 13624713411)) (lf 16577781927) (lf 3359067))) (node (node (node (lf 1253521) (lf 105564659515436) (lf 1253521) (lf 1253521)) (node (lf 97318390243469) (lf 1130507972691607612) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 8117414165925346115632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1859795)) (node (node (lf 10134659219) (lf 126456320278586) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544570687510) (lf 8191075021639542636556) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 1098999269854691524) (lf 9335178535360133824700)) (node (node (lf 1319061) (lf 1130512367516958732) (lf 1319061) (lf 1319061)) (node (lf 4228341791) (lf 8191345238716696985614) (lf 4228341791) (lf 4228341791)) (lf 1810637) (lf 3211569)) (node (node (lf 2617548835) (lf 1022413883174158368) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 7674692293861860409366) (lf 1630279) (lf 1630279)) (lf 909387) (lf 3424615))) (node (node (node (lf 1400971) (lf 1523770) (lf 1400971) (lf 1400971)) (node (lf 1369129474381414416) (lf 1130517868430622782) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 131406606508239) (lf 8117450199120411656248) (lf 131406606508239) (lf 131406606508239)) (lf 2007269)) (node (node (lf 1253525) (lf 8412697194487219961932) (lf 1253525) (lf 1253525)) (node (lf 1116998273120764072) (lf 7674692288364302270476) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 122610110882003) (lf 3162371)) (node (node (lf 14832607373) (lf 846754801915494414) (lf 14832607373) (lf 14832607373)) (node (lf 4362592313) (lf 8191075026037589147668) (lf 4362592313) (lf 4362592313)) (lf 140202699612319) (lf 3473723)) (node (node (lf 810742502202319010) (lf 1022438072430329888) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5973286983) (lf 6936768493214165762080) (lf 5973286983) (lf 5973286983)) (lf 1859755) (lf 3416479))) (node (node (node (lf 9961593097067841052682) (lf 2031736) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12148170915) (lf 1022438074980466758) (lf 12148170915) (lf 12148170915)) (node (lf 1513254010252525584) (lf 8191237178713918963774) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 17114783959)) (node (node (lf 5972893719) (lf 125358956118106) (lf 5972893719) (lf 5972893719)) (node (lf 1548349) (lf 5903633721598635327502) (lf 1548349) (lf 1548349)) (lf 9076798002144061472918) (lf 3293453)) (node (node (lf 10805829783) (lf 1022418280415428628) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421857) (lf 7305766418486741418004) (lf 106115691421857) (lf 106115691421857)) (lf 1859779) (lf 3342663)) (node (node (lf 3288670245) (lf 1022439172210409508) (lf 3288670245) (lf 3288670245)) (node (lf 6107537483) (lf 8191201133424225517600) (lf 6107537483) (lf 6107537483)) (lf 8523735143) (lf 98966650126366)))) (node (node (node (node (lf 1335435) (lf 119858310889516) (lf 1335435) (lf 1335435)) (node (lf 837764100167843978) (lf 1022439173015715888) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912724082885) (lf 7010591501604692099110) (lf 114912724082885) (lf 114912724082885)) (lf 2023669)) (node (node (lf 10805715087) (lf 9372080995515052818484) (lf 10805715087) (lf 10805715087)) (node (lf 103915996881045) (lf 6936651388628737638412) (lf 103915996881045) (lf 103915996881045)) (lf 14698569923) (lf 2056411)) (node (node (lf 1532063) (lf 1022407284762116108) (lf 1532063) (lf 1532063)) (node (lf 12685107373) (lf 6936804512115580141582) (lf 12685107373) (lf 12685107373)) (lf 14967087323) (lf 3211553)) (node (node (lf 35736342749209) (lf 1022424877619511318) (lf 35736342749209) (lf 35736342749209)) (node (lf 8338874188302428700867) (lf 8117315072439892623382) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2040039) (lf 3490139))) (node (node (node (lf 1646745) (lf 117659287601196) (lf 1646745) (lf 1646745)) (node (lf 130304007577741) (lf 1022425979681292348) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 8117450194722365145136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007157)) (node (node (lf 14161207443) (lf 112163071557696) (lf 14161207443) (lf 14161207443)) (node (lf 8120639541) (lf 6936768482219049484300) (lf 8120639541) (lf 8120639541)) (lf 1098999269451923604) (lf 140204310257855)) (node (node (lf 1220749) (lf 1130522263121756172) (lf 1220749) (lf 1220749)) (node (lf 106115691405471) (lf 6789077440436839301140) (lf 106115691405471) (lf 106115691405471)) (lf 69825364451415) (lf 3424565)) (node (node (lf 11476983971) (lf 846764697520144416) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347394) (lf 7674701301061115166742) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 614443) (lf 3482023))) (node (node (node (lf 1207006482650996746) (lf 139650862661696) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 11879686313) (lf 1130525565012131902) (lf 11879686313) (lf 11879686313)) (node (lf 122609439662223) (lf 8191345261806441168952) (lf 122609439662223) (lf 122609439662223)) (lf 8121147479)) (node (node (lf 5838725143) (lf 8043744299713359953998) (lf 5838725143) (lf 5838725143)) (node (lf 9150449853405299277976) (lf 8191210129628363997196) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 122610110881943) (lf 3416479)) (node (node (lf 34636831121431) (lf 1130511268139532302) (lf 34636831121431) (lf 34636831121431)) (node (lf 35738222010417) (lf 6789149498030877360148) (lf 35738222010417) (lf 35738222010417)) (lf 1144036915530088654) (lf 3309885)) (node (node (lf 1026919682631073957) (lf 1022408385884373028) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13490512069) (lf 8191147090228696973344) (lf 13490512069) (lf 13490512069)) (lf 8389501029) (lf 3383707))) (node (node (node (lf 927828394321764490) (lf 7600896326860307644468) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 837768498751226002) (lf 1130522267685158992) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 114912858316945) (lf 8191327250706466537534) (lf 114912858316945) (lf 114912858316945)) (lf 66528305946681)) (node (node (lf 3825475609) (lf 126459138850916) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 7010438366023221690382) (lf 68723570860085) (lf 68723570860085)) (lf 1549287205854838808) (lf 3244303)) (node (node (lf 88521357582479) (lf 1022425976996937748) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557171377) (lf 8191345242015231868948) (lf 106115557171377) (lf 106115557171377)) (lf 13134604257418382426148) (lf 3178833)) (node (node (lf 11879653543) (lf 1022424878693253158) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 7674728328156437577760) (lf 13758980291) (lf 13758980291)) (lf 2089199) (lf 7896134291938117009438)))) (node (node (node (node (lf 1597603) (lf 7084360466799689891884) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 1130507972423172152) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510062301381) (lf 7969849215037097885734) (lf 121510062301381) (lf 121510062301381)) (lf 2007219)) (node (node (lf 11879456909) (lf 8486367067296275890234) (lf 11879456909) (lf 11879456909)) (node (lf 9002839869819446395028) (lf 7674521151578461880332) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14161584277) (lf 8389501021)) (node (node (lf 1532043) (lf 1022418279878557708) (lf 1532043) (lf 1532043)) (node (lf 16980123837) (lf 8191183109130111352846) (lf 16980123837) (lf 16980123837)) (lf 9224371956933029675210) (lf 3326241)) (node (node (lf 1297071879269629968) (lf 1022435872735952918) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1459221259681833026) (lf 7010591492808599076886) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 1876169) (lf 3277149))) (node (node (node (lf 1006739467) (lf 138550008840236) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486564) (lf 1022435875286089788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232238784527) (lf 7305757431078695960632) (lf 52232238784527) (lf 52232238784527)) (lf 8389566565)) (node (node (lf 1243022086067363858) (lf 119859653066816) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 106115288703145) (lf 8191147079233580695564) (lf 106115288703145) (lf 106115288703145)) (lf 52232775721031) (lf 1148555359906676926)) (node (node (lf 1810573) (lf 1130484879860072462) (lf 1810573) (lf 1810573)) (node (lf 105565935583390) (lf 7674521155976508391444) (lf 105565935583390) (lf 105565935583390)) (lf 69825364451359) (lf 3522871)) (node (node (lf 55528894341157) (lf 1022424878290599968) (lf 55528894341157) (lf 55528894341157)) (node (lf 963883583378350274) (lf 7305793441184017317910) (lf 963883583378350274) (lf 963883583378350274)) (lf 2056429) (lf 3539315))) (node (node (node (lf 13758472331) (lf 119861129461846) (lf 13758472331) (lf 13758472331)) (node (lf 12953460905) (lf 1130517868833275972) (lf 12953460905) (lf 12953460905)) (node (lf 8781587041621250719886) (lf 8191210156016643063868) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1040503)) (node (node (lf 963857191877664914) (lf 9371927887421373104206) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11585104751533025091626) (lf 8191237151226128269324) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 122609976631495) (lf 3211529)) (node (node (lf 52231030448159) (lf 1130524462279262222) (lf 52231030448159) (lf 52231030448159)) (node (lf 4362575921) (lf 7674674278363839266836) (lf 4362575921) (lf 4362575921)) (lf 1144036915261587614) (lf 3195205)) (node (node (lf 126455112851618) (lf 1022420480512458788) (lf 126455112851618) (lf 126455112851618)) (node (lf 14027399365) (lf 7305739403486046912544) (lf 14027399365) (lf 14027399365)) (lf 8389500973) (lf 3506559))) (node (node (node (lf 1187857) (lf 105565196386356) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 999920070199853148) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027432081) (lf 8191345268403510935620) (lf 14027432081) (lf 14027432081)) (lf 16712130745)) (node (node (lf 10805780631) (lf 139653412798566) (lf 10805780631) (lf 10805780631)) (node (lf 68723839311917) (lf 6493974567954688507918) (lf 68723839311917) (lf 68723839311917)) (lf 1549304248486395928) (lf 3195157)) (node (node (lf 122608365609119) (lf 1130522263658627092) (lf 122608365609119) (lf 122608365609119)) (node (lf 869299194305118384) (lf 7010483406417541988374) (lf 869299194305118384) (lf 869299194305118384)) (lf 15369543845) (lf 3342673)) (node (node (lf 12416524453) (lf 1022439172344627238) (lf 12416524453) (lf 12416524453)) (node (lf 14698537163) (lf 8191345248612301635616) (lf 14698537163) (lf 14698537163)) (lf 17114718415) (lf 8043744273325080887326)))) (node (node (node (node (lf 598033) (lf 7084387488397454164012) (lf 598033) (lf 598033)) (node (lf 103915728511147) (lf 1022438074040942648) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323533) (lf 8117396151526836600880) (lf 130306155323533) (lf 130306155323533)) (lf 2023603)) (node (node (lf 14027202705) (lf 117660227125306) (lf 14027202705) (lf 14027202705)) (node (lf 4228325399) (lf 7010483400919983849484) (lf 4228325399) (lf 4228325399)) (lf 14564237461) (lf 1139548161054703836)) (node (node (lf 12550660235) (lf 1130507969470382092) (lf 12550660235) (lf 12550660235)) (node (lf 1564735) (lf 7674701296663068655630) (lf 1564735) (lf 1564735)) (lf 191323345494092) (lf 3309861)) (node (node (lf 12953329817) (lf 1022407286104293408) (lf 12953329817) (lf 12953329817)) (node (lf 13758963909) (lf 8191183113528157863958) (lf 13758963909) (lf 13758963909)) (lf 1117019166727536808) (lf 3375461))) (node (node (node (lf 13624254603) (lf 102266661453876) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 1022439173821022268) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609573945547) (lf 8191201146618365050936) (lf 122609573945547) (lf 122609573945547)) (lf 2040053)) (node (node (lf 151736094490645) (lf 138551351017536) (lf 151736094490645) (lf 151736094490645)) (node (lf 136901614280857) (lf 7674674273965792755724) (lf 136901614280857) (lf 136901614280857)) (lf 52232641470487) (lf 8523817025)) (node (node (lf 12684894349) (lf 1130493675953225742) (lf 12684894349) (lf 12684894349)) (node (lf 139650863194270) (lf 6789122476433113088020) (lf 139650863194270) (lf 139650863194270)) (lf 69825364353055) (lf 3326265)) (node (node (lf 99517413499043) (lf 1022431475360464928) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035945575865442498) (lf 8191345243114743496726) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 2056431) (lf 3187075))) (node (node (node (lf 13758734477) (lf 125358956118106) (lf 13758734477) (lf 13758734477)) (node (lf 434227) (lf 1022439174357893188) (lf 434227) (lf 434227)) (node (lf 1712209) (lf 8191291220809935880252) (lf 1712209) (lf 1712209)) (lf 17114800375)) (node (node (lf 1253401) (lf 9371927891819419615318) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 5534689832924518449166) (lf 105015911276715) (lf 105015911276715)) (lf 9076798002144061571270) (lf 3326217)) (node (node (lf 52231030431759) (lf 1130491477332590612) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362543137) (lf 7674692292762348781588) (lf 4362543137) (lf 4362543137)) (lf 811075) (lf 3162439)) (node (node (lf 1384489) (lf 1130512369127571492) (lf 1384489) (lf 1384489)) (node (lf 1712329) (lf 8191183119025716002848) (lf 1712329) (lf 1712329)) (lf 1941677) (lf 94568603549726))) (node (node (node (lf 5435957263) (lf 113261777895476) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 6936615359831718608908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6107586627) (lf 8191345279398627213400) (lf 6107586627) (lf 6107586627)) (lf 1121531563521802424)) (node (node (lf 12416393365) (lf 9150621013826612281444) (lf 12416393365) (lf 12416393365)) (node (lf 11658900734477227950124) (lf 7674566188674247294990) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 16711885001) (lf 3326229)) (node (node (lf 12819095695) (lf 1022407285433204758) (lf 12819095695) (lf 12819095695)) (node (lf 869298094524989600) (lf 7969714098252183502870) (lf 869298094524989600) (lf 869298094524989600)) (lf 13208400242012121219110) (lf 3211609)) (node (node (lf 1515689) (lf 1130506872374657072) (lf 1515689) (lf 1515689)) (node (lf 8043708269824413548682) (lf 7674674287159932289060) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1941713) (lf 9371927861033094037534))))) (node (node (node (node (node (lf 286739) (lf 102266124582956) (lf 286739) (lf 286739)) (node (lf 11611234443) (lf 1130522265537675312) (lf 11611234443) (lf 11611234443)) (node (lf 51132458639373) (lf 8117414159328276348964) (lf 51132458639373) (lf 51132458639373)) (lf 958547)) (node (node (lf 5436088337) (lf 138550545711156) (lf 5436088337) (lf 5436088337)) (node (lf 134702859493557) (lf 6936642381429482881036) (lf 134702859493557) (lf 134702859493557)) (lf 14698602707) (lf 1007675)) (node (node (lf 7969822190145161576596) (lf 1022399588180606988) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916399665325) (lf 6936768483318561112078) (lf 103916399665325) (lf 103916399665325)) (lf 12765696389844770185298) (lf 3490079)) (node (node (lf 122608365592719) (lf 1022420479572934678) (lf 122608365592719) (lf 122608365592719)) (node (lf 13624729795) (lf 7010501420816051503126) (lf 13624729795) (lf 13624729795)) (lf 15503777959) (lf 3391835))) (node (node (node (lf 1384593) (lf 8412580083304722071596) (lf 1384593) (lf 1384593)) (node (lf 130304007577765) (lf 882808887701962812) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707800064226900869260) (lf 8191201142220318539824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1859763)) (node (node (lf 1220755) (lf 138550948364346) (lf 1220755) (lf 1220755)) (node (lf 11437512784544167936022) (lf 6936714439023520940044) (lf 11437512784544167936022) (lf 11437512784544167936022)) (lf 990910679371776148) (lf 2089087)) (node (node (lf 1319053) (lf 1022431474018287628) (lf 1319053) (lf 1319053)) (node (lf 8523341883) (lf 5903633724897170210836) (lf 8523341883) (lf 8523341883)) (lf 2072797) (lf 3260721)) (node (node (lf 11208532131) (lf 1130500274231050272) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 7969840199041750106134) (lf 56630151028807) (lf 56630151028807)) (lf 909355) (lf 3457383))) (node (node (node (lf 1663115) (lf 138550948364346) (lf 1663115) (lf 1663115)) (node (lf 1369129474381381648) (lf 1130522266477199422) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 122609573945487) (lf 8191246182614638837816) (lf 122609573945487) (lf 122609573945487)) (lf 16443547829)) (node (node (lf 12147957909) (lf 125358016593996) (lf 12147957909) (lf 12147957909)) (node (lf 1116998273120764056) (lf 7969840193544191967244) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 119311441748167) (lf 3195139)) (node (node (lf 990895282853150860) (lf 1022420479036063758) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 35738356162593) (lf 7010501419716539875348) (lf 35738356162593) (lf 35738356162593)) (lf 140202699579599) (lf 3506491)) (node (node (lf 1026915284316102818) (lf 1130524463487221792) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5436416069) (lf 7010555469509138186272) (lf 5436416069) (lf 5436416069)) (lf 2056363) (lf 3441021))) (node (node (node (lf 1216014781417381898) (lf 2064508) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 12148170899) (lf 1130524466037358662) (lf 12148170899) (lf 12148170899)) (node (lf 1513254010252492816) (lf 8191246185913173721150) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 16577781975)) (node (node (lf 2214797333) (lf 138553095848026) (lf 2214797333) (lf 2214797333)) (node (lf 35738222026805) (lf 6493929531958414721038) (lf 35738222026805) (lf 35738222026805)) (lf 9076798001593970114710) (lf 3326221)) (node (node (lf 10805829775) (lf 846758100450377748) (lf 10805829775) (lf 10805829775)) (node (lf 106115691389105) (lf 7969849205141493235732) (lf 106115691389105) (lf 106115691389105)) (lf 1859747) (lf 3440973)) (node (node (lf 3825541157) (lf 1022413883576811558) (lf 3825541157) (lf 3825541157)) (node (lf 5167996939) (lf 7674701306558673305632) (lf 5167996939) (lf 5167996939)) (lf 7449927759) (lf 102265185058846)))) (node (node (node (node (lf 1597579) (lf 1409068) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 1130525564072607792) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 8117396146029278461990) (lf 121510062301387) (lf 121510062301387)) (lf 2056437)) (node (node (lf 11879456911) (lf 7527136375461634375738) (lf 11879456911) (lf 11879456911)) (node (lf 6936804533563976614036) (lf 7010438364923710062604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14832836819) (lf 2056379)) (node (node (lf 1794207) (lf 1022408384273760268) (lf 1794207) (lf 1794207)) (node (lf 106115557138605) (lf 7010591488410552565774) (lf 106115557138605) (lf 106115557138605)) (lf 14832853195) (lf 3244321)) (node (node (lf 10625612834976808763408) (lf 1022425977131155478) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1613893) (lf 6936768487716607623190) (lf 1613893) (lf 1613893)) (lf 1892553) (lf 3539291))) (node (node (node (lf 1646761) (lf 119858310889516) (lf 1646761) (lf 1646761)) (node (lf 103915460010125) (lf 936852083230507068) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 8117504237917893689392) (lf 1695823) (lf 1695823)) (lf 8389599349)) (node (node (lf 1466515) (lf 8412634137495366893632) (lf 1466515) (lf 1466515)) (node (lf 8120705081) (lf 7231916387398939181068) (lf 8120705081) (lf 8120705081)) (lf 1098999269854576788) (lf 1148555360443678942)) (node (node (lf 1548437) (lf 1022439170599796748) (lf 1548437) (lf 1548437)) (node (lf 140200686117051) (lf 6936651393026784149524) (lf 140200686117051) (lf 140200686117051)) (lf 52232909938719) (lf 3473717)) (node (node (lf 12013887651) (lf 1022420480244023328) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504451858498) (lf 7969849206241004863510) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 109412288176133264657432618) (lf 3391859))) (node (node (node (lf 1207006484530044938) (lf 1671244) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 106114751766673) (lf 1022425980218163268) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405532684431) (lf 7674701321951836094524) (lf 131405532684431) (lf 131405532684431)) (lf 991351)) (node (node (lf 10256777031044749778962) (lf 117661569302606) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1531963) (lf 7305793435686459179020) (lf 1531963) (lf 1531963)) (lf 135804250415303) (lf 3514795)) (node (node (lf 52229017165847) (lf 1022431474152505358) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738222010401) (lf 7010510426915794632724) (lf 35738222010401) (lf 35738222010401)) (lf 1004422578034032798) (lf 3350935)) (node (node (lf 1368103) (lf 1022413883442593828) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 6936804522011184791584) (lf 14027399367) (lf 14027399367)) (lf 7315693645) (lf 3408255))) (node (node (node (lf 113259362508938) (lf 102266661453876) (lf 113259362508938) (lf 113259362508938)) (node (lf 1482805) (lf 1130525566220091472) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 8191345265104976052286) (lf 14027448521) (lf 14027448521)) (lf 8120901689)) (node (node (lf 5972959257) (lf 138553766936676) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860077) (lf 7674521152677973508110) (lf 68723570860077) (lf 68723570860077)) (lf 1549304248486510616) (lf 3293455)) (node (node (lf 105014166282391) (lf 1130512368053829652) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115557105825) (lf 6493974572352735019030) (lf 106115557105825) (lf 106115557105825)) (lf 107598678076771388835266596) (lf 3211601)) (node (node (lf 12416524455) (lf 1022431475763118118) (lf 12416524455) (lf 12416524455)) (node (lf 14698520779) (lf 8117450185926272122912) (lf 14698520779) (lf 14698520779)) (lf 1958095) (lf 8043708244528061857822)))) (node (node (node (node (lf 106663500726410) (lf 98967589650476) (lf 106663500726410) (lf 106663500726410)) (node (lf 33538124849165) (lf 1022424879901212728) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 8117423167627042734118) (lf 130306155323589) (lf 130306155323589)) (lf 2056439)) (node (node (lf 14026940557) (lf 112162668904506) (lf 14026940557) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 8191029985643268849676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14832836805) (lf 8389500989)) (node (node (lf 1794187) (lf 1130504670935449612) (lf 1794187) (lf 1794187)) (node (lf 12685058221) (lf 7010609502809062080526) (lf 12685058221) (lf 12685058221)) (lf 1810525) (lf 3195173)) (node (node (lf 10625612834976808763408) (lf 1130522263792844822) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13758931139) (lf 7674674279463350894614) (lf 13758931139) (lf 13758931139)) (lf 1876137) (lf 3342685))) (node (node (node (lf 9597722763) (lf 139649520484396) (lf 9597722763) (lf 9597722763)) (node (lf 8707655931444491223180) (lf 1130522266342981692) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 7674692312553558081592) (lf 52232104501263) (lf 52232104501263)) (lf 8389566517)) (node (node (lf 151734215417874) (lf 125357211287616) (lf 151734215417874) (lf 151734215417874)) (node (lf 106115288703129) (lf 6936804511016068513804) (lf 106115288703129) (lf 106115288703129)) (lf 65427317923927) (lf 9408965512754617893054)) (node (node (lf 1810621) (lf 1022405085873045518) (lf 1810621) (lf 1810621)) (node (lf 139650863194298) (lf 7969669061156398088212) (lf 139650863194298) (lf 139650863194298)) (lf 69825364418639) (lf 3211577)) (node (node (lf 10773132750418941878306) (lf 1130511269347491872) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1035941177416278210) (lf 7674728322658879438870) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1941707) (lf 3252619))) (node (node (node (lf 112711552835723) (lf 1753174) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953460881) (lf 1022435875822960708) (lf 12953460881) (lf 12953460881)) (node (lf 8781650092566125297806) (lf 8191237177614407335996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7986798679)) (node (node (lf 117657945956498) (lf 138552290541646) (lf 117657945956498) (lf 117657945956498)) (node (lf 11585104750433446281258) (lf 8117459182130410602508) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 135804653068487) (lf 3227913)) (node (node (lf 34636696838159) (lf 1130525561790906382) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575905) (lf 7969822183543728963604) (lf 4362575905) (lf 4362575905)) (lf 9371950412022486253726) (lf 3227973)) (node (node (lf 126455112851618) (lf 1130507971080994852) (lf 126455112851618) (lf 126455112851618)) (node (lf 14564270277) (lf 7674674284960909033504) (lf 14564270277) (lf 14564270277)) (lf 1941733) (lf 3539327))) (node (node (node (lf 1140973581) (lf 8412580087702768582708) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 5903597691702104670220) (lf 31339638464533) (lf 31339638464533)) (node (lf 941365585509941392) (lf 8117504250012521594950) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712114393)) (node (node (lf 12416393367) (lf 138555109113976) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810925) (lf 6789122473134578204686) (lf 68723570810925) (lf 68723570810925)) (lf 16711885015) (lf 3227925)) (node (node (lf 10671546511) (lf 1022439171136667668) (lf 10671546511) (lf 10671546511)) (node (lf 869299194305118368) (lf 7231844335302459260950) (lf 869299194305118368) (lf 869299194305118368)) (lf 130307497435301) (lf 3408215)) (node (node (lf 1384613) (lf 1022418282294476848) (lf 1384613) (lf 1384613)) (node (lf 13893197963) (lf 6789149506826970382372) (lf 13893197963) (lf 13893197963)) (lf 1958097) (lf 117658348077086)))) (node (node (node (node (lf 598041) (lf 102266124582956) (lf 598041) (lf 598041)) (node (lf 97318390292621) (lf 999900278990553144) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 7010609521500759752752) (lf 121509793800333) (lf 121509793800333)) (lf 2056419)) (node (node (lf 7674638256168252850316) (lf 119859250413626) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825524759) (lf 7231844329804901122060) (lf 3825524759) (lf 3825524759)) (lf 16443482309) (lf 1139548161054703804)) (node (node (lf 14698373279) (lf 1022424876948422668) (lf 14698373279) (lf 14698373279)) (node (lf 35738356244511) (lf 8117423154432903200782) (lf 35738356244511) (lf 35738356244511)) (lf 14832853197) (lf 3162407)) (node (node (lf 12953329809) (lf 1130493677161185312) (lf 12953329809) (lf 12953329809)) (node (lf 15369576645) (lf 7010609507207108591638) (lf 15369576645) (lf 15369576645)) (lf 893003) (lf 3424613))) (node (node (node (lf 1171595) (lf 113261777895476) (lf 1171595) (lf 1171595)) (node (lf 1450033) (lf 1022424880303865918) (lf 1450033) (lf 1450033)) (node (lf 122609573945543) (lf 8117423177522647384120) (lf 122609573945543) (lf 122609573945543)) (lf 16712114357)) (node (node (lf 1220755) (lf 139650862661696) (lf 1220755) (lf 1220755)) (node (lf 136902151184553) (lf 7969822179145682452492) (lf 136902151184553) (lf 136902151184553)) (lf 52232641372183) (lf 8389599297)) (node (node (lf 14832377997) (lf 1022413881966198798) (lf 14832377997) (lf 14832377997)) (node (lf 139650796044446) (lf 6936696429023057936404) (lf 139650796044446) (lf 139650796044446)) (lf 122610245099727) (lf 3359035)) (node (node (lf 125905692565667) (lf 1130517866417356832) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 6789140497428692369440) (lf 1646665) (lf 1646665)) (lf 1958091) (lf 3219847))) (node (node (node (lf 918828891648401546) (lf 138553095848026) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3959857203) (lf 1022431477910601798) (lf 3959857203) (lf 3959857203)) (node (lf 44535523156041) (lf 8117540273311982485564) (lf 44535523156041) (lf 44535523156041)) (lf 16712130791)) (node (node (lf 1677910037) (lf 125358687682646) (lf 1677910037) (lf 1677910037)) (node (lf 12819325107) (lf 6789068429939049660430) (lf 12819325107) (lf 12819325107)) (lf 8191327264458147414166) (lf 3195149)) (node (node (lf 10551960982613844549654) (lf 1022407285298987028) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4362477601) (lf 7969840197942238478356) (lf 4362477601) (lf 4362477601)) (lf 811043) (lf 3211591)) (node (node (lf 2751782949) (lf 1022431475628900388) (lf 2751782949) (lf 2751782949)) (node (lf 1777865) (lf 7010609512704666730528) (lf 1777865) (lf 1777865)) (lf 15906676941) (lf 102265185058846))) (node (node (node (lf 2214731789) (lf 117659824472116) (lf 2214731789) (lf 2214731789)) (node (lf 93091568025196665124454420) (lf 7010402336126691033100) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1761491) (lf 2056315)) (node (node (lf 14563877013) (lf 138001326563388) (lf 14563877013) (lf 14563877013)) (node (lf 106115557187765) (lf 8117288046444081840142) (lf 106115557187765) (lf 106115557187765)) (lf 16711884953) (lf 3162391)) (node (node (lf 14966579343) (lf 1022413882503069718) (lf 14966579343) (lf 14966579343)) (node (lf 4765294659) (lf 8117288050842128351254) (lf 4765294659) (lf 4765294659)) (lf 16040911047) (lf 3227993)) (node (node (lf 1400875) (lf 1130507971886301232) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 8117396144929766834212) (lf 1679437) (lf 1679437)) (lf 1941681) (lf 136350046027806))))) (node (node (node (node (node (lf 1161964990027153418) (lf 105564659515436) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 12550758563) (lf 1022438073504071728) (lf 12550758563) (lf 12550758563)) (node (lf 100344827939109294114947140) (lf 8191201135623248773156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 958515)) (node (node (lf 5436219409) (lf 139650057355316) (lf 5436219409) (lf 5436219409)) (node (lf 101716973625493) (lf 5903633720499123699724) (lf 101716973625493) (lf 101716973625493)) (lf 14430134467) (lf 2072827)) (node (node (lf 1302675) (lf 1022405085738827788) (lf 1302675) (lf 1302675)) (node (lf 12685107381) (lf 7674638246268285353998) (lf 12685107381) (lf 12685107381)) (lf 12765696389844770185290) (lf 3522847)) (node (node (lf 8191210140627843072142) (lf 1130506870629826582) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14161600707) (lf 7674584207470803320854) (lf 14161600707) (lf 14161600707)) (lf 9076870067985174806694) (lf 3440987))) (node (node (node (lf 1646737) (lf 112161729380396) (lf 1646737) (lf 1646737)) (node (lf 103915728511117) (lf 1022424880169648188) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132620) (lf 8191210149419573297200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1728691)) (node (node (lf 1237139) (lf 139650460008506) (lf 1237139) (lf 1237139)) (node (lf 1515577) (lf 7674584201973245181964) (lf 1515577) (lf 1515577)) (lf 1098999269854691476) (lf 8523604031)) (node (node (lf 1548449) (lf 1130517865075179532) (lf 1548449) (lf 1548449)) (node (lf 69823216705567) (lf 6051207677487115059220) (lf 69823216705567) (lf 69823216705567)) (lf 1826911) (lf 3309873)) (node (node (lf 11476967587) (lf 1022418281220735008) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 8117414151631694954518) (lf 56630687948871) (lf 56630687948871)) (lf 811083) (lf 3457387))) (node (node (node (lf 1155085) (lf 139650460008506) (lf 1155085) (lf 1155085)) (node (lf 11215908654132547092496) (lf 1130524465500487742) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 122609439695047) (lf 8117504242315940200504) (lf 122609439695047) (lf 122609439695047)) (lf 2007221)) (node (node (lf 1482901) (lf 138552156323916) (lf 1482901) (lf 1482901)) (node (lf 1116994424494424216) (lf 8191201122429109239820) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 122610110881991) (lf 3227907)) (node (node (lf 1302559) (lf 1130507969604599822) (lf 1302559) (lf 1302559)) (node (lf 4362592305) (lf 7674584206371291693076) (lf 4362592305) (lf 4362592305)) (lf 140202699579551) (lf 3522875)) (node (node (lf 1026919682362613922) (lf 1022439171941974048) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 5973286981) (lf 7674638256163890004000) (lf 5973286981) (lf 5973286981)) (lf 1663147) (lf 3473789))) (node (node (node (lf 1216014782356914191) (lf 2080894) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 12550824099) (lf 1130525565549002822) (lf 12550824099) (lf 12550824099)) (node (lf 1513254010118275088) (lf 8191291221909447508030) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 1144050661371723990)) (node (node (lf 3825410069) (lf 139652607492186) (lf 3825410069) (lf 3825410069)) (node (lf 68723839311931) (lf 6789077437138304417806) (lf 68723839311931) (lf 68723839311931)) (lf 1777753) (lf 3162383)) (node (node (lf 12819112095) (lf 1022420479438716948) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 8117423157731438084116) (lf 106115691389089) (lf 106115691389089)) (lf 1876069) (lf 3490125)) (node (node (lf 3825606697) (lf 846767996055027750) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 8117423164328507850784) (lf 6107553867) (lf 6107553867)) (lf 8523735119) (lf 105563719991326)))) (node (node (node (node (lf 1335443) (lf 139649520484396) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 846777891659677752) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912724082829) (lf 7010609516003201613862) (lf 114912724082829) (lf 114912724082829)) (lf 2007267)) (node (node (lf 14026940559) (lf 7600923351756606799930) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759972) (lf 7231799293808627335180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564352197) (lf 2072701)) (node (node (lf 1532051) (lf 1022413881831981068) (lf 1532051) (lf 1532051)) (node (lf 12953559221) (lf 7674674275065304383502) (lf 12953559221) (lf 12953559221)) (lf 14967070931) (lf 3277089)) (node (node (lf 1297054836638023696) (lf 1022431474689376278) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 55530505183301) (lf 8191147084731138834454) (lf 55530505183301) (lf 55530505183301)) (lf 1892521) (lf 3195229))) (node (node (node (lf 109962438312080) (lf 125355869110316) (lf 109962438312080) (lf 109962438312080)) (node (lf 130303739076749) (lf 1022431477239513148) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232238784583) (lf 8191345257408394657840) (lf 52232238784583) (lf 52232238784583)) (lf 8121131109)) (node (node (lf 1728659) (lf 113262583201856) (lf 1728659) (lf 1728659)) (node (lf 66524279119913) (lf 7674638245168773726220) (lf 66524279119913) (lf 66524279119913)) (lf 1761367) (lf 1148555360443678910)) (node (node (lf 1810581) (lf 1130525561656688652) (lf 1810581) (lf 1810581)) (node (lf 140200686117023) (lf 7010438369321756573716) (lf 140200686117023) (lf 140200686117023)) (lf 69825364451407) (lf 3408183)) (node (node (lf 8338730055520019054755) (lf 1130506871300915232) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736550504854511682) (lf 8117423158830949711894) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1958125) (lf 3424627))) (node (node (node (lf 1207006484530069517) (lf 1687630) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 12953460909) (lf 1130512371275055172) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297862) (lf 7969849227131725791292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523800679)) (node (node (lf 118208171548823) (lf 9371909873022863589454) (lf 118208171548823) (lf 118208171548823)) (node (lf 94905178124558541550665770) (lf 7674728317161321299980) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 119311441649815) (lf 3383707)) (node (node (lf 34636831121423) (lf 1130517865209397262) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362575929) (lf 6936804515414115024916) (lf 4362575929) (lf 4362575929)) (lf 1144036915530088606) (lf 3547567)) (node (node (lf 1324114368224616482) (lf 1022418281489170468) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 14564270279) (lf 7010591498306157215776) (lf 14564270279) (lf 14564270279)) (lf 7315693613) (lf 3441023))) (node (node (node (lf 113260302041231) (lf 9371783757939645825076) (lf 113260302041231) (lf 113260302041231)) (node (lf 33538661834789) (lf 1130524467245318232) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027448465) (lf 8117459212916736180292) (lf 14027448465) (lf 14027448465)) (lf 13872496543863466033208)) (node (node (lf 5973155865) (lf 139653278580836) (lf 5973155865) (lf 5973155865)) (node (lf 35738221977645) (lf 8117243010447808053262) (lf 35738221977645) (lf 35738221977645)) (lf 12691900403601495359512) (lf 3326223)) (node (node (lf 122606352326807) (lf 1022431474555158548) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115288670369) (lf 6789122477532624715798) (lf 106115288670369) (lf 106115288670369)) (lf 15906676933) (lf 3244369)) (node (node (lf 1384615) (lf 1130517866820010022) (lf 1384615) (lf 1384615)) (node (lf 13758980235) (lf 8117504229121800667168) (lf 13758980235) (lf 13758980235)) (lf 17114718439) (lf 113260301500446)))) (node (node (node (node (lf 204817) (lf 8486313016404165951532) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 1022431476971077688) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 8191210143922015158310) (lf 114912724033677) (lf 114912724033677)) (lf 2023651)) (node (node (lf 11879587985) (lf 113262180548666) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 6493974566855176880140) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14832836757) (lf 8389369917)) (node (node (lf 1794235) (lf 846753702403866636) (lf 1794235) (lf 1794235)) (node (lf 16980091053) (lf 7674692289463813898254) (lf 16980091053) (lf 16980091053)) (lf 68725718605901) (lf 3227941)) (node (node (lf 1297071879269580816) (lf 1022438071759241238) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 125907840311491) (lf 7969822184643240591382) (lf 125907840311491) (lf 125907840311491)) (lf 2040009) (lf 3318163))) (node (node (node (lf 1155211) (lf 9150620983040286703660) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 990895278759051324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644900102929465414) (lf 7969840217733447778360) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 7852564533)) (node (node (lf 1243022086067363858) (lf 126456722931776) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 136902151184565) (lf 7010591487311040937996) (lf 136902151184565) (lf 136902151184565)) (lf 52232775720983) (lf 8523849849)) (node (node (lf 10805747853) (lf 1130491476929937422) (lf 10805747853) (lf 10805747853)) (node (lf 1144019871287689374) (lf 8191029990041315360788) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 52232641437727) (lf 3227961)) (node (node (lf 10773348923201055662114) (lf 1022425977802244128) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1035945575462789314) (lf 8117504223624242528278) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 1941675) (lf 3424633))) (node (node (node (lf 11611021453) (lf 138552827412566) (lf 11611021453) (lf 11611021453)) (node (lf 864788446778294416) (lf 1130522266879852612) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8781650092566125265038) (lf 8191246184813662093372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 974951)) (node (node (lf 117658348617879) (lf 139651802185806) (lf 117658348617879) (lf 117658348617879)) (node (lf 11585104751532957909034) (lf 8191291194421656813580) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 122609976533143) (lf 3260681)) (node (node (lf 52228882882575) (lf 1022399588717477908) (lf 52228882882575) (lf 52228882882575)) (node (lf 35737953509409) (lf 8117396136133673811988) (lf 35737953509409) (lf 35737953509409)) (lf 827491) (lf 3260741)) (node (node (lf 15436415143) (lf 1022424878559035428) (lf 15436415143) (lf 15436415143)) (node (lf 1646789) (lf 7969822190140798730272) (lf 1646789) (lf 1646789)) (lf 2072813) (lf 3309953))) (node (node (node (lf 2214731791) (lf 9298023803242437673012) (lf 2214731791) (lf 2214731791)) (node (lf 33538661720085) (lf 6051171644292049518604) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 8191345269503022563398) (lf 1728595) (lf 1728595)) (lf 16712114361)) (node (node (lf 14563877015) (lf 139654620758136) (lf 14563877015) (lf 14563877015)) (node (lf 11658630518499585720364) (lf 6936696425724523053070) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 14564384921) (lf 3277077)) (node (node (lf 12819095703) (lf 1022405086409916438) (lf 12819095703) (lf 12819095703)) (node (lf 869299194305052832) (lf 7305631311597431685142) (lf 869299194305052832) (lf 869299194305052832)) (lf 9003074083391570215076) (lf 3424599)) (node (node (lf 12416589993) (lf 846773493613166640) (lf 12416589993) (lf 12416589993)) (node (lf 14698504387) (lf 8191147092427720228900) (lf 14698504387) (lf 14698504387)) (lf 1958065) (lf 9371909846634584522782)))) (node (node (node (node (lf 598057) (lf 9371783753541599313964) (lf 598057) (lf 598057)) (node (lf 95119232770189) (lf 1130525564609478712) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886822541) (lf 7305757426680649449520) (lf 130305886822541) (lf 130305886822541)) (lf 2056403)) (node (node (lf 1204243) (lf 9298140900131284402234) (lf 1204243) (lf 1204243)) (node (lf 4228276263) (lf 7674566187574735667212) (lf 4228276263) (lf 4228276263)) (lf 14832672917) (lf 1139548161054572732)) (node (node (lf 14698373267) (lf 1130511268005314572) (lf 14698373267) (lf 14698373267)) (node (lf 69823350956091) (lf 8191210130727875624974) (lf 69823350956091) (lf 69823350956091)) (lf 1810651) (lf 3309863)) (node (node (lf 864779649745617040) (lf 1022408385615937568) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15369609413) (lf 7231970436092025864214) (lf 15369609413) (lf 15369609413)) (lf 892971) (lf 3457381))) (node (node (node (lf 11476787339) (lf 117659824472116) (lf 11476787339) (lf 11476787339)) (node (lf 11215908654132547092496) (lf 1130511271360757822) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 131405666967751) (lf 8191210153817619808312) (lf 131405666967751) (lf 131405666967751)) (lf 2072821)) (node (node (lf 12147925139) (lf 8486529200181396406336) (lf 12147925139) (lf 12147925139)) (node (lf 136902151184537) (lf 8117396131735627300876) (lf 136902151184537) (lf 136902151184537)) (lf 103367511432038939215151126) (lf 211114689265728)) (node (node (lf 14832279693) (lf 1022418280012775438) (lf 14832279693) (lf 14832279693)) (node (lf 1581121) (lf 7674566191972782178324) (lf 1581121) (lf 1581121)) (lf 140202699612375) (lf 3391803)) (node (node (lf 125906229436579) (lf 1022435873407041568) (lf 125906229436579) (lf 125906229436579)) (node (lf 4899528773) (lf 6936714450018637217824) (lf 4899528773) (lf 4899528773)) (lf 1958059) (lf 3375485))) (node (node (node (lf 1171471) (lf 1867876) (lf 1171471) (lf 1171471)) (node (lf 483379) (lf 1130517868967493702) (lf 483379) (lf 483379)) (node (lf 1513254010252525640) (lf 8191327249606954909756) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 16712130775)) (node (node (lf 2214797335) (lf 138552827412566) (lf 2214797335) (lf 2214797335)) (node (lf 12819325099) (lf 6936642382528994508814) (lf 12819325099) (lf 12819325099)) (lf 9076798002144061571222) (lf 3244301)) (node (node (lf 86441664369572614550765582) (lf 1022408384810631188) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115691421881) (lf 8117414150532183326740) (lf 106115691421881) (lf 106115691421881)) (lf 1876195) (lf 3227975)) (node (node (lf 3288670247) (lf 1022435873675477028) (lf 3288670247) (lf 3288670247)) (node (lf 1663051) (lf 7674692299359418548256) (lf 1663051) (lf 1663051)) (lf 15906676909) (lf 1294366))) (node (node (node (lf 3288473613) (lf 119858847760436) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 7231763265011608305676) (lf 101716973740197) (lf 101716973740197)) (lf 1794259) (lf 1024123)) (node (node (lf 12416458905) (lf 1022395190134030348) (lf 12416458905) (lf 12416458905)) (node (lf 106115557187757) (lf 8191075022739054264334) (lf 106115557187757) (lf 106115557187757)) (lf 1117012018962432152) (lf 3211543)) (node (node (lf 14966841503) (lf 828744801452490774) (lf 14966841503) (lf 14966841503)) (node (lf 5570617411) (lf 8191075027137100775446) (lf 5570617411) (lf 5570617411)) (lf 16040911015) (lf 3277145)) (node (node (lf 3959791659) (lf 1022424879364341808) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140421) (lf 7010609514903689986084) (lf 51132727140421) (lf 51132727140421)) (lf 15906513073) (lf 138549069316126))))))
set_option maxRecDepth 524288 in
private def p22486 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbd44344701831e34f438046dd8106065a204c77b05071ef437942358b2e348c432892f0c02116c2c5859900e6025404c808f08de11cc33486150c1a19ec15386330b96159c2ab861f0b8a1a3448885150d2e129c25180b1071a0e84664856900261e743cf87b90f561d943968409134a24244d78283038e267411a8a6e881302c434b82a70d1a19a44f086b9081222ac44a82b7141221e2204c68b0a2e234436e83e10811278634586891193239c28b88c88dbb1b7450280ed123e27ea36ec0b1054e171434686dd01da28d414181c7046a2784537c211102a2074504c25d04f51b760cb870b0e1a1ef43da86dd0efa27ec4a88a3500660a0c02481c7042227824fdc68b0d1213b427984af0786299a488c61f0c1a244453784a3141227140768cc906ba29941e184f3123f1df43da8a0c92231a2c34489fb1256244448480ed06ba065c38687b50efa34ec27684f3123e12bc1e18cc914cf152c53349fb8ace187c2e2860d13f6269449b80331ab20e342548141018e08dc4d781cb04260d4c4ce804903c6329636e8ca5048d35664d286330b96159c2ab867d0b8a26d42b483a10f3a004c3dc87c50d320b8c1098353046e01240e286dd133a1ef40f18723048d27ee31985cb0ace155c34586890cfa27ec2b4879d0f721f1434c83551ac2358c0cb870d0f6a1df427684f3095e0f0c2a583b914cf35645334d639ac20d54345868d12a2281452b803304260e84024800d00221b7409087bd028e1c2c0ca4d6181da039452b849f12e527ee30f85c50d1a18341c684a90282031c11b89fb1ac203b45028a350426205440fc2eb1039206640c82eb103d35860cb870b0e1a1ef43da86dd0efa34ec4a88a05006601241098a349a770f1c27949fb86aa27ea50fcd350da528363868196925f180433c8d61012a0264047846f09ea01cc34586890a9635644978d3b143e28344e489550066079c6b189990292359612280610e4e1e5c3764d6383ce01cc01182450e4e1e5c3768061028e035a6b0c5991abf13f40174d5d81420332479c8d711c20e9c4794d598d1235646adcd5b11ae14a44704d5b8a5614bc4664d598d161a246abc8e71aab234429a88d89aa722f4459852b11613546344868d0669353e07b80d09a9b23e4472852b11bd330e66186dc9a97002c00781209a930edc22c47318f721cc26a3c6370f5f1ee43d786089a8b1ed43be4d438e1235063dd86e69a7f1df469ec7b50e1927f64fe835d136134ee4e4835d1419332e32785e309c2137c29383a30d52332c2bc4d3980421b4c3de86f3017534de386818e8edb1db469ac7bd0db934ce046802e9a6313e4697c4ad066934b60808d289a5702640174d29812e00ba693c057046d27ee4fd835d135d349637f80cc9a47164442f4d21866a26c268fc35d1a3b091c39381970f2e1c424f4c6890d1a0cd40eb89e89a2334444774d1b8e7e1cba36bc0210dae1dfa68cc3c901da13cc68bc4670efa1ed43b74d1584a200ba689c6eb0e2f1ed438b4d118d7222d2687c6890d1a0ce2686c08f005d342e081802e895b0954129802e894b129430884ac9a13049c09a8be69a0f1a2433085ef0d5d3416343863f0a4a1a6a681c097033d1e9e3d386ae8eef1ee43bb4d01813600ba3a3c74f0e8d1e963d587a499ff1a1412f8323059d1efe64387be99fb0e9c2bc4cfb8c26099c2518cf9872a005267bc3d7005d33d63878cf38dae0082678c7b50e6d1ce63cb87388f4f186c17045ad8f4e16b2677c5eb0d59337e2ed87c187e6337a365c6cb0f8133b63098627094d33a62f08ce899d7080c1858ce980b608da673c63f19cb149434f4ce38bd61aca670c0a701b1334e2408cd289c707e412b44dd89c6186426e4cdf8bda172266ec3f507e20052667c3e9199d1e2e33186ac83a715842b281d28d9b1b343c54cdb80b608e266cc7c30f09335e1f783eb00293216642878499ab01141c48cd3815e0052665cccb0f9d33462b185650029046e08d8014999f178465544c181961302666c55f0bbe32aa665c7b90f451e0e3c187cb0f7d1b5e3d486d699930e041da457f8afe074a14bc1e9034a071a146c28d0c260a5a663c1eb03a133163798cc38f7a1c2a264c26105c1130e26184c90c51330607d802e997f16141e88ca2997b06940e24cbb83ea166a65cc647052132de1c283e9076532d621d8474996708040e94cb1995617243458120995f07ac0f48232995b111c1c283b287770eec65683b9076e10f41c08420995b0f2c1e684208777111c1dd4cab8d1a080c2e44ca982060f743ad4ca78a22172264ac3ed0b9108fe0f18003041e06d464a823e994b1ef43914ca383aa004c1db4ca189aa134c3144c9f87a200ba64ec5610d1219843144c9b85920b0431e82949933048c0938294992f04dc09d8294992b1c8c38ac7bd0e29324e0f481a503a91d6e0f6802e8d9f07ac0eb46078f761d6a302c67f0b3a141c16887830c0e1b3c3df86988b3b19fc39e87450d9e1b343df878b0a0a141c302859d0d31324610181330471323e15e82bf005d3236340865306521aa2645c3db005d32263d787b90e81321e3e5873c990b1b2c3e6456d8aae18dc2e7856c9907098414a4c81856e0a4263fc68b090a14f41f9851298fb157c1cf85768e7f1f0c39f456d836615b2162c6e70f761daa161c2c500520b0a1ddc3850775) (ReplayFast.packedGroup 6 0x18542cc8869137a162c4808343135219e4447802f01ea25e448dc6cf05422682480c60d0c2a166443486890d1a3482447c0730126023448d8909126e1dac01986c18f761b9c031431d858a033c30686150b2e16642dd82350c06219443486890d1a1b0435c831d067226c218ec60d0c2a166443489bd0d121a341a189a90cf227041e4881b126e01ec232876b0f761b9c453831d00cd206e04686fd807a01a2360c60d0c2a165c2dd860310d21a2468789b1117a1a3444883270fcd15562f18578858b165c11a85bb0c06033c2aa82c510360d6c42442c58aaa033c30686150b2e16642dd82350c06348c2c585670d121a3433d82c50d8201cc049808d0dfa246c3b587710f761ea4373870f111e24ac4a8803300c6051c0a783391489223e07681968dfb16ec11a86030b2e348c2b385990b16033c2aa86150c1a19ec360808d012601cc344868d14d6249c4a780ed0066240438487bb0dce018c0a3814f0672290a360c02f01ea036c66082c50cd2248c5358971132202844978077129e3544521814b03221a3438487110f761e5c37e87d7019a1b0425b84b9064a29b452f844b111d24be07a899101b63544521814b032a1c243dd86fd019a12bc25c82a114be328c4f74923805e036c042891b0ee21ea438781969237119423183c907820f141fe8a6114ae24561c083a091e711940ca88938ee21ea438742c586aa0d24344868d058a0234017825701b60cd44f48a451446290c1e48221010a11944ea876f03ba1b563da86d500410b16344868d058a00bc06d80f5066a29144a38a4313120f2403d814908ca1dcc0c7874d0e250b16344868d004623cc1628d2f14850b1601182c51126051c0a489891223029c06848f380461a243468d2f128d0b1604980731126291448d83c90066119416280629127008c344868d1a5d206e2cc86890d1a19e450c808509fa00bc049808d122a250401988490692284c19c814700c61b9c3dd87090ed6063c00e84648de7159c310860d03960c3c14840b384ea079415887350f7a1bcc05940cf8aaa033a33ec0f5005d155611a85bb0c06165c30a860d04aa12b4647818589fa19ea067c42d0b2e16ec11a86030b161a2c3468185076a003400885550242162c6648a530c1a18542cc8869137a0ee425783b5001a1a243468669028e19f4698867b14d603b41e384f10ef21eec37e8d2f019e03ec4c88d5d12e119f60a389bd095e19a452183490cfa253c03b881b14d6131c2678186903703b41e381951a7e13c22aac597085a162c11a8185076a00342dd86030aaa19f6046806c8aab165c4328185085a162c1da800d002219f4449859710ca08d42dd8603030a1664216858b077233241da800d002215544798911098e21241aa834902fe288c51f881b026a291a488c6150c3e13d426f817714960d2442448f3885a162c1dc83b5001a004433e86150c3e149c219889311e613d426f48f38d1205dc4a383490d4e22f2449c6890fce1ae4400467d8d161a3444945558d161a3433e85551127051c09048699a5a21a433d467d8c3e185430685270866224c33d84df10d203d433e48939a5a13e433ecd33126d155630a860d0aaa19ec69684c71391155625786690cf221a44e089b513920f2440d84d7138a25e407184f10ef21eec37e8d5d025e256a0c2c42d10ca08d42dd86030b1616642cb868b0d1218543068669122223cc33d88690cfa248c1e08431085e06144e08937139202342aa802f1982051c0c080db12b625e405084b909e203343bc877d8f761bf20c2c6150c1a19ec491842f08620f04216868b0d1202140c2808d0a9625520c2c6150c1a19ec216868b0d121a34334802f1982036c07a892f0efa26544a88a7112e615540c28a450692065438487110f761e5c37e87d71aba1b041d3832511251df601780db0cd21df2497c68b0d121a340a38555066e26640a58a4a924721a4216868b0d121a343348a6b137a0f0c0768923005e330407a8971132212e427887790f761bf46ae8147029605342aa83371495248e07683c3085a1a2c3448073011a253c21a8a6d0aaa051c3bec18f0e1a1ed43be84f28cfb165c2cc85bb046a180c69188650c2a183448888f30cf621a430f8669095e138407a802f00e60944049808d0cfa29ac4de83c301da13c43be87b50e1a240611a85970b3216ec3018869137a065c0c78349028e343c521467d8c66172c2b385570cfa0f042188951126e240407684f10efa1dec3da87bd0ede1bcc23383fd080610044a9856912961e741d087b9093e004c3e28933038a1a6405d8277127523ce2c584f5085a1a2447986b911620e9c45b4911885a248c27a8910924708d452f8d2310ca16ec30186330b9616642b385570b2e19f430f86150c1a19a433d8a61079221a44dc808501da24bc25784e109e203d43be877b005e1ed43de825101261dbc379892308ce10041fe84030ad2293c532879d07421ee424f80130f8a25b40e28699017609dc4ed492f885a2446345868914cd21a607f8d2890370e3430f860d0a2a128a3d6c7c30f5a182211acd2310ca16642cb8601125e08d430a860d0cf618cc2e585670aae1a2433e861f0b8a1a340178c8f19820aec07f84a9094e0e3428a84130ad20e843ce80130f72071c3e2869905c608cc19a8813068227f2409c76510360bac409476585da)) (q (ReplayFast.packedGroup 6 0x2ec38d86f89afb00cc6be4d8b9a6a1ba26c4c6b71175361e05b8d630199361601184749b0706ac0e84d81806601926bec0631afa1ba26bfc4c70772162c27f4d7d9a6a012a6bdc035011201aa6bcc1f1038d35de32380c705220a546bac1f3038935ce04b8d6a9ae300d402e4d6f8c8e334c25448e38a56238a6b6c07900ee2f1a231c08500f62bca22fc45f0036118a6b5c0ff033d35a607d82948f6b0f2c3da4813834606d2408c22303891d96409876505ce0bc44084d67811601ba6b1c2830dfd17c62f885c89a930c846a44d6184b6195a6acc0491aa31b8437b4d498196196469ec2a91a63096c1514d2f84060c2c1704d2981960a8a690c6470c5134660d986370ad5343e2d582d699ff155c3d74cfd85fe28d2320c6410d39167e2cf869899f701f40274cf5836609e2677c1c1052933ae18384c899cf031c65c45ef8bde161a672ccdd0b91332e31a85d31995338e09a82e0991b179c64647838ba21e0a31ec63d056e19ea66dc0f101a1332e17a86988caf156432b87ae997f191c06384a8997b07fc1768cfe8e931d2437a80b6996b33d40c64ca384b20b82640c63d190132262e382369833097c1684a7181ee035a537c3e90a9929b60f681d694d7182c30986af0b7e0b82533c1ad0029299601383a094c3191c06384a694bf190c1e583a094af129c25286430741294e23e84a6949f03fc1644a4784c20a42522c0f301a1290e0ff825d05a928fe255810107aa13fa51ac20305c1288e1308628943f00fc0384a1984061322509c2070412334a504c1bb0465281617e84c893fb19842f786ac93f7178402d842693df1d3c3b749e988fe128a4f0c1a90385276e1c083b293ab147423f8999073e0f7427f80fd09552726063826319f212aa4e2c47d09452706099809c937b07bc0e849b9929e114a137c26f0ad51b6636686d8936b18ec27d867a9363029c4d7c0f501a126a60fb82c08a0f1e0c28349a5807a01c24d0c47d073e148c251499d8da61c9c12247838f061a624ccc47f0a3a0e7c25149958d8a1ba24c8c65b0d59262628e897988fe144a484c08f00dd223e2f9878a8faf11e428b83e30a051f0e0f881ca8f7b0f9c2814249849a092401747bb8cb61ee62f986ac8f6f023403744518b7a11423dac381076d1a063408cca8f6709a467d47b1810a34623d5c65519f91e9e34487a68af715642bd476585e61d923d4c68b111d15562ac8554858b1a24162479f8bb61e7a3cec65f12111e662f08cda8ee30f6465a42d38d0a0b4a2b4c5570ad115e62ac8578800f1ea400347578f521d5a38cc7a90e311b863d486e08e4b1ea439247618f521dc23afc7a90ec11b1e3da86c68eab1ed43aa46f58f6a1bd23a7c7b50ebd1cce3a787328e0f1d3c38347678f321d9a382c7990e0916b63d585ac8f2f1ee43db472b8f721caa3cac7b90f391d363a687948eb31d343ac47818e9a1e023b9c74d0ee51d8e3a687628e971e5c3a547278f2e1c9a38fc7970e3d1c6e3cb871a8f1f1e5c3eb46c58f7a1b123a9c7bd0f1d1c763de87528d871eec36146db8f761c72304c7b30c111b663d8860880431b6c01046d38db20082368c6d300411b263688020800f1b2400346c78d8e001a362c6c5000d1e163e687c30f0a1422167c685059d0b5e34282d685a31a1416842d58d0a0b5234cc67f0d311aa634086a88a0f1a0c28345098d061422281c6830a05141634185048ad7155c2b5492b8bb624aa491c56312451e6e344879a863b1a2418e490188d224023e5c5d90f951a1e2f08cea81671a1c05949738d12338a4b8c68719c925b63448cee8f171a243c5495b83d615fa0f4c1e903a125563438ce689931a34264495383d232f24a8c1ef197d1ac634486b08d5f1a2435746b38d121aca356c6890d591ad634486b48a271a2c289469f8d0e1a7a0d7c565035d0e2e2b1838a8b0f15842c342e18d1a0b822bbc55f0aed1a8e34386a28d431a1c350469d8d0e1a7234dc6870d35227e33f889e91d319fc47446c38d86001a4a7c069007e01042e4494b876e158c1c38628928f170c10482070c5212262438489002925064a08bcd06b22f0a4a0c35b06ba306249dc145126f00dc02e457b8bc615ea499c439125f0e141da489f8d061a1444f42178b9e06cc10b48e98d061a0447441858c760612495c2510ed5249e32f863b09ea19ea1fac00d07ea3522491c3cf07aa0e2a48dc0f701ea19ea484c4f909c124062f683e908a9223e31d847f0c5121a658f8c67086231923e5c5ed08d2180a3b5c5ed08de180a39ec73d0f961daa3d1c40d19691e7e127823a8f37196c18e476b8aae1e6c2b5476984361722262c4c50c511cde13586288e5b09e43cf87ab0e591c863ce87b90e411bce2df86028dcf322430446158366274a306c021143e013a18ec5eb0d5d0b162a38cee846b1e8c3dc8768819f1eac3cf40b38b32348c2cb86150b76183433482350c0621a416280cf067e093c12a84ad191e036c33d89a901ee03f44bc895b0de60284059899c819f08d430686150b2e16642dd86031a46219443482c5137a033c2b38669063a051c480888f0cf626a427e802f00e60944049808d1246242449b826d0066018c37586e70f6a1eec39b876b08ca007c00e82b0911f162c2cc86890d1a19e4447802f01ea25e419a891b1361248e3468813063226ba480c1470c1a) (q (ReplayFast.packedGroup 6 0x512767c01d0036261c4c2842d087e110421c85c915d2069c0198d9b0de23504031815b04160b7c5ce405587020ef402a8ba3082e39e202ac381077a261c4c283c9174a126c73c857303ea37546d48dbf0352071402a80149b3702d404f8d9a9d0f1c2c69a87091a820ff400d83bd00660124106821100c22e0c7678e8716e13b3e0a383fd02a22ea47678b9f080a0efc1e38ba717422e9428584c70a993b3e1de8e790ae607d4766c01303893b2e1de83811cf107a60d281e89d9317b41f485d90b91297e6e484a7094a297c270411f823e0052763c0f31a551d5e12f82a51a360b3a1c8c75707213b16331831c94471a345114cab9956236e089810f19a1234e2ec8901119f02344a747fb8c22186433d47f7879a0ed23f8c8cf0fee1fc429487fa919f234c467853111b5234e29b852d11a53b0e03b86eb00cd3b0618989549b9b009c6e64ebf837a06ba75eccd10c760e04314826700293aee242853f0a253a460b48512885f0f141be842f1d213ae606e8db89b3f105c02e40af815e367a75bc4031d6b00cc7584eb380ea2aaa3d0c5dd0f413ac603a804a843f087c2e44e9f885e3a7a757c3c519e53ab61e7802e9d5737543144e6f99e61c3c0c7423b87ba39ba118c2310b6e08ea6b7c009001e35ba6d4c3d10012003c2b98cd3038e09943238cb90c5219cc6d44e6f820239ba754c5730b351d5e3ab84ea9b4f040c6d3488f875a223c1c94ea787a20eda752c3dd09fd3a8e20b84749d430204200804a9d3f0f041d447fd90021ffc35b87fc9d3b07ec0174e9b8a02153274cc16301ad3a5e03a80629d2b0f3c1d94e9381423982748c4bd07513a3e0fa8c9e859707ec165428987b213fa13fc28904fe18a2746c1791cf536c669a8db09bbb377405d4e8b880a012a744c3d91d0f026423a4e8587060e82741c3d9087a131c1d94717803e08446d181b70e2e1c6436f86f70092000405a4e8184fe071a73fc1fb0b3539f604a84171cf200341c1805d043e374201dc0390076172273dc4cb14e139e62b983a09cef10cc0a880629ceb021403d8af49ce71a5c28d4e3b82f61bf234fc5db1c7518fe31f869e9ce311f42724e6f812200ba447c71d0eb91ad62f986b4889b15144474449889211342e44e6d82f2035a6d2c4b90199103e04a840f00760172026c04d1b4a204a735c0230056176423a4e6987a216144974d3f831e34fc2754e67814e353a732c47d09ea18ec2544e6388ea17642144e61831e331405a4c8b8796112c4ed49f98136322a4fac9f513f20d5c50849f5869a0d444fa4e5f807a334272cc5c31cb1397619288909cb7029c668810901a1392e72589cf142209dc4b1494d80ee253272cc2391c9a08da72bc4010102013a72ac2771025394e37b80b49ca30224727c03500d139362af85651af1392e725896704e22572725c27304ea274a6b4c2c31ad20b22724c07d010a24926d8c2831b6138e61e78e389c8f009401182ca9c8b00ac01682ca9c5b330c0c74c878abe15947164729990e1ca2721c1030595390630b86230ac2158c27084df087a0ed271fc3dd0b3538f62af856503ea071a71dc2510c0538e62b08563098e0eda71bc4131c6b0f4c1d042d18f9a1cfc1684e339386286c1ab8a069c63025423a4e2f8a6a1fba466c53b119938b60f981c69aab1a946ad8d549c5738ac4d38359134538ae1ad835d13e938a60fd82c09c4f0294712c03719a11a6e307869a9c471e343a382d09c43045408880149c3f14ac44d4e1d8dae13aa3afc75f0efd36b607b8dac8eaf1d5c3bf41d583da075270dc267040e0b8270cc9bd0b0d385e0fa85769c2b178411c4e138132026c1bb4ac7958e301c1088c249c23024c04d84249c1f17642398091084d383604586fc9c1717fc2fc85c89c1311e42844e07865a25ca702c1f30395380e0bf85509c0315843328d208c8312a420e84a68613175c18486409a4311f469047838fae145c3c147ab8ab21eaa6ffc15515ed37f607a80d698fb008c0684a0d8daa28323d0c64318f91d9e2f5878a880f15a420387670f4137ee0fa81ca9bf312046fbc3d7074137d60ff82ce85170a2c2524df3820237c604c819e9bdf08ec11b81bb040a00526f6c47f0a3e29826f5c39f095537a62cc802e9bcf162c1dc4de58cea19c43144cb784ea06d22f8c3b7076632dc2f84de381aa378605580a90c511bbe3b186ee9bbf05ac034442b8b5e16f42124423885616d42114ddd8e721be26edc14700d137662b784150741375e2be844d076937562c084cd076d36f60fd81030cf236f26e9c5b70b8e109a6e8c5fb0bea1722369c355032d115e2ea859a88a3114422b42418da61c9c1204dcf805213fa6e6c02309fd372e1e883b893130fb44c44dc98c1618642534dc78b5e16f42134dc58a46129a6e1c10109fd37062da85c70465106e207841b0b91197627f863b0cba18a26dfc48f093218a26dec263058d35c60448d709b77023c220806c9b73028405a4db78352071a6dac571038d36ce00e801b003e06d438d86f90dc636c605b8daf800201226d1c01d0036000c0028da29b5b133c06a4dab8b0a07526d4c5810b35369e33c82c69b4b1c6c3714da3809236866a880b49b3f02b43144d9d828e24426cdc0430029366621e84d70765365e01f806c9b2b0e846c9c58907693646000804a9b1f007400f81b91b1b) (ReplayFast.packedGroup 6 0x11d47358b8d07fa0d5c350837b1172065c6c484f70e1622f41dc87530cc225b4683851902fe3a6a360c039173e0f145d183c7174a03f4596810116e202541df8ba1003a006c216843d08822ea45748281031e398438480010d8117d62fa8039173e0f1c5d283bf17420f145d183bd0e362ba404786e08e371c6c0998a8b00722e7c1e38ba50cf20f145d185f50c0204a45b88b91171a0d6400e801b032e1c2c7438d351d691c6e01c8b9f078e2e9433c8b91078a2e8c2fa8601171a0d641df8ba1003a006c1de8ba70e362a2c20287390132023c5b88ae91d6a330c0cb47399cc6162c499471b812a1b866f384f91bd117d601c8b9f078e2e9433c8b91077e2e841e28ba3003a006c216843d08822ea457485f516e20d6c0a881950e123504031800100662a2c0958e61165917d62fa8129174d17d601c8b9f078a2e8c1df8ba102461104574843d17521eec216801b0bea1b840928a8b080a35f2370c5330a5a399447045f580722e7c1e28ba3077e2e842208ae9024a2a2c20285191d6a17c637087928aeb10f46bf456f86ba091a286c4451211103e1ad8196868716bc2df8232807300e45d083c117460f0c5d283bd0686102c74285670ae62e0c24d8b2d0c022e346e085f1081e2a2a1a1c03917420f045d183c3174a007400f849b091e2cb42868b83068607ec0f781f917222e245c68275034615d45458037007e08346c68812868700e45d083c3174a123c24d8b2d0a1a2e0c1e08ba3003a006c00f8987130a0d0c2b3856f0c0217d42c48b8d0b92010c2f88a8b007e0834659812517122dc40d1835d036e065c38d87108be3007400d8716868700e45d083c3174a123c24d8b2d0a1a2e0c1e08ba3003a007c2f8866909fa19e45c8827501761be439c82b1067e0d641a1835b171a2e745b8809b02ce067a2f8c3bd00722e841e08ba3003a006c00f8987130a166c30085e90bf62e342e480430be200fc092820d1a3e2dc2372c7250e1d17c601c8ba107822e8c3008b8d17060f0c5d2849b165a2a2c1088da31b6609b413a8b910afb040c163450d80722e841e08ba3003a006c00f83bd130e261473e857303ea2a2c286859b0c0217a42fd8b8d0b92069c0e281c7041a09b46d88723048e0cfc1ae835916e2293c5c8450d87862e941e08ba303ea007400d801f130e261433486791bca2e440d48db7038a09b41068db10e6a0ac41ac80ad8c022e3202ac04b0dca1d3428c403f812a367a01cc03907020ef44c38985007e2a2c0568b2d014a126c21f8dd90afa124c02a8439802a06860228ece80ab0e041de83a10ace190c01c8dd9087e01545c18987130a002c0d08629035a172421c89db07f6144426f41a1834214322bec3bd070200e44c289871bb210fc052840b0b92010c00a81ad0942124c314858108d20ed2140c14702a22ba4220806e815b00fc0588281151600e402a8b8307020ef44c38985087e02b46ec85c9008600540d0857d082618045c682111b6609d45c88ed103f633dc07f81448afb0a044c383bd070200e421f89851bb217240218015035a0684545805517060e842b386430a1a18a423e8dc68a1b006c00f83bd0b020ed4300842d08822e345748211036e344c6c0428180720e041de840b087201144ed8ed307f611f42868a5e815b0ef41c08039087e00fc5458987130a003c05683fd0502102c20a85c8887f15f421f83b4850300746cd86f70dc23ad4574808f0882365a056c03f151600e402a8b830702007400d83bd0742159c3008717171900fe01c8381003a006c1de8987130a00dc04a841700ba0e8409581250bbe2cb45b88d93087e10f4220843917522ba42e481510402398404f8014807301545c18381077a261c4c28ba307922e946ea80390742126c6df8567165a02b41408a8b006e00fc00a4281930e2e8c1e48ba507020ef46ea8985007236fc0568495174e126c59683a10ade159c02a8b83003a006c201803f0e2e00545c68045007a010c0fc8d2d15d217245b88d590afa2ea426387b4807f06846de8d8f04ea2e4201cc381077a2e8c1e48ba5093237544c389850502104420f8dbf015e00fc2f8803914cd17c62e485f10afa131c48083b49b8f16243da428197460f245d28495050100fe6eb85c9035a00fc00a4da984c600526acc43302a235f2140c0551ba62a2c1fe8ba307922e945c18381077a261c4c2849b165a176421385f107d239a427b84c717122ea40d1828103f607e45c88b8d04ea15d61088db285032a2c67b828115d200cc75884330dca1dcc22f42818116051202ac381077a261c4c2805505022e8c1e48ba51cf215cc0fa8dd51b7e126c24a81a91b52371c6e981c519ae17842e442819d9611a476583bd19920a041c08575130e2614205839f070207d42be85c9034e00540e380bf1b510a061de83810aea261c4c2800b1daa332414082051d96102c2be85c88aeb10542ba83a085030ef44ed8cc908fa199414084df1ab20e7c76bc1f503890a0614083bd13b611f41c08ecb1d06104c1cf84a70c8e0722140c3bd13b63324332847d130e261425086291d960a041cf8dfa9dab261c4c2843f08723b3e02185c89ab30e047418ba900aa2a2c1de8987130a0e8424d8575165a3b4c21f844108722ba42e480331ab2010c7674d59803a006c10682011ab2366a769c49b092a0ef423a8ed18132)))) (q (q (ReplayFast.packedGroup 6 0x14d43544ef1804a008c1634225843208942e443ef80a60fbc2134eef81e20352698c2ab1a613bb610182569dd70fcc2894ee98bda234a773c70903213b9605480d89dc70bac42047bf8f7e0b3a770c2ed197a1efe3df86988dcf1cac13c419383f60b1a0c8c191002e064a365c6e71149167e39f86cb0b3e0b3a76fcd7b098e109a730c3db08e91b9e35b88a68b5707bc0eb45a78b56169c37382d68d6717cc2a486b28e430c8c12f8e60842f1c8410b4edd847a0a9c1bc472984ba07fc0d982d50e5209f26cdc5cf1b353b6e39e82d48a071ebc3c385029b37366c0d9873c9db320d417a88869dab16fc11b4ed3872e0e2a6d5c5db046d1fd629587f48a4314846d54ed1828a00dc0904ebb8cc618a2717c53f0ecd321675d85bd0f15034e07880d291a314e446c48cd919a14e471748cd919a1fd23f7cc850f791d6e239875a8a631fbc298853b0a662342298c8e70a62235a036c187007a01b2767c5e7109d0bbe767888505de20ca767c2f105e620523f7c8010ff214bc3f74ecb867e357435e88f891a7234c3e547b98a821ee2358c5470d611e2e29f878a9cb317642348e589d872c745d7814917cd3ac623483e908493aae23483e913f53aa618a820319561e640dd87ba9d3717444624e938202067a692c6c501ba3492745c61f0c463b223b7c6f50edd3a1e085833a9d0322e431444b5896a1eba73ec25b1a531964694476d8eda118273cc0631cef350c0c74e698ab239a239bc01100261cda735c5cf0ad12aee2ac85e50b591216242862895732aec1ff8ab89cd319543d74da784c6369a730c6850f0e1e343d787470b520b5a6d3c2011b4d39661f484269cab00440904cef815e0482322c64519dd2afe6238401157d32562ec8c949c5b00a401182569c3f024c02e4bdb83ee095a57bcaf716e2055c5f1438387060fea5cdcafd16fa055c5f94b1996322ea40a88ae8963305340a48b18930b26145ed8b6f02ae2bd24c2c985173605445734e1780b6051250cc30514312b960a88ae49c2b009401182c88823104420f85c89beb096c36c4de783ee0b226f2c145012624ea4dcc5bf0b86171c4dc4dd99c3216f41c54dd799ae109a6eac5771c2e070a6e9c24f1b7b176c3014a0984022822069c0a301a536de6fe80d701e20a422b5c5cb0c6615aa6dace211b5f122c1fb85129b570fb402d8da98bc210a26d3c1bb035d36962ed82030465368e32d86ae9b3f0f441d94d798bc238546bc82368a0f0f8c28b85069b3709741748df48e7b18dc39e4d9981ca28326cbc5971bd119762b0865c8d03156434047b38c4e1eca1c8c3c70721364e0a78ec29b1f0f6473e4d8d81be3a4a026c1dd0099362e0728e60928f1a344a340ad878602b26c4ce1f113936061e9847493ab190c4ea498784be261a360c0e70d8135fe03d8e768aff07bc2bf4d7d81c636926b7c1dd1ca935b607280b49acb01d46be4cb783ca32da6aec6bb1b111a860fa86a08ae311142b8451d87a214726acc3db1bb110fe1e8843e9a3f07d46da4d1382020a2205fc0bf1add33260f98e80996707ec6d34cad87ae39e2646c1ef1b55204e0ee8812974f16c472c47ab8bca1eaa5d1c3cd1b312e8603a8d80902307c44084b9f80f635b2231c08708c52a2e29d8c8c9333190c4cc457b8c9e15ea533c0dd1ab915563278554858b198c1624a5f80f235924edc08d1b2d24ce1e589da8b670f3449940b38b6602ca4fcc3cb1991261e0ff8325059d26160a4814d162522e61328da88f77043c66b475f8cb625b239cc32d0f4d0c4e18989708e3707dc68547178742003402e44ed83e2070a274c4e9003a13b2370c3cd087a0ee2350c3d71d51128624984a10c5117d60ba86fc8aeb1d7c2754571830224220dbc0e30da9068e0d181b68a3b16141da44c7811e1114165c17d00dd0a062da8454815b12cc278403980722e7c1df8ba1078e2e941e28ba300360ef42ba8a8b015a2cb409780fd174e10141658281085a11045748033071f3ad46c58064859700e45cf83bf17420f1c5d285f5077a02b459680fd09fe131c5d48575151604bc5d38405078a2e8c00e801b0132023c5b88ae902a238b475a4281805e398c2c78932815b17d401c8b9f077e2e841e38ba5078a2e8c00e801b077a261c4c280ad03ea0b2c385828109fe327c4fc847d098e133404c808f171a2ea45b88ae902a2063419f8357172209fc723428180722e7c1e38ba5003a006c081810117222dc4140835b03190b2e2ba8a8b003a006c69a8283059602d41068dae850300e45cf83c7174a04045b884f7004615d41df8ba1078a2e8c1de814705022ea421e8cad08ea398c28e854c859700e45cf80ad03ea15d454583c7174a0efc5d0801d00360ef44c389851a6a0a0c05a80bb000209b47458dfb03862e9c2b880130352123475540ad8aea2a2c01c8b9f078e2e941e28ba3170602b40818b9104ea18045c682111b4636ca056c039173e0f145d180ad0aea2a2c2fa8039173e007400d801f04221c5c6d18db3071e09b413a804f17221b8c1658727067e091a2bac039173e0f1c5d283bf17420f145d1801d00360ef404a86a10aea327c5d481f503f62e0c5c8812b165a1b04141870b024a2dc4140818e8d8309d405d46a180722e7c1e28ba302662e9c04a85f5078e2e941df8ba1003a006c1de810302022e445b886c10c02) (q (ReplayFast.packedGroup 6 0x294404286d2844307dc07a89eb05820b243008a51044219e452a80e90792006436842218c4a157c2b2860f010a02044d9891d1022325a056c085031d006600c81dd03be275c4ff822101593a3e1b3819e9ae712bc2b08563096e12f452a8a4b149905be1b2816f129213c60468e3a82df051c0a48d73136502b605881f70ef61c2c51386250da626cc07f836f012e326c6f38e8f1ed219a433c8a4d14aa02b452d84f1095e12e44c5816f01ad3da62b2855f03e607142dc86010d3e294474783c114993d9e7948a4c9ecb189430782210522393209ec5c10b6204f46b84e979e8e083402447f7806615842b18d7f1d2e294421684350fee29327b1c94b1499204e10a88129ec304246684f5f80ee020c49e48478646211a7aec5650ac600f405280149153097c445c1ff0f7d20e66a087090319206640c88a91072222a7adc02b005a0b227acc02b005a0b027abc1f70b82188c2d8860f084e129c0498cc09c6f157c2b18e3683ab15842b281d49eab0ed45264f5386ba26ca7a8c1350d393d3e1ee8f489e9b16e42d886031c563d2e0fd8f1c9e9307e478a4f478abe1594793486f923a100c528481990320bd4176886e9e87157c2b081fb1e853d1648c8a27080228ba7a1c3d70b35232646488f89e8302643014f3186aa3cc279fcf3113593cf61ee8f1483a707ac0e94f3b804a00a40cf4f39804e009478a4f3783ca079c4e64f35871a12a2799c5b90b62180a798c35b14210c36186837a9e5f079c04182469e5b105c1d04f2b8abe15940f88d1503893ca62b08563099e0eda792c0971e49185617a861480a717042d880529e1715942b18e2084f309741758278827b04f421049f583de074a4d3c5610ac63c2a4d1c9f5135a269c1a589a28443157c2b282211e4f07c40e24f2582da067a791c6230c1e3c861ea84a69e3f00046b64e5f814e397a602c27304ea301210dc21b117935766ae88629e3b0f6c78a4f1b81ca063278cc09717b534361ec8d0c850316bc1404995932a018a740c6bd10c539e60198e7899b7028c66d4e6d81ea39b24f9c523028907662b281d913e512ee32884ba8b4b11fc28f852085af14ac23c84bb1a0a0b5c3e685a50d510fe6323868b0b820fe4740464f8c9e1aa278bc6190a1e1ab2029c05308511ace19786b29e2b15842af859a8f8f1f1c06785ce930f0bb44c34f138a2e1a62788c587070a367a755c5231d552b7e596814915bd35a658a8bdd02922e720f6c28f03da35a2787c647052a0a440f98a4e9e1b2c2c0a48b909dff0e6425547398bd61ce2754c5db1d5112163458484995f0fa477f41d7995e075a0b0c5090f1a1c1c0b04f0b87a20ed2784c1a70415359e0b28d669e0f17b422748f381da02144794ecb912611921d8c3b1089d3aae72c87cb1d56024c2714ea198da053c5914e9d826610826cac5870b35360e196831c919f114c46787ca8687176c1a186029a4f14b43eb4cef865e0c72632ce2d1a05318e31d867a94970f3c1db452187e615042894395872a1482524c311049e33a247bc24f1b5523d62ed8d2690d3068467747019aa23ae231cc3db1d390c5e197879a862718e418942858baa0fa41cf84690a4610820d6c1ad04d5061e0f58d8280c300cc030406d86ba0d241aa835b067e309c61f8c53030e051c036802700e6024c04d808d1596319c58f8033025a2da4072818f0e121c2c6a08d3500c63ad4750842d10d20ff463183811b2901b60a381f70c02319c042828518d603b40c7870b050604b45b480bb04da0b0407a806c850b040c0fb83dd005d061e19f834906ba309c0c38e2d06920d74613835518a60d6c61f81871e0e1ae407a8bb11496292411483170ffe052458f808d119e17b4037418786920cfc1ad8c3f06aa314c1ae8c2703ee04b45b480e5149629244d4826d062a0a1416484491762028405b82830e161c040c3818e8e0301cc12b444981ae034432f8de084373b2c47a86b911ed061e0a4881b163d01b60c48187028e2ec405080db0046292c524806d04ae176c113821b08922b2c632807d0e0235f2783c34906b630fc07a8bb106ba309c4b9881b163e05244004d2f87d211a421049d59312157c4ea84c313311b9e66582f503661b9c3e24a479d0e34ba3dec647148d14a623c85290f790a2e3d0839f05153ac61c680b1095532563458c949a33176475845cf8b9e3462664c1a91991272630989c89e0b0acc77e472d8b9e34640d9872c9e07040c1644f0187b211d22d4c7870f1a1ebc3a385a905a93bfe234844e9dfb07d41464ee18ba63b8241cc2e910713bee2f58dd29df307c41bd4dc1862206f46e046b18cc60cbc3584d878142361a682c73f19b2341277bc6f51d713bce2f6845299cb17b46724d0f87360f742524d059a1e14224aac3a109551fbe1ea84aa86ff0dfc35dc6b710c9199677a852f0fdd195e1c684aa86ff0dfc4aa455593f213821bfc5d706fe0c3c6ae44bb8e8e1f543a286cd08f214ac35485a30a110ea633289f886ff1adc35d85d711761adc2eb837f062220ca1bfc6b70bae0b8c192864d04be1a144c387430e821d1c3d2872b0e621e5c3ea8885055618c439e827b054623b405080dd1d721bc42c486070efa19bc4788d050bc6195c2aa86a909760dfc1e183a89a0b3bcc54580cc8baf175c682473d8366173c39e4ef58bce14bc3544ef38bce) (ReplayFast.packedGroup 6 0x15c20b1c0f3014e058c06840b98e3e1bb2032c06500ea01e436881d50c02243a032c55f0ac60f5c1d083fd0c46170c2d885650c1e02e436f86eb1d6a1b4471b809903aa1804487806500ce051c351833f0246049c2538237123208f476b8e4b047e242a351c6230c1e067c0918101094d02e62af856307ae0e841fe80b9028e359436885630abe0f5c1d085c10c4638dc0ea8e9108d2185c2dc816302d224b4356813a81731bd42af86230b8616c42b2860f0d461fdc00080330da238dc0ea8123024e129c4818237047a02e476b8e4a8fef1a8c2af856307ae0e841fe86170ac2019437686e90e4e34d402586d10132075448787f71ad6067c01481850b351fde19f824513ea077c48646d1824a2492351c60107c915c62af856313760f4c0ea83a1120e0ff41c7c03300ea0e3a1adc00506b615c44e1869b8abe158c1eb8523074115c6002845b07cb049409483e486b70e8c22d83c1000a14541ad812507c9101e311855f0ac6183c79083a087cb17042af85b10ac6109c1d081231e450d6e1ad807b120e00cc201876d00950d6e28a85c10b72017c22d84530b62183c09886a311aa04c434b89ac848319b443142278b7216c47a4860283ab157c2b183d31e5904ee43386170c4615844fc84e51aa901a60798e98808f029c7124019879e3ca2002c019000a25a402381231365011e0028969017a33440638069008e132c4c581d5000a25a4096812b0212289c48e8ba702761f6a034c019000a25a40638cb3000a25a411380d300d2262a00cc0190c46183c2514227800a25a40528f60844303f414441d5800a25a40a48f5d129106d60518cd082df16c434d4047800a25a4023812b1239011e00289691eba252400c8a5b0b62183c023812d0246289c35189b302a21fdc0638d41174e0bbc773416d81be063a09dc2150426275c7a389fe803300140978968800b001400c8a150162079c0f289ff1eca275a002c00513160064034ca15053a27d44f5400580d2294400c8a1501ce04ec0b686f702de397c4a486d11a6a1c540ea89d704ea02dc04f8005036a389448e8eb5042a21bc5268a2683ab01a4528816f0276006450a80e71cbe25243688d3502da1bdc05886250aca158c30781d504da0a4405b809f002a00dc48e8a591d69075600c80b11eca27fc50a80e70abe15940e4820d048105be039807b010202144a4891d136600d46ef416d80d2294438c816d010e15c44ff81d313d505b60348a510276006450a80e719e504ee1de83c907823d9c52a406980d205bc4d940698032285407380b100d2020c03e807713fe24744a48f650262131c72f8e4b14b6262c6b9814d1b0d01a600c8a1506b6006450a80e700d2065a001c211009236c40018db30da101a600c8a1501ce02c42af85610e1a33c403489d71eca27fc0f38e3d04da0ac433486d5077a32ea034c70b05061b0200cc06902da27fc0b789b301ca020c00c833f03f63c7415f81d51cb627ac11081df141900660b689ff02de26cc04180e500d2116c00c8d350162170c2af85b106ba089c28a8133026a247411b813b104a013c0248db10c6e0f942e68406844f188c30784aa82df02c4311860f025212aa0b6c60100d104f6201804e80d301a4799413b8abe159410682111aea275a034c0190e2a07544f585711a6a04ec4a4813d123a00cc03489b3009208347a3816d13ad01a609d8949027a247401980190e2a07544f5857100d234d40728e9713ae077436a870d031e053c51e814702de26c44c5413d83ee024c09e836b044e095a09ec5650abe20444eb81d513d6006438a8a271ade083401b813c8d4f0dbc78c413d8b8216c474e8e1e8277006438a81d513d615c414186a713ae04ec4d980e5027a00d4668809f0286289c391c277016d050e2e085b1044e050c2108d70827b07544f580190e2a15c435389d7027626cc69a891d027a289c1b58723041a33ec52cc86f149b04d452c4723811a2f6a353c1f70032157c2b28c87038a2044136820d123a36c406e8e5f131504ee00c871503aa27ac4eb813b123a05b60938a27027b08546b7413b827604f40b68a268ae329442af8565010e01ec040808513fe252448e89b30276204409e8a2713ae05b61068d6e80d30ef40b6401983aa02c44f580691316037400c82210da215c452880810d4e24722b8c9eb00d2262c06e801904421b4403983db0ae2247403f807d13fe26cc0fb80ff005d1a9e312855f0aca021c04289ff136607dc408813b01fe0dbc64d457193d601a44c580dd00321bfc11086d10142185c312861d0ac2183c11e8a551c82252c5268d7d054228f40b789ff010604944d94221877a05b4110823d83f619e478e4221877a185c312861d0ac2183c52a83c31c823d8a0b6c55f0ac215c452840698dd2088451e806913fe05b407a83651b2e379a0b6c5610ac6009c046809b01262524528891d174210b42188f5480d3088451e823d00e601fc0418079123a26cc4a4803502da01a211ec9eb03be088451e80f5047a1a9c36880e5136605b474746a7877a07ec33e423d93d6077c3918025004e08f479982451d8e3d4a2b8c3c914aa19e473f422193d61c8c11089ff03be15c45288087068e09122b8c9eb044227fc0ef85b906361c8c30b86af068e219c3538a5b0ae2252403c824484431c2c110836f06d626cc51380e50c02))) (q (ReplayFast.packedGroup 6 0x110403544378d1a098470042358af208d421b45358a6a14ec3f9469b8c76129a10dcd5d043519060bb89b08c1b33140cb45cf81c603322b8cbd515ea10c45e9456f899e36b400883b68523191c1b2828d052207c40d481c48a0f37941bb44ef8c6e33d2272c3330f35135e2018c28884f09dc13a8ab4883b191c6414407864a0bb445443e586020dda1c7c52b0f050d6e2ea857686a3155c6a3434d84262fda122c5d10a0d08fe2008eb4847b2ef413b8bcc842f189c25541d38c16186425541b59c4614120cacb911862052c5e641718ba6222a0b4c5cf05d2085a0a1ceb508621db2026c3cb1229011e3c084ea806b07e40174017808e005c3008e48802f011c042807300060e340b4804d028600d40e98a2f13da005c2b2855f10222774001838d0b8216c4713896f1ade083474e805c802f02140b480030aca011c2af881113ba01340e989ed006a334404f838d0286005c03987190dee05c44c782a11c7629020b8ca2f036a1c8c4b741698c02011a032c65304be0b5a023c08302d2011c0998a06808f05a47af8515006a00166688003071a188c30780bd0955000e0018005032a075411f8169008e03940c4823d02e2000c00280650936125411f8169008e039420383fd0506012c05d891304da09d471e890a847b019411e8194809734d4141804a832b08fc7994047847e001403284950936101c1fe83d5000615844b08083008e27e43da8e391e5210b427a897512ae053406f8f4312c611a41ab896f032a224c22f4047800a019424a849b080e0ff4001823f12c2020c4b5824512de0f0423387730e2616c42e08427069a065c06f804712ad0d3600280650936000c11f835d12c10916001823f000a019424d89610106125420383fd0abe15940ea8903047a258c0758357032e1c2c69a804f041a084476b895c847f001403284950936101c2e085b1047e1804213423f8262024c002806507aa1c6c0028065047e000c07285650abe204424d8e4b01760a0c385809303aa0d34042804d048a00d46ed8190869b0014032823f000603942b2855f1022126c72580bb05061c2c7988196848b285c1a68a2e847f0014032849b012607541ea800312de259c042823f01ee3ca438d802f12d6258c0ed83c101d60d34506423f800a019424d8957047e258c0e9829d12bd08fe002806501260f5438d4065800a1a6c03241d98e12063a0dbc147135d012e78f804a820f07ec67b40658c46183c253812b0c46158c002855f14c238f430784a701860f5c1d080030b8216c4213860102d2041c50189cd01da27d403281dd13c901961eb86011406158472d8e4112fa1ed40328a0082e31c2c7158196820f188c30784a70186396c00283d70abe158c1d086230c1e129c0618a611c7a16c42e0842703b205c4001860102d20ff42b08e41020e1ed40db89df0422013c37187270add089e1ab8f2e83b3180479b81e303be273c3ad89ca836f06dc108897b00ca27620dbc60d009e0f0c69a898d0e16065c0c7835102923d74096894482e300141eb85b10abe158c1d085c1084e188c530860f094e05c44944065878601920b8c601121e38f448581e3000603b40b4812d12320d441078d1c82d70d5c5064169810601f4487410781da037c4c9406589723872026c0851299000e0268005000624d4032855f0ac60f4c1d0808f08d2041c037413b83f63302032c5c10abe16c42b183d7044e01941d084fd092a109c0448d9680cb157c2b183d707420ff411386691376185c2dc85b10c1e26fc33d83c90c0602347ab8d97083a036c48384f30102345a001c00500ca04ec11e84950936101c1ea860103aa026430b86230abe15840b88d130b361a8423481db000627e40b5816909c905ae0b5806e82e302640808d9680cb00140b883d70b82188c2af85b10ac6183c1d08dc50a4601920b8c6230c1e38dc09184a6800724c447f893f127a24e407386c104ea01fc6a8800282d305c40374065826e109a026c00500ca06dc002804d07c904ee2d8855f0ac60f541d085c1092a0494213404d800a048c78586231c6e183c253835b07a610b4080856113f2185c0268527027613943af84fe809b188c71b860f094e0d6c1e9809903aa188c30784a70202157c2b183a107fa158421689f90b8618942b2802f03b60e3c19f84ad02d2049c5248d77039201341b389f51c9607644828913053a24320ecc0751d6a1b7c37186f50e4e0764122896083b33ae405d80e71301013621686170ac20c742a881d9047e25d451d89e30066085413b804c82d3051c0b4823f141600cc52f438f820e067a1adc1011cb508fe4908435125906de2b0842d13f226dc21884351376271c2af856307a60e841fe81d5120e3ad436f86f51c6e188c30781b712b2129c75c8e8d12ed06de6a281d5120e01d41e9849b137e0f0c11f8977097206dc07181db09de19a478a423f8186396a032c0050c46157c2b085630c1e019411f89b713f20f2c1d083fd06b6075421e8907138e35940ab810712ee3ca466d8dc486b7157c2b183cb074215843da89f900be16e42e086230c1e115471c84d712ee0d6c713864086b70ff42e085b1120e109c75a849f0dbe3bdc4ac423f800a157c2b1823f07a607541d083fd06b60e3c490435b8abe158c1e983a10ac211a44fc4107820e3d8211fc3e500090196002835b00ca) (q (ReplayFast.packedGroup 6 0x79c1398a2695632ac45c08277172108f611e827304ea2efa558c27304ea2e0a2ddcb0d02962b9a2bbc6470b5e16ec13f8576955f00cc6bf4aad81ce039406e8b6e95530f141c94aa181022a82553c7ef005d2a8603a8ae0952f2a5c03e8085155d2a5e54b8081178d297e52f8af300ea2a5a54acafb0fe62f92547c149029a2c2253cc0eb01be2caa53bcdcd1275118e5cf8463160d1836072860c9417031c5058ce694eb2bcc5b681571795297e03e807714f1296e1fe8eb494b322ac28b88b294ab2cfc599814915c129461a98940949b2cac59d814915b929060f38a26947b22ec176882294770dec080819d005d278e07289e2944f039c6ee82b0944706fc6694a1780f22bea50ac3cb005d282e0f98294940708440274a0180f201fc53a49ff870e12aa380c0330e0127ae45c8015034a0a524f2c1491529278e07480dd16f5018e41c806293bf037c0768b3493b3039405d8cc50db9275e05380d493ab05dc670460d8c1a02ea4e7ce5d109527362ec8d2e8feb1fd444349cb89fe12bc4e3ca671ac63ae24dfc0f709fd193e159864e93731a24345854e936f088c70f472d84e609dc5fc416984ba0ba40b48edd0e59211e4238b0514f20854580469f88b626dc34f8c6e936f100c1ff8acc936735ac0cf81010cf51c063808048935f01dc58b40ff81fe026431c41c3834e070a4ccc5c10b72114a4c9c5731d9a32b24c7c09507a63a8a4c6c0ed1a7d262e2b98cc908fa18a24adc1030c7108960d2895b07ae15cc4a9822519ae3a12289c47f07e6147c28949818556218a407c80f100925f6065882a92f72fac2028a9e90ff21fc416497790aa14ac42c48e7879213ca1a6c34d1002238429688e692eb15cc6fd496f8c0202641bc496983de00ba48ec17f0a9d246e2ef888291a3246c48e487f8a5620aa3fac87f0a5621f21a6c34d11a21fe21a6c5330fe9083e563834d041e0854559434d869a2aa248ecc0104222b0a423c91d1606084453d47ad8f5a211c40047ad864a1eb2407c325101d1f76433832510851eb619487dc8ddb356c6ab44f989f21bb477445e397fe30c413a8b5887f3098c0e2416b83ce05aa1fbc3f707f115ee314852589460e34001448d80460b02190c32104b61a0c23c80cb0f5a1cbc69e43038a4a0c0c31f435192a61624649429f83ea07ec149426f90ce11f442a851f10b2148c426852b12de147c29184770a4a23a44ba896910c60a7c31a86510ba20e3c3eb82e305ea0bac3c48787019e09bc2c8848d0c32184433d8d11114220bc15f85970406176c1248133046d09be1378350853f194443f88790a5616442c587d71102220c3c487870d9a18cc2f18e690f4a1f4c354829f0af525d64bb8627092225a4431897512de147c29288e908ee148c35c88b31156162c2958591116e1f5c68887890f0e1b3431987a51cd21f4c2bd829f0bbd25de313849112d2218c4ba896f08fa1ae44584975861e32024b7c52510c925ae12e835092d3149435d49618a5623923f7c7ef094d257e27a886292bb080475f49598306336a4abc1f703e608c24a6c28f04c60742454c3a10c86129a2d1c0e3078612e427545a1810e119a281c5a30b42140a033c43300cd1a0603a8e7700c119c630d868b115219c44cc464f86e619160f8828e8193194c32f84f5124e11f415382a301921a022efc5e30c9d017601d805c860b0c1410182610c8a177c0e0812b0471160e2c18c9292930fa4708808d0f6a114a49fc5d50c0524f6196879a927306740cd8d96926b196c33d49318c6a0e3a494cd6f04ee1c6437b88248d3f31d42008ad489af176c6f7436382460d8a20ec41d09ae30b42008c2a89af101426b441d95622abc1ff8aac86c7049c0b38363122a24a404b8099004e1a7c0948931083a0cca498c9150c0617642c88ed70026098c1d08cb90cf21292494c127125124b631982f3048924a63238d970576040465c89258c3619ea1b1c3630246320430d863d124304040ce8d96923b084c1078a769237084c1078aa6922b17ac19d4045808a0fea32bc6230cae000a483c8db120d244e3448eba8c431884134826704063392479c3d91a011b8e1e488f28ba703fc371404b80fa012a203c5d3080d05b603e816c85af194416b440f81d6103a454c64313a91b9e31a86e68b8b1714454411f8086047a0b4c1ff02d109e631a8278921f0da4792490d8b7a3c42394c2e90e51242e3238c98904b037441246d181fe1b4229dc08f0a7515be1e7856e80c301d403049078c8e288a147c647051d0a56323829482cb059470649058c8e347a481c24f05fe369247fc17d1dbd234e0098dd8915316dc4dc48938c8e36da396c6370e591ca631b872883ab07546c7488b87ba07e4696486f9afe350c2bc4825814202da408c47d09ea1a6a3fbcae308622dda3f9c14f02aa2de23b6c60b0c2213823adcaa117de10045f64727951e100c5da4723829e052c578471f87ae0e7c2cd411f840e047a376c7cb08d217641f485ed0ac615840018ea7071a114c68c8e111c9d13e63e581f908d217b41f48901089e234c04683d1193e183c31186171e2a13e448d84de88431f2c0fc84690bb217b41f48e590842024c1c68003199e095a375c0a718fa1bf2149c64705251b8e723819e8da30dbc68144d981ea034406b84d91bc11a8e1be83bf072515e60a8818e8a77) (ReplayFast.packedGroup 6 0x1f9c19c8553064e111410d8bdd162a0524287869b01a62e72328c10d00c9179e45d889105ca0bb416b882285730aec15c45ad88e611c4017452980563612210c20100290ee63458cde80cb0ee4032842116923184281c10b069910861dc80650842140c424835516922fca281cd5310fe0bcc6a6442188420ee403288e90a061bb42a58a7317e60d5445888b3117a22ec45588af0fae11e432886910f0e19943d7831b04b228d2281c5db0c423a1c51a44bb812a0172210c3b900ca23a421086ed0a962fcc5398c6106aa22bc45888b3117a22ec29483e70bce194423c86950d221e243c386650b5a1ebc18d81fd19450ee625d83b911921ae452c43b980ca1b3428184210a96317c5f1821b0cd20ff43d88c5b08e21e1445888af0b1622dc1dc83a718ad1e165f1835d0c023092366c4210dd912ee25d80650a06237c47288c707c62d2410d88f90a5611e445d8be306921b3225dc8f911be2394295865108f222ec28180650842152c46a8be307ce0d2425d45038d2e237c47288bb11f211e44b08503118e0f8c10d83410d9b142436687d30b16177c478450391be23e4328896111ca11e445d80650682108446a83e709771e1477a431f82fe286216bca61018e189c2418481028a0a5401b8af080cb140c16b806517c212ec1a4833518a1019628184bb139e237c45288e511f20c7c03249cf8436140c25d86b91192031c53084a5028a189c1cd805919ce282c15d802e897722c445e88911166273c25d8c1885af212416b8b7d114d0b5e3e788df110a239447c825d063e0b5a3e7c6b910cd140e10d8ba70a060d541a0833517cd140e47488b11166224445e88bb1aa6273c23c86510d22097c28186a90b221f3c67f8d10974f2e9c34b834111be2294472806511f12e9e1728a59112222ec17680c71c2e208a5d0c96111f12e7e6c488a685cb0b945cf889105d621ca172c8a5110a0b9445d4b9f85ce0bc44364b8b8d6e1ffa5bfcb8b11492bfe57f815516fd2e6e0478f00919f17b423488ce971f11cc04e441b8836180a5c5c37f11f11f96400837f0fc92e1e2f48e3e9643000c1c6805b16411f463e7872b0fa2033c0d9827d8ada3ac413e4ae595ca22525c1c5eb1b792d9e23a8cd71cc510e66a58ae1014e10e257ecb6717ce36345d74aef95de2bf46844aef95de052c0a48b1c95df2ebc0a78aee966f2ee40a58c6695db2bb459b44598bda1162559c08300fa2aca54ec3d515392e065838d0d0c0501b60368be896fb1ae44524b6d849634522dac5b50b7a180a206c40d0c050ae615c802e96b704046814b1997362d6c5dd814916452bde30383ac819b1c24385877d1a6a364406646218c4a18822bcc0770af121be042886e85230d8414841438782050a501c0e516d9266658c8af6827b020409e453580fe280a033c07b00cd14be29785348b8326642e0476589021d924efc0e513bd264e0fa8992834707740d14b7787d63b4a4e4c5ed195d1bae0ba86ea921f03cc48745e58c4e272211ac5e50469050e040814296db01f473c4b698d1a3af2207c70d081d2d6e0a6815115dd2b5e7508bf28b8317042dc845495a70a6c14c8b8a9523171c0d78cdc90ff21fc41a4a558c8637aa4bdca5518f22b642008c7280970a0c75c804b1521238e46e88e311dd1d6e4bd875a95732ae420184051881295652a8ad307fe2b5a52ac403080a31c24bdca5512f52d5e5f98bf108062a8a5a4c10b022e153a19bc2dd066d2d1e0f88a8e967f2d7c5ab827116912b9644e851711492a3e1fc81ca94eb023c37e4a5f856e0dea528c32f06f121c6528887082f705ec4d24413882605124a0c94114e928065008a5e92832a3c5728b8e90e321c44a04a9d87b2108a52ac40307fe2a720e1c1c30b911d363a686fa8d83295475c86c117292b563558ad494df219442c8517109923164628d9b1129285e188814487db0fb45374a0181062802212c495084922b62f0823688c7118c50b488d90460bd4439487186aa0d3c5e04035812600d2410c871115a22346cd8820967b022c74941b588f206d2574c14b029e2ba257ecb7d02aa2bf259dc47f0a412ce63f7822a964316c42e0842887f30fe465c4b1b99ae33e457d43f987f20a3258bc0a31ddd2c3663c814d176d2bc60dd80148ed30f045788eaf02922c82114c2290ed12c260168dce960f07e469949999c722662580c3e91b5125562d885c3047108ae23f8daf1312255210ec21d04561722556c5b5191116be2d78ed494f329e455643a187aa0e820e4c1a703911d963218efe8e6f1d9417788ba845f2e4461882a11811087e117821e891f123c39b83a095f70054669838a847b08f459c8b3b04e22cf254fcafb153e2d6c13a8c0095f72a7c1398271168d2a7e5fd8b5304ee30d21b8c31106e12a5e54b8a9e95e7052c0a48b1a95e30f041e28bb2955b2ab459280e116751b0675c86c1170d2a5e0418a96953f2a5c043807f153d2bb60a58b6895c3003472a4ad585ba18a232bc60f0cad1fe614d82a118191fa63f48ad50ff1085e309821695ab145c3ff4acd890611fc76843b5876a1cde2b1873681773ae405d47f395da1fcc5d543f188a20fc41db4ac3810a2b0a231c08308c526be04289ae942f285c23140bb956202ea53cc0e514f1285e0438a16958f015c017416d829a05b252cca5911752b0e1e28a0c944f))))) (q (q (q (ReplayFast.packedGroup 6 0x31dc0698ad917e631840c8817d139e206c6dd8c2f12d62c341098e5718e501de63d8bf301da01da121cb1913aa2b5a03bc14517e63184085833f1ca22c8c03b81970e1e1c94121817d0a0e275458c4243867e08341278243185d0a165b58c7b01da318419f8e51164601dc306819704e61c2c62582831bfa3ae45dd41218242031c142432795462794540428580ca016408b810b024204ac53785d91cb2044c087868d00e20a142118dd704ce030c2ff839b09422e3c6f48327005d0a1602c811702160484537847308e20a144008b8b018637a44314285850a0164085812101a6018c0898117025629bc72c807113320fcc23884730bb2043c06187b30b5a37a4431833908522d9c1ef839d1c350fce76c88f8873b0c6c76786490d521f3466c869711be382447243398d1a1284193c58f0ccd0b5e4168517104d0b5658f8bb102922fa2157ce8508b10a16090812b00b201940c8c20311ed048602c810b00ca045c031833f028a048462f8be316c206441428c5b0fb2105c252428581da02141e4860d032e3664385870d0506351475c88e717520abc6fe8c3a83230514085805b19c21fa4728899882fb1ffc3ed82f50fc5048634b886482130f44228405982fa01940848a61018e189c252814519ce282c1cd805912c104260be81210c8e298406383390c4e22bc14a8109144505f6090832705d20b5c0be8b9f0fea21fc12e81ff05aa1d0c067887f0dda27341c6856d050a238a0bec065067e0484174806317c60e740a381910e1a3514385875318be03b463082d707fa0c9c474851b0a320fcc0be88631a7613cc2c58c5507861ed462b417d85d228e431686b711c2229c46b888708f2192c1f3825d0f5e05f21f9c42d08d21b8c62d439d8242018c174839c85af0484174832700c60b5c5cf87f510fe09740ff82d50e8e1f241f98ccb1a990fce090832700c60b5c4bb88c885af0ba45378c6082430b5c03288b702420c9c031806507e629bc19f814717c206443878725041a093c2218c2287e70fcc2298b9f0fea0bac5d04453828e29bc5f9833f03221c3c392820d049e30bc221c0830485048619380650242352c02d85e1028a02940618cd711e2375c41d82488243093c2ed81210c862112193c10d064d0fce46f889b05d621f21cec7ad067a314a193c06300ca0cfc23f897907e60c9c22f8ded05d2317c5f180ed0886190c4f484a712660e7409580d30186315c2568ab31752247c2d1444392f22624229844310c5117e46688e1100214dc46b44538bce165c742444385d21aec45388f9106a221c47783cb03fe09740d98eda864f25e44c48daf049e2ab46da812b1b8237dc25240638c7e018a0bec7870a1102c640d837680c7019419380b1067e152c216854f028e2d2448e8a3502fa1f746348be7163a03b403b806300662b240958afc87731aec4334327864e045c6f682e9021a02c43d6833d18a10c9e058810d0aa60ee41008e2100ca04342a9832710c6093c08b8ded0cca0dec73688d51ca21eb419e8ec30fc90f2e2e58e9a864f17b43c28dd2816302c42a5854f064e05145a4891d0886019406380c305d210b40a3833f06ee12b43ee846d17ba313c3718c4c8163110c193845f169237b40a280c3021a154c28880b100ca17b42568865103611b422983cb0bce27a4431864309761adc36588350e5223ba22fc10d16921f84032444385ae0c9c0a280a500ca110c12788f114dd110e193810d0aa6019412783b90402388433288d506f50c9e01b8b490256110c193854f0a96247451a817d08be1714530861f0c4e334c14a81bf034e3b2419c45c588be0ba40a387dd17ba2e745ac89af1b1912ee44286b7110d117e03285ed1ba50ba622f82e905ea207a22fc88510da1046176881485d320cc17488a4864f04ac4028863021a2d244578643094a37b42a9842d0a221a2c280844300ca0cfc2f684bb0d2a0ff402c841f082214643c987530ec21c2c37e85c508be0eec2c78a1501b60c9c5ef89af032d0c9e40c83270d2e1b2c41988ed1b36221225dc05b00ae0ee402685c488872d2403284430a961e14234886311920dfc5724443821a154c221868b1692019423484bb0fc103be07180ef16dd292607580df172d17fe061839b095912ee2ff824f097528d60bc854e939f051c0698b18831b037c0c6496b9b8e01324b0c2b5005d1bd637a80b492af186425148f18bc22ab46748429040a080467c48d5849e176c3cf823712ae08040e348b7849e176c02d8a49028a2ab41028201014a33e42144121824222be56684a688b3013422c48458bb62b846fb84a5024304ac0528237040a048241dc3d30851110e2218552900b11fc34d47e7986e304414e8ba48fc30cf41bb47d9812a24da3e9c0e116f51f3e31e861b19011ec61e983cd071500ee2e4803b1e111e16236846f191e1b36300837a864f1b34193883b05ea2012193c2eb05da0c9c3ec46cd908a0c9c3f04695828a12946b8804d08a51996321839913d1149630786230a49019631f80648ca31a144b5433994c2031c24084a514ca24ea032c065022e0ce22f3c63b13d10ce619c87cf10c90ce603285e70ca2043445e88b111221f9c19385390672314a328c5e7117a224432887e70672154c3328327085a2f746278c4d01da02141e48ecb032d1a4635b88628ccb01942f388bd1122) (q (ReplayFast.packedGroup 6 0x32c22e1c0030b9113ce001862886b7191c0df835a86fb0df41d6440998d62ec41e484f308123ae22e0c399038916e617e87bc8b63053c5c9456580061a2456a45618c5a0bb4122411b9c36046a2afc633048914e646585390fd9123e2ef88a288d7031408244198c6a18cc43a434b950e2de42008b74867327ac6d3432195da2d0a17fc61312490abe48082ae850b3b9444940358a4600d210cc5db0c41064617f819082130864084421f803e1da20b7c3d5091d04fe32c832080a711ac4a4403584ca179200cc34b144d005e04281968007000c09f81230cad001657b86c8800704fc001838d002e014c0024017806a0a1409f86570032088400b8f4f043e39840b78f4d18fe29640968338803310641424017827e0a1432b80fd027e270c00b80350abe15847a7821f07ba15945038e7f12d2076c50d8e3313e203ac4ce813f00060efc53180190fc5159601a8f3c883300d42dc85b11e9e180a19cc0351e961b3210fc0351e7105062eb821a827f106430081290b62183c0a0869d0832050446d85650b820cfc01a85b90c4a3d3c6e989f506723d1c09f828f05d2087a2e0c5650282236c20c80350c4a3d3c19c813f0b82339c72645c18c4a0a3c4aa82e51e7e18522b2c4190282236c01a8003071a16e43118f4f1e92159419f8dd313ea3d1c19c813f043e32fc174421f935a005c10f4565806a000c1c68623197e39120a0c419028200d47a783388ac7026c1ec871a883304bc20c85b10c1e3d4220cc129026a0ce401a855f0ac20f7478a8e7f004a2c24291803506f61d4c226821a843f1e4c001838d1e8a1ebc20c87b3032e1c3c3b08467043d10660108a0d0ee6119c4dd4035806a048c20c865682e30bb40b84419825200d2119c8c5104d00d6119860f0fb207e4300828507ba1f942d8869d0b72158c20c865701fa2e045b684ad006a17044d388db0e6e18722b1c62519720a3c07e8f2a88330a1427e82331c9a183c3ec81f90c020a141ee87e50b621a742dc8d9717022db425680730b82269c3f4812f1c96236c39b89ad12ce28444e987db03ca34e2119c7e50c4a158c20c87d904660a3c2af85650fa108ce3f287d9046510663f287d91346170c2d885631e66106411b86250abe1594307869d06f63b5c14786148467268c2e185b10c1e1a741bd8e3d046618522b1c7f50fca16c4307869d050a19e4715837b025e13d42b18f0b14b1158e2b182848c2b157c43988bb116a185441145639386158c50347f58fca0a1431286791c560dec65c8e3d1c9621ca3f4c003077e0f1452e47e5825a04d432b4563800615842b18a4b14c60efc00b8679143603ac0f38cb513ea051c4f88a710fc70a744cb47db81ca03ac4b147d98cf20a123e9c2e9056e28f44484285850a0ce23e8cb211dad1f062a683310a951876001838d1e8a28bc48c8945028628aa142c61d025e0a123d9c99b03ba267a3d7c9ad01da28ca3c9c003078a0f1c534478583ea0a3a10fc9ed03ba277201dc21f00750d461a888b9051d1d4e2dc85b11cc2180a396c47f147e163a394c58908ad1bce2da8ef28dcf17ac49f466593721992371c6890bd610362ec840d0b911aee12a81208d5316b42694695835626f2345ccd3094d19de3458ca68ccf17546ea46658a9e1f042a946498bda172421d86028c7f0f041d589ef08c9187e7868bcc858f00ac01682c688af115c301461794ae0f5c25240ef81de29243e98bd68c23153476285508bff34641f487b5119d179e584857c8a4b182c29243b98772218a2aac58b0cbe11f473284f50aa916863b985a08af705fc170422f8af608bc5ce829d181d17761cf86430951135641986911069134e2db86f2850317b41408602876b135426983b48947138402684a28af708bc14d829917110ea623e857b09460ea426e45d38ff22b4c5cc45c5898a294a156c863055a0aac43942a196562d2c1508b508b5311f427044df83c6079c0ef8bf481f703ec0c944cd8f6211d21f8c9df07e11316305861109bd10ae26684c487e3278c1f880e3164903be07680ee872f0e5c21545958e5a2d141388b508b27164c61b43a784b60e9a1dac3d10769164e5ae82751805163e23f84a6891b009424644b581d22cb20e1cdfb03ea17740e144b1896212d22b6c6370fa105a60b48d9a845b0e7c3d0822d160114de1a48bca82d30c6c0b445078c8e141a292c6190951141e15c867a854b097c60c8d1b05490e161c28044897712ec28445038c6a09121d3c2ab0dcd08d61d3823489771a142d442858c2e0a12238c6350c66220222cc6bd112111565c3860288a7081c13381ae88a330fc2288bb0884b383c2ec842488a30a7460b444399ba2bea214ca4b0f6a27fa213c3dd1b850fc64ef89e316810e761b385d28673183c3118f3500050a1630786250c4615ea121ca85084e2a920bec1f5151d04862ca8593005d04260d38f2680ef04242f684550b160fc2032c59111a9018e0a88a0280b319dc3398628809f149431f8059009e045c281404f80b20194031833f021604846308bf318f603b4142807707fa090c09580d315b22eec03e81970e1634d475a804f16460834109817d185e052c2788c6c84873184085814500b605f47288242850b031c5f9810b050a051203bcc7b17e603b4089810b067e01dc09580d315b22eec03e81970e161c3469a8d450b46) (ReplayFast.packedGroup 6 0x2bc7684351894e37e4252428b8a0e00ac6cb4257818e125a006c63b0a9a11f427a89270b16136419984e10c7a0ed2004c00d001201446f7422d8a5237c2110c3db1ba507d607f84d2834317ac3f640a5860e098434481a1014a198c31241a18bd6098432385d90d12180c3e583db08e608b40fa87671d8a198c4a387930bca0cb42e1841b0dc6105424381a119aa2ab41ad822106a20a3c2c38cba844307ec527813b028907d62f587cb0bb2180c1ed8473045a1a241108973063a341c3d38e1b0c32372c0d081f51cfe2ddc08f801502321842110c5eb0f96176430183db08e608b4130864706620cb412b8c9d044207d409d85dd1cfd07d61308cb9051e07d406085ac8443128c1108cb884af17ac3e585d90c060f6c239822d0c3225b4287828a845b098432386890cb61d7c3cd89070a0e130c28787c0814b098432385d907760cc4052865b0ebe241c1f6850f045902961dd86470bb217ac34482df0342195c2e183eb014a198448680af018e27aa052c6890bd6176416f85c307d6068401d82611d5238b46f38cb9051e02940f8801504ae06fc013859a87771e6c4b9810b022e0a2e2ec86890a9a0fb43d983070d12195c10383d10bd61cdc3e585d9051619842ff813307750a2e13086470d12360c4a585890fd108b6344865b0ebe162c2a6859712961eca0e1c3e90be61a243d0822d0516070a2e4c14d15f117162f585c28b7b145c770453983321f7a295c5170c0914860c184d889b7372452984a509b6190c02644c58d7a212225fc6bd10c9128e5848f02894317ac34e4497892e030c7148c628023176431d875f0cb61a242a683ed00221eca230c0eb02d7020c0b54439952a2bcc3f944238c36294c4ac847d09450e6632180150732199a20fc265197110063058956842b085449443a98bda38c21cbc3db12d102d620184610ede02d2126cda11d6d06a621e893280bb01742ea87168287100c0a140f997a22a642008bd48017080c185868d00b6045c343879903e20e5c0d48e1b0216107c39b85230016093419683690aa205140618cdb005e2a7402784c50751002e291841f0616080c3cc868703e2016c346800b082a10e425280c30b59002e291830b02161a1c02d84230736002c36885208017016c2918423072e002c101830b0216043c2f0841f0b921cdc343868d1036386c3cc81a9022e0ff410680f90aa20fb435584af0a66128430e82ad13e6243c68180db097e2e546238c3516a639cc3a68eb8897f12fc5cc8a8917222b9c75b85f11ce512fe25f8b1116aa2af403d8700897f0f24275877b0efe0a0c3b08eb908ce2a8454140f980b6148c211839b07fa1484091890f16b6340c6e485c501f2318c49982ad097d14860a280c316d912fe6248ac11626050c62240f98a4e148c06189f316b603e46e486ad0a5510e62918a9d11e603f469689f2886715ac43a441f8b7a107c29189fa883f17e4343439780b60c2c1018d790f763334343810f022600542fc83968493148c12488f0882317dc10e43b780fa39ba151c3dd005e07ec77e403b865e1f7c1b283b71d8200ec4324291854619ac25f428d81961f6201dc291065e00ec146851f05210a366428ce080770a441b0832f06d200ec2d287b713321a5c28f8b18807700ec148843306ca0d8419783690a821edc12784110c3e2604420403b8bd60cbc1b4836106ca0a4421c87b7065a1a243c58285049e095429086ab0a3e11fc67380c707ee085c146893b028a107c01d452192da266430d8697197204bc58c44398f72186c30c8cb9025e1482148c68f065e0cb434485eb0a7210cc18d8c190e821cc412f836506c20da4431864d09e20a4458582a302922f32148c32d065e218c2f5836106d21a24155843913321aac1488840887317f421c4539849e0d941b082e919ce186c148441185d61042148c24f0c8e031c14885d50ed10ede32d83b68a5f2c6434b899889df07ac2974433865a210a1dbc185136a12b2135c9b3012e3d02008c58b0bd6165c3cd875f0d12111c1db894b0b86004400982db04d5018e219806285eb0bd427742318c46036209bcf0503ea04dc11844858cbe1212020ca1f008201c2299c65f0c7611f4279452f83d2253205cc0b900c108de5b685db04060c2c6d2823703ea2b1a07cc0f901e617121cac111072a10861028420882b105420585c28a571fc429c87f10a5e14ac29987ea8feb080c18581331b551fb62ed8caa8fd338b47938de7051d1f962ab8637027d0ec666e83b100291f8e2e885cb11851f6e18387bc8fb3193469840418082170a32ac47b072108d632a8234861b093c18647d19dda18a229cc52f0a7119de1b2836b05c1000e0018676881b000c20646e380061b8a2ffc0030bfd199600186648c93000c32441c38006070a215c0030855016600180588f67000c467421d8006087201dc003007510e600184388837000c20d4229800608a23d7c0031bc515de0018576844b000c11247a98006262a02ec00300b9136600184d88f27000c489448580061212224c00308911da600188688ea7000c67247378006333a0d0c00303411a760018c948943000c250465780063b22057c003015d09fe001827e8c53000c705462580063482311c0031bc118860018dd08c3b000c6df46158006253a307c0030f5117960018ca08987000c26145c98006))) (q (ReplayFast.packedGroup 6 0x260c05080a30aba156c0c787090efa1b0c533803300f6250a049c0a30e26020c0c740478146011a010ca2d079200144c180210292052c4a18a21025e13c451b89f70256245c20185a1010501ee00d8a25000a260c25784b9191628a2010c0211459019e2ad855909720eb2010c085079200843ef818909ce006c51280051306127c4c684af0972013c51485491265008604283c9000a260c51c84b71319006e0108a310aae156c00d83c70725008600d855b0aae0e4c033807b145a0084031c00500c6260a010c02112ca01ec51683d9000a260c0498a0f020619e44e540938042259400d80051306155c35189c714520a74257895113cd01ee2ad855700362aa2010c01b0ab6155c1c9801f078a0efc5168a290042019e04f89aa804300144c1802100c705240a68943098e28e2010c3dd0042250c0478092804303f41ee80051306019c2ae8559012a245c01089e70172073a010c46f0155006e00289830ea21c743ac8d410e161bec03189ab00420ef400d83c7078a0efc5188a2d145201ec4b28093011e02544a1891702920182055c51d0026323203dc005130615742ad80a100f61b0c0a38149006214ec4a14093800a260c07e8067827625a4033407b800a260c4128f1b04da0aa46598a0e8043018c4d580f712ca035407b89650eb2018c4d58083015628c438e870b000a260c051802103b601ec4fb81e703c6283c4e88679050e390c19f818c80f700144c180a30eb200840ed80ab146203dc4b280fd0ea2181c2ad855911e628b403d8943011a3ab4514842f075628e421682ca80f702ac51880f712ca03f43aa86df0ea2181c07f8a2900f6024c11f891681ff156c2ac8431075503de3ac86fb000a260c0518db8810700144c180a30292052c4a18a2109e227dc041802103be078c4f381e913a102ae03189ab0eb21bec0028983015625940508d6c81ab01f409589168157018c4d587550f221c743bd870b014604bc0958a37122e101403e81970a361af469d407b8eb2028c1e78ead03b6008403d808712862c1c4fb409f800a260c1e383c5146228b40808099072e03fc033c9e7053a283a031c7590df600144c181231d722592002c16300c605e451c817512860014512806714620f1c4d580a30b521c74385857880cf03dc4eb84af0996133c51c8a29000a28941df855906fa1d3c03189ab02ea05dc4a18a21086a364a031c0631cce28c2031c005144a028c1e385a90e3a1dec27584af19c10016033806313ee00145168087014626c47338ce1141e28c425781e707921b5c079406780c627dc0028a2d010e028c0a3816302ea05dc0bc89ab1286288451c83451072019a002c181000a28c473380051462027c054c49b12c9027e0548a2900c627dc04180051462028c0a3818f0e12181c07b855b0ab2362c04f80d51d1a05d42578a39128610d41d740a9800a28c407b83d311fa36b4267856f015602a432e400580c627dc0b1814f122203d450781e71356020c05181831286069451480050966143451c41a58306250c0a7803d0a75060e03189f702c6053c48880f5141e079c4d580830146029c06c84af000a28a41c08ba3147205443ef40058ab615641e18004829f058c4d5806313ee23f40db814f13ce0764514818303ce078c50789d101ea069448285830f521eba0c1c1470106028c2ad855919e61b243878607075a12bc2598b17147225940c18a21068a3c6a0ecc381087e35640ee414f83be053a0dbc14700c627dc0b189ab0106028c47e801f078628a41c0843f1ab207744f381b70db607620eecc8d0b0a06ac2d985c2836f15742ac81ce829f020c051855d0ab2073c36d86c881e7028c27540638c02018c50780f3029e06dc25789ab145a28c41e48085146226ac05184eb1a8a103a0dbc0a701e626ac516814f14620f240428063141e028c06c81471a6e028c47e86d503ca07844e8822513cd053e07989ab145a028c2ae855b01ee0f540fc8b0719ee250c04989170066053c06a8b17013e001c4b2414f8ab612bc26584cf147228a455786ef1d3d03ce04b80f30bb9018e07a81f700c619f450a83d51452053c0c0c1631355053e51881f70cfa0ef45168085029e07744b2414f945a02140fb867d077a156c2ac814f122e06044a184310c7d06067288a31145a02140a38181147212cc4c6414f945a03d40a7894302ea26c20a7c4311b3a280a031ca2d014615742ad8073012e023404989ab1286245c019814f14620f2403186c90d86027c0db83b6829f00cc051886f1d1a28e2031c01f0126245c0468943012e26ac03981f701ea28b40a789e703ba25940318a390a4226a41b28a2103a229b46838e1b0fb9148647e864702f213620eeccdb162e12bc0a3898c829f23f40ee89d10ae633240a78965162e0a1c29980fa829f024c48b808d1286025c4d580f5014623f40318a39029e288429083650c8e26a20a7c14f0d0117760fc8cf68b53156c2ab839281db04a451b40a38b5226ac06f898301ca259405180ed146200742ad85590aae2c5c6d684af093628a44478a248b53058c4c180dd09c7048c4b244978c761364493441b8652219a113c2270dca1b7208dc9c513f216a2056ccc30159046608c811a882b138c3e54007800e394a1f6c52d1c110fae3e38cca877708c45388cdb1b9109a6241826909e50ed60d98c0686b7) (q (ReplayFast.packedGroup 6 0xadc032406b80b601aa004c315001102b634682688157003c5ad40a9801e340a051cea90015027e1b9800f06e90216042821e812312640b740898b221ca203ec091084901ae29188f080cf01ac007825504a6019c1ba807b13aa04bc03e81051b2d01ee12a825300fa01ea041c59107f101f627d8d5e80f7003c033806b009e1fec096869a80cf09540334073825e013a035c255124e019e2cb8c8e801f048c0cc836d06d2003c70d8cc7001e0db41b4836f00e601ec2dc808900ce01f403581f1049e278203ec36906da058c1b7822f00fa2e4c05080dd059a0cfc09480b700a21be434b874b05f1019e044836906da003c0b18e1b06de16e403d8073067e0b8467e8125030e13b4117886300ce2adc5c98bf9042a302a033c22f00ce0a74041408986de02241b4836f06da003c18981631c3616e403d82e119fa061c276822f00d604a402886971109020e0f0827301ce222c5d6866d10c60ac439a871502ca2bac0418b85102604945464083810616445a34083841a088c54680751b6101f603e888b04822eb203ec29d1116090460940678cda222c609400f80e6027c760800f00fa09cc420400f80f60db41b7836900ce210403581e9045e29140078082813f3b04421807b06de0da41b68c3100fa2104175886480fb0db41b783691972186c03e831d077101f61b6888b0f9d01ee1b4836f06da01f404b807b0b721f7c1948303049e094c1f98a6b063a18640cd8129154d024e191884280fb01f40b1822e80fb331c3678e1b1a0e1eb2033c36d06de0da4033807d045d022644582fe8107093c276407b90860c8c3ef407382c601ec039888b166901ce1b7836900e6020c044853880f7139c1b7836900e601f40f4808306da01ec0c381990fbe0c8c0448b2b164e090413882ff05c221b2044c29b02aa059456e408383d60db404b836f06d20cfc5a88b2f01c207a40358b4503ca020c158873b0f02222c5b285a30336327c5b140838cda222c5b2407d86da0dbc277407b969e2d6414d8b2c80e70a840398b4d053a2cba039c29b05322ca2028c5d300a101ae2ca85e280cf336c20f8a4480c719643ab406180b6092202ec5450d12125c2aa4051982a174c5d7829d1879011e1598ef9051d00c608182b909fd008626886248037004c2e0400788fa136a002c021008e018c4d58083003628c403389650042011c03189ab0132014403d800513060284051855d0ab6156475c80070de200c40198607128614ec04f806a80a3051c023c0051306019c4b280a1003628c403d85cf0dfe00144c1806712ca0a0c75c401b80ce0084030805d008e250c028801b144a104c5cd406180ba011c049405d8042011c4a1805d145200144c1806712ca156c2ac842d088a28e425e83af0ec61c0c533814714e9011e02e8a2900a2245c002898300ce2594050855d0ab6156403a80330d8a1d74030842d008e032c1d740618ab61574002898300ce25940508051122e00cc36286e900c20084002898300ce25940508051122e156c2ae80330d8e1b7c03189ab14b63a2202ec051122e00144c1806712ca0284010801b144a15742ad83811d0628e402e8e95095e01cc4a1803302ae3492039c073003628941c08051122e00847418a3900ba3a54257808f1b020ff403e8147121101ce02889170042006c51283811d0628e402e88fd00e601fc03a8d8113ee250c20589db0c5101f60028983014603340b68d6713550176002898300ce25940508021085a11044a180750066055c02340518042025400d8a25082e0f4c47e83a900ba0144010801b144a00fc106809500ce2594002898311fa07544e8807d0e321bdc412827512b6283a03ec06712ca15742ab81a3196e279c6548a0e80cf006c512849b146201ec010801b144a00144c180a311fa15742ab812b122e048c4d5806300fa019c4c6818f1452007c385870d019a0e040ec87151a8a0ff465689e709d2274414e86690372283c13680fa80f712bc03d4067878615d4033407b8042006c5128005130612dc25c8a39035228a2010ca2d00f626ac0428005130602240108d8d12c9008600d8a250042126c5184089804228c400d8a250112125451b4089815601ec4d580051306052c51084f113ee0084518801b144a0224054807b1356245c516840300362894002898301460d7400b870b1a6a0a0c09e8535104a08344e8826d12e90226055803d0112376c516807b135604ac4b280051306028405640ab928602ac4b280051306028403d89ab1286052451680ad810a362a055c07b135600144c18149145a028c095812f122e28dc0568eb6813f10b41d78a2880f7020c0108a310036289424a8a37000a260c0918965014228b4051824d00f5024e6b3894280f705944a14021800a260c01089ab00f60284271407b804226ac51683c90aba156c03d809f128603cc3bc80930d85027e51680211356048c4b280a3024a359c48b842d01da02041e480b480f700844d58a2d00f6250c0948a370146048c4b2824d010501ee0028983096e01ec51c40938066020e0928916808f15742ad8994804328b41e48005130602140108965010628e425b814d008d020e0498917010600146c68982808f00144c18a67008e1c0a041c0051306051c0a4808312861d8c6bd8067089628a2049c0051306024c04f8149128601ec023409f800a) (ReplayFast.packedGroup 6 0x11ac15a805f005200ac184845713fa086a032c059029e00bc01580c109a603c4235805f10c6145415a8261018a0a54014803709920c6c184868d0a4e15ec28587df122a0224206845712a6264c21b8cbf0a4a11dc2c383a300ca12fc45588b5117622cc317824480cb019428287870f1a1ddc38380bf013a0d540ae40bf91621934260409d92fa032c0b6402f84c2030409d814f00be00bc01bc0590b6a0c142ed8dbd068616bc50485e90d4200dc2cd80bf07a22bea017c059029e058413080c10276134c26485b50c8e04840bc85e9086e1634301804f005e17640998119013a060c14a899302ed060e02c82610c8e1a3424884f30b023c1c0bd4179829e017c323859b07ae0424063864702ef09bc2544121829e098402c80c109a613242ea81210c061dac0bd809d006e031c65c8295037e15cc66985250aed05861308059018204ec02f84d302c2132209dc02d004a04ec14f416184c20cb41648ce6829f031c0a7413b805e04ec3c2414f81820f7402f826100b2134c26485b50c8e1a3465c8295053e040c320802f1b9a130c2158e711c023c1c350817b1382074a02fc26100be19e4673405f84c21a34299805e80cb05e4416405f84c2017c3398ce680bf098402c80c109a61324085811700ca053c30185d91b7a164418d83090c8e1a34279828b08ee031c1a8826f0266264404e852700be1f7c426818302c205dc458418382ee22ca0bcc8e505e622ca0b0c3e3019605820b6c8b105e6237a0a7c0590182019426984c9023f042c48a40c1818e0302084c9c5009d03061308cb9052a030433b82b50d760422060c261197205b4323811f0bd6053c1648f5b1c5a0c140608c9d0b35053e1308cb9029e165c15c414f823e17ac130816d1972053c26486471322159478b80a50b22149c1848251109205de4328859109a2034496885e829f3bb416f879b1c29047e130829506123a1c26481090b22086a08cc50b0216153a02cc021061201640c440958d1a023c03f4047856a0acc01740218042027c70982b50c71008604a8059004209840238119056a0d9c2d6804f018e04cc14a819104de264c65f4119812a016401087bd024601ca02cc09504c201641968d830e72381c04f864f1c2618642e382b5005e11b43d88119023e153202cc10b018e09840a785eb014a01640108cb91eb605dc18287ed1d0a14920bbc059029e098414a86610c3202540bc86ab0dc2132470d85c704121a841c5817682f301640a7826119723d6c70a8a75012a19842f580a5004211d41fa826119720a540f9810f0a4a0abc00d81bf0029053e346864704c213cc24080a5029e284c4b6862102e310ec022414f8a1e25b204ac2610c8e053c04a40c184c2191c3f68cd5037607b46d34095830e132402c830902f201640c384c90306026423783090136023c04a80c11222045c701817083070c240c1818980b2086a0c1c2610312011e0c18046831303040c384c906562444010802f079a11b426e81171c05061e060810b1222081c10484890b8e00840c38117021e00543d8802f08de154426e8381197d060e09181831215061e1308a0a830707cc65c41798656086a060c30900b2030415a821a81e3132432080f10f79016602c811d8576030606087bc80b3166413086470d1a016432f8947090a13cc24385ad0d1a044c3108d9708de0fea02cc11d0ebe0084130868d02f20adc0858df1009e09bc02c4179823a1d7c01087bd1b2e0264039411d84c2191c3468179005e11b40c0850f09e6196c08e855282f30984323868d08de060428784f302f2196c14785530af60c7c1038591038906062a587c10f3505e6130868d00b1008613080c7197219e41ec8261018e32e4081829503e600bc2378095013234342b1810b0c8e1a3427f84c30042053c4b8817082ef043c00a4171825e045c29887fd13322504193821309a905be3af833a82db07dc322416594ca24da008c6890ebe18ec32d8c6309b2162c0088523089a046a008c75f0a9a17642f5865b0022162c3e580530515058e5b68dbc829f11f43c94035822a196c30785eb0bb200d4001414d9b460b1a09ecc0517fa09dc61c40e7824a04ba050c0a101cd04be1018daa81ff03f41ee84ac81ef1a242e240f3807625ca076c06706f1039e3a482f681c3176c11c40038222045c0d6800281ab10e42018a7d151a052454d40b9868e14da05acd9f0b0d01fe03785ed0c2901ee03d80791d6501ee582807f14f5019603382fd14bd003649c807b109a003432d896d0a82213c49e806706260cfc0328d230b9a0f842c580b5001a38bc32d896d0a4e1e6c18d80670c1e096405c81ff10aa2184406823508b62e0a05cc685059e1d0c55d886080cb0b8c1bd80650fa502d649e8842801b24f4421800d05c6019c1bd8065127a0c4c19f87d280cb0afc0338064801b0034189807b14dd003605c800d062e24f418980b510ad02e632d896d0a4e1e6c18d80b9019b167460c40b9801a0c5c49e80b510a502de2e883e30a55003612f807b0cb625b4293879b06360c5c49e859100ce02cc0da80b70fc6216c31981710f7e202c0fe85db0c92003205bc31310b902d632d896d0f3602cc2a2800c80cb2e0c03280950c7101ee03385eb0bb2180c2398597191e196c2cc81850b59019e033803b0f35019e03d813500cd01f6239807c80cb)))) (q (q (ReplayFast.packedGroup 6 0x25e04e809e80c30c440304093812e024a04ec03b06f5025e01d8a5e81270c3c0da40678cb6198c584405180a200ec03380931d8a0692049c03b04a6019c04980970afa027a04bc24f00ce0274291851f01da03cc0f68527012e218a04ec0930076003c04e80c3095a013c050c5eb029a027a04ecdc9063a013a049c03b013e095404982530365025e421880d027a21642b0884c8127031c01d80930a4a0c7408f40938076027c15a8255020d00ee01d80ec811f2c3c5ca814917a9023661c824118b900f611e861f15be09d455881491605007e07f809e802f394400b86fd1c360094011808f011a025c3ef89a5003e02c401e86eb03a20274228403d803e04bc04b82cd058209b426485bf007a029c0498287064202745658be9184e2ec407282130141024e04b820f100d007e02c86b4802f1bac72889a514ea206c21680970fbe029c0498acb17d2309c1098bb101be309c6338017003e1c3a053cba918a6052c5f1403d807a029c0ba8e1b0762035207fc05106f1035606b80230be9017e0cc832b00ce0dda028c067034a01443ef805f01fe19a402883611a0e1a240078ec5063a095412981ed0c16186404981d303ba03f43008a7105c617f471f807f035204d406a8a55109907760618135094d074e1b08255063a074c2ee81e083a703fc1b086691d8a3a9207fc06710c5014609a8cef0c32182c09684a70d62019c677860b0c3207741b08d0706d61b3c129805f0a8601440c680ff0e3e074a0eecb1703b9017e079805e81db019c0d2405f81da0c0402f40ed86d60d8400780ec80930124093809e83e322540f888c083ef03d46118b5f148230e20f8c0cb054906de490842682bb22ac017815c835b0b5c071404983f606cc33c80a500923b140ce814081331c9c20283ff1525022e04c808a80930d9c08081ad033e042c19a8367035a0124080819f058a1d7c25141ad86ce19e470a40b9952e131c5004097812e0d2405c8097068e2f0a05cc341012f025c05c8355183902e61ae8097978a0d4c5ee408b812e022c1404021804202e400784d3140a048c1b387da81ab051c73d80d515dd06266118359187101ce0918072826706b4431409b836e05e201bc0110d7220d2008c7df005e0cfc04d813300221af441588630a5a1d7c2c8854d105e18cc3c18eab104d0046099833f0d7a218c4af8011006d059e01b84f50021026e416809b0267045c0f8409b821a20b2017ce8103ee04cc04d82f305c60cfc35c802f106a059c0c441f782660bc435c88868377094447a418981ce1b4405582ff148d04ce1aa809b05e206ec09481f70f360cc43ef859100b225b42f582e3067e00bc0c4800b10f21fb46318037091a3d646fe887d0f463a140658133069507de1718129005e062427d84fd046d06ee04d879b06620d4c1a78697037607dc0558679183507de1a983550d2e026c171833f005e07dc5e4848d1eb21c6a0ddc09b0f360cc42c880590bd60b8c19f81bb0312002c3f681f903ee12347ac81fb19823a1425241f98bb618ec135409b8d72026c17388a683ef1a5c1aa834f17b1026e04d81f1867e139474041ef818e1204241833919a5026e35e88630f3605fc3af402d821e1a2404d8475005a1f4402c85eb0d5e0cc44b68529079a3c0406881170a9a05c41c484e083db01646c141eb801e319202fc05f10c5079e132826311720e0458d41e5831222340bc41e3860e00ba0eec7ef137d07166e685e7124600c202cc61b03ba196c0e2832d0cc20164180810f0226386c04f8399058e39fa0f0c1350801077632d81d990c6075642486bd0279073e35e88b0838b0cb467e41c182161f7a02cc32d140a0bf402c84d301721a9c04f41bb86c600ba0b3c167143106e63af86ec836f22d443983eb1045058e2f581628337045c0cd41b5856e027a0abc1570b9100fe095803f094906ce1ee8d0a835b221c35b8172835304c46b441a58bae0ee20d1c5d716fd066e2eb82e48323175c365418f8bae29620c6c5d714dd06262eb82ee830f175c44f41838bae23b20bcc5d7117505de2eb88e482e7175c442416d8bae22920b0c5d711bd05762eb88c6827b175c43241378bae0c6208cc5d710ed038e2eb8832810f316462e8403158901d603a8ba501ba2d7203ac0e3096901260b98d6a803f021c3b0872508ca007c1234033806601d4652804881eb04f459f40b985fa00ba057c5d705d1014e2ec85ed00a501b607a844880a71f2c029841480af02e40364047801a17ac6e9822102320c3415980471256015c3cf81c1015e19842cd40af8c8e1a244b6815d0a9a02bc26b848b04fd04660cd8137023105762ed86470bd61a24717876882ab06cc3ca872b04f903060608b6f15ea05545e740f18d0603c20a7cab9157e310a09dc3d10b0a07bc28e8457002615fa090cc35086230ca08fc0c7197e09bc252411987b634aa078c25f064611e42d383ed08f21c82062c307024602fa060c5bb029216c205fc2611e1d029608186791d4901ce0968072813b0ca4425408986460a32032c7c31c0a0dea02fc84306fe219a02ec13105c100de33186890ebe1e6c27a85910c7614cc2a3805d04ae108a017c2610c8e030402f814f005e00a401b80c5052a019452984a5009e02944c9406580b2053c01780c109a603c423582b50992047c032802f029e016406084d301e2) (q (ReplayFast.packedGroup 6 0x39ac4444025804a00cc44c82ab10d500ce60c8809107a1cf44284025908630643a187a50f56218c155883e80470fc4028833f149a01a44278023032e283438583a50095008e5e08a9915ea2ef41088032803b147c000896d0a8201fc00e8023004a3bec4c78a16804f0ab4060402583b225b42a1811709c9008e34485eb008601fc000851f12da045c288805b003a150c3ef85410a7e009c0a2893b1af6059401280230036035c01b819b00f6201433c803c80f7385401ec871007a21ca01bc00d1de2025a013c6890bd6010c03f851f12da045c2a0853f003a24cc23f8137001a024401b8027004a22a40098e190b3500de4b685410a7e007449985eb00fe00042a18117008604dc4d2831d13aa1a24048835f020a29e4006833f0a3e144402d813101721f7c23f808119ee218c0ed803705562934047884f0ae2065c506870b07821174025403790fa21ec065803680d3228c418888302d223aa02dc05100d204dc6f2401d92da17ac03f80010a22045c28f853f008611fc34484ab094a18ec6e6801d00a2016c034c229043a051200ec96d0a8201fc28f84a50a7e11fc255863b1b9a3c0400082cb16123a3431582170a22045c2a187df0086007400989230716071c27f80db020601a40cd82ad0bd6187c6de813680d3118c08b85430fbe150429f86a5067e0c7404b831102760c6c0988069149a053c03d82330c1901a623187df10c601ec0cb870b0e220a0c3c786c100d2107435f84df02d6029c561845d0132225c2018ee080d30aac43c401d9b9a3c0458481171c423a5422a85b70bb624ec49b81cb05c604dc0d7833f063a0d7c0e6831b00d2007403dc75b1099007653c8463032e1c2c38782830ec21b0400e8461083a119a034c14f118219640f8405b826e24ea000c96d0a8614fc03f851f000200344028b3d015600ee6f98127003100062f586af12da150c02185eb073a150429f807f0a3e109c25289330a02045c08881151ace0494034812700760ff4250814d163606ac0d381eb015e01d403d805b0fce020c55a8001169d016e61c805b0cda317201dc12712da14fc03481250a82144408b854300860e7403f851f084e129423f8501010e067401d8081899a38d201dc051094a3bec4ba80af00ea056c046803b0101021e28f847f0a023cec116819b00ea023430b8013038e0204041803b186902062c9808710f100ee0418ab5169e020401d4083854e19b4631886280ff010c2f58123025a020c3c5807e8107003407d809680ff048c096810d01a604543ef85a50086066c03f807102b101fe0868117066501ae156861e8087031c021847f0c8e12ac285896c808711fc2f5878b063a1ab42a1868907ee010c2e185db0c8e13cc035890701260cca021c68908fe191c27982630086241c10585eb0d5a0c742a18333062a011e028804680fb2c242cd406b83ce010c25040618f6a113c4e48e84809b013478340558a4e0d34775845e80570524015403b8806000602a851900021bd43c8402b81d62bac0a88b7280531f7c1a6854f002b00ec16a4007800e00541858020802b0314003400b8bb60182003c0150616002c0a080511206041c04b81f30afa001c00a814100a2080c085868d0bb6045c0ab401584060c2c0dd85db0016043c34680f7021607b42f58059022e25b400a8a45033e3a4c79d8125005603840f480290ea633542a6838509c100a600981bd008a111c6ca40158616080c2f587a705ba044c02c896d03da0b0c15685db0376042c03087df01ee045c005810f0d1a0b3410680150026011406f842d089a192422380d90c3e023c73a80290b1217bc2c6829712d2038464880db0256293405d86f90e9603fc07a823d06aa063a014c24b0026176c0eb81af12ba32b44db859b1c7e0ef4077846502ba1dcc07c87130da5005618582030bd61e9c16e811300b225b42ed81bb021603dc08b800b021e1a343a98cd5002a15341c2838309e6234c014876d0ee22e0c12586431c7d00a6068802b0052190c2cd40618d1a01fa003c203061623dc02880e702561fd4003804e806f00dc30687f716f100de5998adb08622cc200cc6750b1616642c88669014a16d426983dd1d26048c11d807d025210a40dd8ef3010605f400c875f0f36153418d81170336056c02d8037108e01ac0308aab0286307a035c82110e6100c121406186b20484427405b831207da00cc55308be08ac10781ad185e312c630801916d500ee3918afe801f148c02d8311001e285c03080bd0f3600ec035400f8622016c00788ad040208140974061862218ec291805b142e030c05e806109f60e6c08440e3906a1a4407141599ad22ba40ac415b98422a7c468880282b337fc5b8415380a20dda0a4c0eb02a6056c5714099813229fc56783c102f6112c34f409995a21f7c0a489d50131055e324855081270c3c6f6851f018e024c0db8a7681e70c3c049c2b70c8e339c049861b013e249c079414d872a1a72062c0c503c5052e2e88f12825f18ec0948123102206dc345405f8602017a08fc17702c2047c0b9403781c600dc411411f8fca060a08ec02f0a05041e18580e681ff0bdc01782fa81e70d9c0db867a814f0d5c05340ed8c862682075c15902ad039618a81ee81bf14440b840d5860e0472042c0510dcd007600e8084816317642ff40a781d6089a04ec63b06a1) (ReplayFast.packedGroup 6 0x74334816110fa18b40e7800111b205840f6801f0032005c44d87df105616f4426401d8cd20004318813d003a236435e88b103da007c44d825b0fbe0bac32682ab064630643a187410e8e033c39587310f2e1f2413c827b0fb2052c0d880dd109a1e8446e866f0b96194432a8568803b00740ea40278d7a22ca00ec1ed1086198c4b685271d8a0c6c12d844d027a18c400082eb10b2213c06680b707ce1934155818d183212ec3a1874108f6033c39587970cde09ec34984e701d20e44076856910bd005600a81e28007000c00e8166802f148c063800100a2010401187cb1b92005a011c30f00a2373458483dd006228ea00fc0510d6601046778199065e198452883771de20b1c2f381e1003e11d41cf8e7e803f021473f401d8ebe151c0014019861e010402340178a9a25b2008cee31085000e3cd875f02fe0044199800106c6000a008c75f0002153400f884d0a4e164400b8683002205e445888b510e6106432c84790fae155c6fa4011803a1d7c000854d003e21343ef85270b22047c23883cb0a2e00bc34c87830f8a226c46e887d0e56002c154825b05ea004200bc00110b1000e00b81810ebe0cec00b81810fbe33844d28002802f005c00580270032008c13780730949008e31d807309510066014800b002e0064013854f004601cc31d8dc50d3600cc089802c8067171c2c8804c805b00b4671810f0c3633745b48f06805b081c1338ce2804700a400580170032009c1a6854f0fbe19a43138a131d1609bc249805d19d60b844268b5705c6008c0c58ce108360c842048b368053002c01f40278c761d7c3cd8591126a078c2c58e0514da00ea00cc63b002e002c346846d08de11a400c875f00b21e6c2c88935087a10ec05685071b2e162c7028a6d01861884229809d04120b6c019401980320cec6708028803317ec04a401780160064013879b021613ec538854f069a01140148a750d1a13e46b8884d0b2200b44bd8135002d009e0858026808b37cc59e8076804f002c013803f83c605bc2a785910b1616ac31d8dfb0077114c0898cd30ac900b62f6858b00c1009e00c81011be6009c2a780a9167a18ec2c586f31d4e0e1c2b240278032022c74940198016042c0c0802702f60b6453884fd0fbe00640f181e5133100660548df30031009e0c0810b14e213f43ef8027000602a401d402782161a3453881810372002c50f8d670f6e33ac2c88057004e063c04d4023917a05e44588873126222ca005c00700161d7c346810b0046125c67040238096001c005875f0bd6028c0d08203061606ec346803f005a176c2cb816301aa1e6c2c581d7109a042c02c810f008a1f0454881b110b2008c31d84f280471a0c3cd831b07be1f7c3af85270b2211dc28481850f121e1c15380cf0e62008c029805b1cfa058202dc56b0c6a358445f40538fbe352408e816080471f7c3af85270b22014c08f80231101014e2198118808b1514497804507121e72025c00700160b743cd400b8216080c18581bb000e1f7c52386130c3608642a8800b066e01bc17f89b31362000a005c203061606ec0878d4f1d261f7c101830b0376002c19d8002809319fc23c86590db2349a021c53d0a2501060cc832f061e054a016c43b005900fe2ed8b830c923982010c301004100f608687de806f01442f68dbd125608841888c8f12721b3201ac07902bd00ce6698443093a13ca015c80d108204f41f5885e804f1f7c00184f91349009649c81ed0349004e02883e5060201240a3801305c204a40918cec8027027c028801306ed008e017855e803f1d7c2a485450d12162c3e583e900a61044058401d8f360b34199401b8a5a11e4325825f01e2032c1918d050e5e1dd41484015860e02fa009c6d103e9000e01580148003043400980010006198c32d860b0036147c59d858f018e04b40bd801c80371f7c009800100061aac33086630cb6186c305847f084e29c46e684a31d4a03f428f8b3b095601bc350898505260ab2009c00300a2000435589890cc2198c32d861b0b4a147c6da89790b8e16d42d581af0d4214a414484008007000c00086630cb6186c305847f0bd6147c0638ded0fde12ac0338dcd0062339c1498315003638840df81a70d3a0e82001c0010cc6196c305851f0006004c000810d0fbe198c30586890a3e0eec32d815303360b0c15681948027004c000810d0fbe198c30586890a3e0eec2d2865b0046049c0968dc91b9a179c165801f004d008e28f847f025a2ce2009c0010ce2175408687df0cc6182c344851f0776169432d85eb0082008c012831105860ab400980c0804b016432d8137010a14a41ed8475032625ba011c0010ce20434331860b0b4a196c00e80a1010a384c23a401d8a3e066c011800382461cb2000c0010d1211fc32184f30006147c13180c70eca3882001c68912da11fc000864309e617542f58002802704e439640018bd6010c4b6853f0a861504000851f022e144400e85d9006a053447f8013033604dc011c7df19c20b0c0354013808617ac00e814d094207240fe896d0a82147c03f80010a22176447f803507fa045408b85430fbe14fc23f868900a20c7468786030d2a0c6c4ea8003041613cc009862b016a0ecc03e8e7f0b36129401f809703b60e3405c82e30046009445182d30e86033c01982ab11f639ac41b4033902e))) (q (ReplayFast.packedGroup 5 0x324418400f800603cc006887b1b3620a2004c13d001a18cc1bf88630ca60c9412f8003001e213428b80370012167c3e68ef5109d0026001837f10c60b3409e80f30021001600c801500120b3400d826d015e09740068637000a11fc28f863b02aa005a00ac001001200641668005003e20d4407801508fe147c08680550b16177c41840158002002400c82cd101e006c13680af002a1f3200dc001000a002400f8019000611fc28f80f3110e05cc40a8325130e1d1c086858b0faa015448d40178e82290a004c01700060c4400f805101e6176c0048a0901ca147c0868a611b6a109c00e4017827a000c00f8019059a008c175801b10c600f40a38691002d008e0018019059a008c00dc10d0035008e0008132803f043428f8043000a197c27a88110c76336c2c5811a800b0004433869100090066000801910c6045c0c8401d8002147c188804f0bb6014408b847f0cca04442888421067a07141b84019822e000400c825b04da229c0068003021a1f7c3d6863b08fe147c00d80af103a15b45458897008601542c5848e80370004028831112721f8200cc00301e621b2006c13d1a46003200bc00111c2229c3ef87ad01121cbc00ac73f18310036000869110cd002e0008ed8800b000443181170345000e00188490d7204f2001c867000300040028863001a000a002c00110b200140f6801f0fbe007400d800b0aae156445085891145002e00a800503da007c3ef801d003621b412d82ab08f2005c3168001030e014432584af0092182442687330f9634a42a6831b12e500160008005004e05da002c01f0fbe007400d801908b20064316801d003e1f7c29684790d06005433482ad0c960004005805903ca1e0c42686bd10e6096c00286090e660c7418d8d28800b148c00a866905860ab400f87df003a032c25780010aae28744bf8005116a153453881c28033007c3ef801d0036005433482c3055a032c25780010d1205cc0bc816d0c6204fc08f805912fe190c1184015802a04f200bc00102ee007c3ef801d03da006c0b64015818e09b400f87df003a12bc33480010cfe18b435e8015116601440f6830f0032008c065889d050a20b412f832305da32f40ff8063165a001401c8075171a2e943a0874503be276469c84b10e0a00d200ac62d003e1f7c00e864b095e19a423c852d002a07b400b884d0fae1c8442140158d7a18b4063801f0fbe0074325866901e20054448401f83aa00742578669003d007609e80290cc6131435e802d003a21040f687df0c5a0064017851510863b84406402f861e031c32381ed08fa198c000868914c20d6c27b819d054500b667788488053) (q (ReplayFast.packedGroup 3 0x213400c85310aa20024003800f10c604f435b80e30266019400583b48023000400b8009000e003c431813d0022003428b80e3074e04ca00cc68d05be195a004c0091086000400180b30c7600540a3813d00a200141808025012e01b415f82bd0032213429185d90f9616b435483ef02ae01c42974019827a004428b800301e600342b380250602025c15f8597046e00aa00ac0030fbe005402f80178012210a00ac00110c600240e081908023001442c400f8042000a004c00510b20004433825f059a0034001837f064a194c43180f3027a18cc00480af00a20b4477a800f0f96213428b838f080e167c415872f0b16) (ReplayFast.packedGroup 0 0x400a8147000a00342b3801700060c0401280130022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22486 : (runProg 6 (evenMask 217) (s22486,get4 s22486 0) p22486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5984 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5988 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h23 h48 h64 h77 h78 h87 h91 h106 h112 h116 h120
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z4225 u23 23) u48 48) u87 87) u112 112)
  have u66 := (R (R (R (R Z4226 u23 23) u48 48) u87 87) u112 112)
  have u3 := (R (R (R (R Z4227 u23 23) u48 48) u87 87) u112 112)
  have u67 := (R (R (R (R Z4228 u23 23) u48 48) u87 87) u112 112)
  have u27 := (R (R (R (R (R Z5215 u23 23) u48 48) u87 87) u91 91) u112 112)
  have good : Claims4 f s22486 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5041 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1056 117),Z6466,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z7525,Z1937,Z1937⟩,(R u120 (R u116 Z2904 116) 120)⟩,⟨⟨(R u4 Z347 4),(R (R Z5397 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1322,Z6728,Z1322,Z1322⟩,(R u121 (R u106 Z2117 106) 121),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z590 68),Z5956,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1529 78),Z6947,(R u78 Z1529 78),(R u78 Z1529 78)⟩,Z2295,Z3425⟩,⟨⟨Z749,Z6190,Z749,Z749⟩,⟨(R u65 Z1689 65),Z7204,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 Z2647 116),Z3732⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z5115,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1113,Z6533,Z1113,Z1113⟩,⟨Z1971,Z7646,Z1971,Z1971⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5566 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1358 27),Z6789,(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u106 Z2182 106),(R Z3208 u128 128)⟩,⟨⟨(R u77 Z651 77),Z6002,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u27 Z1559 27),Z7009,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u78 Z2383 78),Z3530⟩,⟨⟨Z811,Z6300,Z811,Z811⟩,⟨(R Z1761 u66 66),Z7250,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u53 Z2726 53),Z3782⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R (R (R Z5201 u23 23) u48 48) u87 87) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1205 u23 23) u56 56),Z6578,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2010,Z7706,Z2010,Z2010⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z478 78),(R (R Z5673 u48 48) u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1441 u91 91),Z6836,(R Z1441 u91 91),(R Z1441 u91 91)⟩,Z2215,(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩,⟨⟨(R u78 Z697 78),Z6060,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u64 Z1610 64),Z7077,(R u64 Z1610 64),(R u64 Z1610 64)⟩,Z2441,Z3593⟩,⟨⟨Z908,Z6332,Z908,Z908⟩,⟨(R u4 Z1825 4),Z7423,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2747 117),Z3874⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u23 23),(R (R (R (R Z5293 u23 23) u48 48) u87 87) u112 112),(R (R Z302 u3 3) u23 23),(R (R Z302 u3 3) u23 23)⟩,⟨(R u121 Z1268 121),Z6636,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2052 u48 48),Z7763,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z5801 u48 48) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1495,Z6895,Z1495,Z1495⟩,Z2239,Z3376⟩,⟨⟨(R Z731 u13 13),Z6122,(R Z731 u13 13),(R Z731 u13 13)⟩,⟨Z1634,Z7134,Z1634,Z1634⟩,(R u121 (R u117 Z2544 117) 121),Z3647⟩,⟨⟨(R u4 Z978 4),Z6384,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1874 53),Z7449,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2789 117),(R (R Z4935 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5062 u23 23) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1069 117),Z6480,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1947,Z7578,Z1947,Z1947⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z361 68),Z5403,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1329,Z6753,Z1329,Z1329⟩,(R u121 Z2125 121),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 (R u77 Z627 77) 78),Z5972,(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,⟨Z1533,Z6979,Z1533,Z1533⟩,(R Z2321 u13 13),Z3469⟩,⟨⟨Z758,Z6200,Z758,Z758⟩,⟨(R u65 Z1703 65),Z7217,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u120 (R u116 Z2693 116) 120),Z3738⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5141 u48 48) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1117,Z6541,Z1117,Z1117⟩,⟨Z1975,Z7661,Z1975,Z1975⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z427 65),Z5586,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1395 27),Z6803,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u106 Z2186 106),Z3237⟩,⟨⟨(R u78 (R u77 Z682 77) 78),Z6010,(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,⟨(R u27 Z1572 27),Z7040,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2412,Z3563⟩,⟨⟨(R u65 Z845 65),Z6308,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u3 3),Z7254,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u53 Z2732 53),Z3823⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R (R (R Z5240 u23 23) u48 48) u87 87) u112 112),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1219,Z6590,Z1219,Z1219⟩,⟨Z2016,Z7720,Z2016,Z2016⟩,(R u57 Z3000 57)⟩,⟨⟨Z493,(R (R Z5692 u48 48) u112 112),Z493,Z493⟩,⟨(R Z1445 u91 91),Z6852,(R Z1445 u91 91),(R Z1445 u91 91)⟩,Z2221,Z3323⟩,⟨⟨Z710,Z6070,Z710,Z710⟩,⟨(R u64 Z1616 64),Z7091,(R u64 Z1616 64),(R u64 Z1616 64)⟩,Z2447,Z3601⟩,⟨⟨(R Z915 u66 66),Z6340,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u4 Z1836 4),Z7430,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2752 117),Z3879⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u87 87),Z5327,(R (R Z328 u67 67) u87 87),(R (R Z328 u67 67) u87 87)⟩,⟨(R u121 Z1280 121),Z6654,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2059 120),Z7787,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3052⟩,⟨⟨(R u4 Z561 4),Z5837,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1505,Z6907,Z1505,Z1505⟩,(R (R Z2263 u42 42) u48 48),Z3384⟩,⟨⟨(R u77 Z735 77),Z6138,(R u77 Z735 77),(R u77 Z735 77)⟩,⟨Z1640,Z7142,Z1640,Z1640⟩,(R Z2581 u52 52),Z3683⟩,⟨⟨(R u68 Z999 68),Z6416,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),Z7458,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u120 (R u117 Z2833 117) 120),(R (R Z4995 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5074,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z6494,Z1088,Z1088⟩,⟨Z1957,Z7592,Z1957,Z1957⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z5514 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1337,Z6757,Z1337,Z1337⟩,(R u106 Z2169 106),(R u64 Z3171 64)⟩,⟨⟨(R u78 (R u77 Z632 77) 78),Z5984,(R u78 (R u77 Z632 77) 78),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u78 Z1540 78),Z6987,(R u78 Z1540 78),(R u78 Z1540 78)⟩,(R u77 Z2336 77),Z3473⟩,⟨⟨(R (R Z781 u14 14) u48 48),Z6212,(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R (R Z1734 u2 2) u42 42),Z7238,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,(R u120 (R u116 Z2703 116) 120),Z3745⟩⟩,⟨⟨⟨Z175,(R (R Z5173 u48 48) u112 112),Z175,Z175⟩,⟨Z1123,Z6549,Z1123,Z1123⟩,⟨Z1984,Z7688,Z1984,Z1984⟩,(R u57 Z2950 57)⟩,⟨⟨Z440,(R (R Z5618 u48 48) u112 112),Z440,Z440⟩,⟨Z1420,Z6825,Z1420,Z1420⟩,Z2190,(R Z3260 u128 128)⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z6030,(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,⟨Z1595,Z7046,Z1595,Z1595⟩,Z2416,Z3575⟩,⟨⟨Z864,Z6316,Z864,Z864⟩,⟨Z1802,Z7262,Z1802,Z1802⟩,(R u117 Z2738 117),Z3840⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z5262 u23 23) u87 87),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u120 Z1224 120),Z6606,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2025,Z7737,Z2025,Z2025⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z5725 u48 48) u112 112),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R Z1470 u13 13),Z6859,(R Z1470 u13 13),(R Z1470 u13 13)⟩,Z2225,Z3351⟩,⟨⟨Z714,Z6084,Z714,Z714⟩,⟨Z1620,Z7119,Z1620,Z1620⟩,(R Z2451 u112 112),Z3632⟩,⟨⟨(R (R (R Z964 u67 67) u87 87) u91 91),Z6361,(R (R (R Z964 u67 67) u87 87) u91 91),(R (R (R Z964 u67 67) u87 87) u91 91)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z7436,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,(R u53 Z2761 53),Z3884⟩⟩,⟨⟨⟨(R (R Z333 u67 67) u87 87),Z5340,(R (R Z333 u67 67) u87 87),(R (R Z333 u67 67) u87 87)⟩,⟨Z1299,Z6680,Z1299,Z1299⟩,⟨(R u120 Z2068 120),Z7805,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u116 Z3086 116)⟩,⟨⟨(R u68 Z574 68),(R (R Z5845 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1513,Z6914,Z1513,Z1513⟩,(R Z2267 u48 48),Z3412⟩,⟨⟨Z740,Z6148,Z740,Z740⟩,⟨Z1653,Z7192,Z1653,Z1653⟩,(R u116 Z2601 116),Z3692⟩,⟨⟨(R u68 Z1008 68),Z6434,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),Z7476,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2844 117),Z5011⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z5087,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1103,Z6512,Z1103,Z1103⟩,⟨Z1965,Z7633,Z1965,Z1965⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z378 68),Z5539,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u27 Z1346 27),Z6782,(R u27 Z1346 27),(R u27 Z1346 27)⟩,(R u106 Z2176 106),Z3183⟩,⟨⟨(R u77 Z637 77),Z5990,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1548,Z6998,Z1548,Z1548⟩,(R (R (R Z2370 u14 14) u42 42) u48 48),Z3493⟩,⟨⟨(R u78 Z787 78),Z6224,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u106 Z1746 106),Z7244,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u120 (R u116 Z2710 116) 120),Z3763⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5192,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1127,Z6557,Z1127,Z1127⟩,⟨Z2004,Z7693,Z2004,Z2004⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R (R Z465 u2 2) u14 14) u42 42),(R (R Z5635 u48 48) u112 112),(R (R (R Z465 u2 2) u14 14) u42 42),(R (R (R Z465 u2 2) u14 14) u42 42)⟩,⟨Z1435,Z6831,Z1435,Z1435⟩,Z2198,(R u64 Z3268 64)⟩,⟨⟨(R u78 Z690 78),Z6046,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1603 u87 87),Z7068,(R Z1603 u87 87),(R Z1603 u87 87)⟩,Z2420,Z3586⟩,⟨⟨(R Z888 u2 2),Z6324,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R Z1816 u67 67),Z7280,(R Z1816 u67 67),(R Z1816 u67 67)⟩,(R u117 Z2742 117),Z3861⟩⟩,⟨⟨⟨(R u78 Z269 78),(R (R (R (R Z5285 u23 23) u48 48) u87 87) u112 112),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1235,Z6614,Z1235,Z1235⟩,⟨Z2029,Z7754,Z2029,Z2029⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R (R Z5789 u48 48) u112 112),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨(R u77 Z1476 77),Z6878,(R u77 Z1476 77),(R u77 Z1476 77)⟩,Z2234,Z3357⟩,⟨⟨Z724,Z6110,Z724,Z724⟩,⟨(R u64 Z1624 64),Z7128,(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u57 (R u53 Z2518 53) 57),Z3641⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z6374,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R u68 Z1862 68),Z7440,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 (R u117 Z2782 117) 120),Z4905⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5356 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,Z6719,Z1310,Z1310⟩,⟨(R u57 Z2095 57),Z7837,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u116 Z3098 116)⟩,⟨⟨(R u68 Z583 68),(R (R Z5852 u48 48) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1523 u14 14),Z6937,(R Z1523 u14 14),(R Z1523 u14 14)⟩,Z2278,Z3418⟩,⟨⟨(R u77 Z744 77),Z6176,(R u77 Z744 77),(R u77 Z744 77)⟩,⟨(R Z1657 u128 128),Z7196,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R Z2634 u52 52),Z3725⟩,⟨⟨(R u116 (R u68 Z1015 68) 116),Z6454,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u117 Z1917 117),Z7513,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u120 Z2895 120),(R (R Z5029 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5057 u23 23) u87 87),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1058 117),Z6474,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1939,Z7526,Z1939,Z1939⟩,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u4 Z351 4),(R (R Z5398 u48 48) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1326,Z6737,Z1326,Z1326⟩,(R u121 (R u106 Z2119 106) 121),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z592 68),Z5958,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1530,Z6949,Z1530,Z1530⟩,Z2316,Z3430⟩,⟨⟨Z750,Z6193,Z750,Z750⟩,⟨(R u65 Z1692 65),Z7205,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u116 Z2648 116),Z3733⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5120 u48 48) u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1114,Z6536,Z1114,Z1114⟩,⟨Z1972,Z7648,Z1972,Z1972⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5567 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u27 Z1364 27),Z6790,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u106 Z2183 106),Z3209⟩,⟨⟨(R u78 (R u77 Z679 77) 78),Z6004,(R u78 (R u77 Z679 77) 78),(R u78 (R u77 Z679 77) 78)⟩,⟨(R u27 Z1565 27),Z7031,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u106 (R u78 Z2392 78) 106),Z3546⟩,⟨⟨(R u1 Z814 1),Z6302,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,Z7251,Z1765,Z1765⟩,(R u53 Z2728 53),Z3787⟩⟩,⟨⟨⟨(R u77 (R u65 Z218 65) 77),(R (R (R (R Z5228 u23 23) u48 48) u87 87) u112 112),(R u77 (R u65 Z218 65) 77),(R u77 (R u65 Z218 65) 77)⟩,⟨(R (R Z1206 u23 23) u56 56),Z6580,(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2011,Z7708,Z2011,Z2011⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z5681,(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1442 u91 91),Z6842,(R Z1442 u91 91),(R Z1442 u91 91)⟩,Z2216,Z3317⟩,⟨⟨(R u78 Z698 78),Z6061,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u64 Z1613 64),Z7079,(R u64 Z1613 64),(R u64 Z1613 64)⟩,Z2443,Z3594⟩,⟨⟨(R Z911 u66 66),Z6334,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u4 Z1827 4),Z7424,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2748 117),Z3875⟩⟩,⟨⟨⟨(R Z303 u3 3),(R (R (R (R Z5295 u23 23) u48 48) u87 87) u112 112),(R Z303 u3 3),(R Z303 u3 3)⟩,⟨(R u121 Z1270 121),Z6638,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2054 u48 48) u56 56),Z7773,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z555 4),(R (R Z5817 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1500,Z6902,Z1500,Z1500⟩,Z2240,Z3378⟩,⟨⟨(R u77 Z732 77),Z6126,(R u77 Z732 77),(R u77 Z732 77)⟩,⟨Z1635,Z7138,Z1635,Z1635⟩,(R u121 (R u117 Z2550 117) 121),Z3651⟩,⟨⟨(R u4 Z982 4),Z6390,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1879 53),Z7450,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2817 53),(R (R Z4945 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5065 u23 23) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u87 87),Z6482,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1951,Z7579,Z1951,Z1951⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z365 68),Z5417,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1331,Z6754,Z1331,Z1331⟩,(R u121 Z2126 121),(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 (R u77 Z628 77) 78),Z5974,(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,⟨(R u78 Z1534 78),Z6982,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u77 Z2325 77),Z3470⟩,⟨⟨Z764,Z6202,Z764,Z764⟩,⟨Z1706,Z7223,Z1706,Z1706⟩,(R u120 (R u116 Z2697 116) 120),Z3739⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5158 u48 48) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1118,Z6542,Z1118,Z1118⟩,⟨Z1976,Z7663,Z1976,Z1976⟩,Z2946⟩,⟨⟨(R u65 Z428 65),(R (R Z5591 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1398 27),Z6819,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u106 Z2187 106),Z3256⟩,⟨⟨(R u78 (R u77 Z683 77) 78),Z6012,(R u78 (R u77 Z683 77) 78),(R u78 (R u77 Z683 77) 78)⟩,⟨Z1582,Z7042,Z1582,Z1582⟩,Z2413,Z3566⟩,⟨⟨(R u65 Z849 65),Z6309,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u3 3),Z7259,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u53 Z2735 53),Z3830⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z5246 u23 23) u87 87),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u120 Z1221 120),Z6592,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2021,Z7727,Z2021,Z2021⟩,(R u57 Z3002 57)⟩,⟨⟨(R u27 Z512 27),Z5717,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1446,Z6853,Z1446,Z1446⟩,Z2222,Z3331⟩,⟨⟨Z711,Z6072,Z711,Z711⟩,⟨Z1617,Z7096,Z1617,Z1617⟩,(R Z2448 u112 112),Z3603⟩,⟨⟨(R Z916 u66 66),Z6350,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u68 Z1848 68),Z7431,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2758 53),Z3881⟩⟩,⟨⟨⟨(R Z329 u67 67),Z5329,(R Z329 u67 67),(R Z329 u67 67)⟩,⟨(R Z1282 u91 91),Z6656,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2060,Z7788,Z2060,Z2060⟩,Z3068⟩,⟨⟨(R u4 Z563 4),(R (R Z5838 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,Z6908,Z1507,Z1507⟩,(R (R Z2264 u42 42) u48 48),Z3385⟩,⟨⟨Z736,Z6142,Z736,Z736⟩,⟨Z1643,Z7167,Z1643,Z1643⟩,(R Z2582 u52 52),Z3689⟩,⟨⟨(R u68 Z1002 68),Z6418,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),Z7462,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u120 (R u117 Z2834 117) 120),Z5003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5075,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,Z6500,Z1090,Z1090⟩,⟨Z1961,Z7600,Z1961,Z1961⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z372 68),Z5516,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1338,Z6758,Z1338,Z1338⟩,(R u106 Z2171 106),(R u64 Z3172 64)⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z5986,(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,⟨(R u78 Z1542 78),Z6989,(R u78 Z1542 78),(R u78 Z1542 78)⟩,Z2342,Z3475⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z6214,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R (R Z1736 u2 2) u42 42),Z7239,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,(R u120 (R u116 Z2704 116) 120),Z3746⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5176 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1124,Z6550,Z1124,Z1124⟩,⟨Z1986,Z7690,Z1986,Z1986⟩,(R u57 Z2951 57)⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z5625 u48 48) u112 112),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1431,Z6826,Z1431,Z1431⟩,Z2194,(R Z3261 u128 128)⟩,⟨⟨(R u78 (R u77 Z687 77) 78),Z6032,(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,⟨(R (R Z1600 u87 87) u91 91),Z7047,(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,Z2417,Z3579⟩,⟨⟨Z882,Z6318,Z882,Z882⟩,⟨(R Z1813 u67 67),Z7265,(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u117 Z2739 117),Z3841⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z5277 u23 23) u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u120 Z1226 120),Z6608,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z2026,Z7738,Z2026,Z2026⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z541 u67 67),Z5731,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R Z1471 u13 13),Z6860,(R Z1471 u13 13),(R Z1471 u13 13)⟩,Z2226,Z3352⟩,⟨⟨Z715,Z6088,Z715,Z715⟩,⟨(R u64 Z1621 64),Z7122,(R u64 Z1621 64),(R u64 Z1621 64)⟩,(R Z2452 u112 112),Z3633⟩,⟨⟨(R (R Z966 u67 67) u87 87),Z6362,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u68 Z1857 68),Z7437,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2762 53),Z3885⟩⟩,⟨⟨⟨Z334,(R (R Z5345 u48 48) u112 112),Z334,Z334⟩,⟨Z1300,Z6689,Z1300,Z1300⟩,⟨(R u120 Z2072 120),Z7812,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u116 Z3087 116)⟩,⟨⟨(R u68 Z577 68),(R (R Z5846 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1515,Z6934,Z1515,Z1515⟩,(R (R Z2268 u42 42) u48 48),Z3413⟩,⟨⟨Z741,Z6152,Z741,Z741⟩,⟨(R Z1654 u128 128),Z7193,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u116 Z2602 116),Z3696⟩,⟨⟨(R u68 Z1010 68),Z6438,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1911 117),Z7483,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2846 117),Z5021⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z5102,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1104,Z6518,Z1104,Z1104⟩,⟨Z1966,Z7639,Z1966,Z1966⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z5552 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u27 Z1347 27),Z6784,(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R u106 Z2177 106),(R Z3205 u128 128)⟩,⟨⟨(R u77 Z639 77),Z5996,(R u77 Z639 77),(R u77 Z639 77)⟩,⟨Z1553,Z7003,Z1553,Z1553⟩,(R (R (R Z2374 u14 14) u42 42) u48 48),Z3495⟩,⟨⟨(R u78 Z796 78),Z6294,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u106 Z1749 106),Z7245,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u116 Z2716 116),Z3775⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5194 u23 23) u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1128,Z6558,Z1128,Z1128⟩,⟨Z2005,Z7694,Z2005,Z2005⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),(R (R Z5636 u48 48) u112 112),(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨Z1436,Z6833,Z1436,Z1436⟩,Z2202,(R u64 Z3271 64)⟩,⟨⟨(R u78 Z692 78),Z6048,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1604 u87 87) u91 91),Z7071,(R (R Z1604 u87 87) u91 91),(R (R Z1604 u87 87) u91 91)⟩,Z2421,Z3587⟩,⟨⟨Z895,Z6326,Z895,Z895⟩,⟨(R Z1817 u67 67),Z7287,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u117 Z2743 117),Z3866⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R Z5286 u23 23) u87 87),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z6618,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2030,Z7756,Z2030,Z2030⟩,(R u121 Z3026 121)⟩,⟨⟨Z546,Z5795,Z546,Z546⟩,⟨Z1484,Z6884,Z1484,Z1484⟩,Z2236,Z3359⟩,⟨⟨Z725,Z6112,Z725,Z725⟩,⟨(R u64 Z1625 64),Z7131,(R u64 Z1625 64),(R u64 Z1625 64)⟩,(R u57 (R u53 Z2524 53) 57),Z3642⟩,⟨⟨Z970,Z6376,Z970,Z970⟩,⟨(R u116 (R u68 Z1863 68) 116),Z7441,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,(R u120 (R u117 Z2783 117) 120),(R (R Z4914 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5366 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1311,Z6721,Z1311,Z1311⟩,⟨(R u57 Z2100 57),Z7843,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u68 Z586 68),Z5854,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1525 u14 14),Z6940,(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u106 Z2282 106),Z3420⟩,⟨⟨(R u77 Z745 77),Z6178,(R u77 Z745 77),(R u77 Z745 77)⟩,⟨(R Z1658 u128 128),Z7197,(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R Z2635 u52 52),Z3726⟩,⟨⟨(R u116 (R u68 Z1016 68) 116),Z6456,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨Z1919,Z7516,Z1919,Z1919⟩,(R u120 (R u116 Z2897 116) 120),Z5035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5059 u23 23) u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1059 117),Z6476,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1942,Z7527,Z1942,Z1942⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z5401 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1327,Z6738,Z1327,Z1327⟩,(R u121 Z2121 121),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z595,Z5962,Z595,Z595⟩,⟨Z1531,Z6972,Z1531,Z1531⟩,(R Z2318 u13 13),Z3465⟩,⟨⟨Z751,Z6194,Z751,Z751⟩,⟨(R u65 Z1698 65),Z7206,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2649 116),Z3735⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5121,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1115,Z6537,Z1115,Z1115⟩,⟨Z1973,Z7649,Z1973,Z1973⟩,(R u121 Z2943 121)⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5570 u48 48) u112 112),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u27 Z1367 27),Z6796,(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u106 Z2184 106),Z3211⟩,⟨⟨(R u78 (R u77 Z680 77) 78),Z6006,(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,⟨(R u27 Z1566 27),Z7038,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u106 (R u78 Z2393 78) 106),Z3548⟩,⟨⟨(R u65 Z840 65),Z6304,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,Z7252,Z1771,Z1771⟩,(R u53 Z2729 53),Z3789⟩⟩,⟨⟨⟨(R u77 (R u65 Z219 65) 77),(R (R Z5233 u23 23) u87 87),(R u77 (R u65 Z219 65) 77),(R u77 (R u65 Z219 65) 77)⟩,⟨(R (R Z1207 u23 23) u56 56),Z6584,(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z2012,Z7715,Z2012,Z2012⟩,(R u121 Z2981 121)⟩,⟨⟨(R u106 Z482 106),(R (R Z5687 u48 48) u112 112),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1443 u91 91),Z6843,(R Z1443 u91 91),(R Z1443 u91 91)⟩,Z2217,Z3319⟩,⟨⟨(R u78 Z704 78),Z6062,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1614,Z7086,Z1614,Z1614⟩,Z2444,Z3595⟩,⟨⟨(R Z913 u66 66),Z6336,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u4 Z1831 4),Z7425,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2750 117),Z3876⟩⟩,⟨⟨⟨(R (R Z304 u3 3) u23 23),(R (R (R (R Z5296 u23 23) u48 48) u87 87) u112 112),(R (R Z304 u3 3) u23 23),(R (R Z304 u3 3) u23 23)⟩,⟨(R u121 Z1271 121),Z6640,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2055 u48 48) u56 56),Z7779,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z557 4),(R (R Z5821 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1501,Z6905,Z1501,Z1501⟩,Z2241,Z3380⟩,⟨⟨(R u77 Z733 77),Z6129,(R u77 Z733 77),(R u77 Z733 77)⟩,⟨Z1637,Z7140,Z1637,Z1637⟩,(R u121 (R u117 Z2551 117) 121),Z3674⟩,⟨⟨(R u4 Z984 4),Z6402,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1881 53),Z7455,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u53 Z2818 53),(R (R Z4972 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5066 u23 23) u48 48) u87 87) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z6484,Z1076,Z1076⟩,⟨Z1952,Z7584,Z1952,Z1952⟩,(R u121 Z2931 121)⟩,⟨⟨(R u68 Z366 68),Z5509,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1335,Z6755,Z1335,Z1335⟩,(R u106 Z2163 106),(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 (R u77 Z629 77) 78),Z5978,(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,⟨Z1537,Z6983,Z1537,Z1537⟩,(R u77 Z2330 77),Z3471⟩,⟨⟨(R Z779 u14 14),Z6206,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1712,Z7228,Z1712,Z1712⟩,(R u120 (R u116 Z2698 116) 120),Z3741⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5165 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1119,Z6545,Z1119,Z1119⟩,⟨Z1977,Z7674,Z1977,Z1977⟩,(R u57 Z2947 57)⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5592,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u27 Z1401 27),Z6821,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u106 Z2188 106),(R Z3258 u128 128)⟩,⟨⟨(R u78 (R u77 Z684 77) 78),Z6018,(R u78 (R u77 Z684 77) 78),(R u78 (R u77 Z684 77) 78)⟩,⟨Z1583,Z7043,Z1583,Z1583⟩,Z2414,Z3568⟩,⟨⟨(R u65 Z854 65),Z6310,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u3 3),Z7260,(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u53 Z2736 53),Z3835⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),(R (R (R (R Z5251 u23 23) u48 48) u87 87) u112 112),(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨Z1222,Z6602,Z1222,Z1222⟩,⟨Z2022,Z7735,Z2022,Z2022⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R Z515 u3 3),(R (R Z5718 u48 48) u112 112),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1447,Z6856,Z1447,Z1447⟩,Z2223,Z3337⟩,⟨⟨Z712,Z6078,Z712,Z712⟩,⟨Z1618,Z7098,Z1618,Z1618⟩,(R Z2449 u112 112),Z3613⟩,⟨⟨Z917,Z6354,Z917,Z917⟩,⟨(R u68 Z1851 68),Z7434,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2759 53),Z3882⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u87 87),(R (R Z5333 u48 48) u112 112),(R (R Z330 u67 67) u87 87),(R (R Z330 u67 67) u87 87)⟩,⟨Z1288,Z6664,Z1288,Z1288⟩,⟨(R u120 Z2062 120),Z7791,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u4 Z564 4),(R (R Z5841 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1509,Z6911,Z1509,Z1509⟩,(R (R Z2265 u42 42) u48 48),Z3388⟩,⟨⟨Z737,Z6144,Z737,Z737⟩,⟨Z1646,Z7190,Z1646,Z1646⟩,Z2585,Z3690⟩,⟨⟨(R u68 Z1004 68),Z6426,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1905 117),Z7464,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u120 (R u117 Z2835 117) 120),Z5004⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5081 u48 48) u112 112),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1093,Z6502,Z1093,Z1093⟩,⟨Z1962,Z7601,Z1962,Z1962⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z373 68),(R (R Z5525 u48 48) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1339,Z6761,Z1339,Z1339⟩,(R u106 Z2173 106),(R u64 Z3173 64)⟩,⟨⟨(R u78 (R u77 Z634 77) 78),Z5988,(R u78 (R u77 Z634 77) 78),(R u78 (R u77 Z634 77) 78)⟩,⟨(R u78 Z1543 78),Z6992,(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2348,Z3489⟩,⟨⟨(R Z783 u48 48),Z6216,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u106 Z1743 106),Z7242,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u120 (R u116 Z2705 116) 120),Z3749⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5177 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1125,Z6552,Z1125,Z1125⟩,⟨Z1995,Z7691,Z1995,Z1995⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R (R Z5632 u48 48) u112 112),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨Z1432,Z6829,Z1432,Z1432⟩,Z2195,Z3263⟩,⟨⟨(R u78 (R u77 Z688 77) 78),Z6042,(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,⟨(R (R Z1601 u87 87) u91 91),Z7048,(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,Z2418,Z3582⟩,⟨⟨(R Z885 u2 2),Z6320,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R Z1814 u67 67),Z7266,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u117 Z2740 117),Z3854⟩⟩,⟨⟨⟨Z264,(R (R (R (R Z5278 u23 23) u48 48) u87 87) u112 112),Z264,Z264⟩,⟨(R u120 Z1228 120),Z6610,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2027,Z7745,Z2027,Z2027⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R (R Z5736 u48 48) u112 112),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R Z1472 u13 13),Z6865,(R Z1472 u13 13),(R Z1472 u13 13)⟩,Z2232,Z3353⟩,⟨⟨Z722,Z6092,Z722,Z722⟩,⟨(R u64 Z1622 64),Z7123,(R u64 Z1622 64),(R u64 Z1622 64)⟩,Z2453,Z3635⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z6368,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨(R u68 Z1859 68),Z7438,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 (R u117 Z2780 117) 120),Z3886⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5346,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,Z6716,Z1302,Z1302⟩,⟨(R Z2078 u112 112),Z7819,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u116 Z3092 116)⟩,⟨⟨(R u68 Z580 68),(R (R Z5850 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1518,Z6935,Z1518,Z1518⟩,(R u106 Z2271 106),Z3415⟩,⟨⟨(R u77 Z742 77),Z6158,(R u77 Z742 77),(R u77 Z742 77)⟩,⟨(R Z1655 u128 128),Z7194,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2605,Z3718⟩,⟨⟨(R u116 (R u68 Z1012 68) 116),Z6450,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u117 Z1913 117),Z7490,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u120 (R u116 Z2891 116) 120),(R (R Z5022 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R (R Z5108 u48 48) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1105,Z6521,Z1105,Z1105⟩,⟨Z1968,Z7643,Z1968,Z1968⟩,(R u121 Z2939 121)⟩,⟨⟨Z384,(R (R Z5559 u48 48) u112 112),Z384,Z384⟩,⟨(R u27 Z1349 27),Z6785,(R u27 Z1349 27),(R u27 Z1349 27)⟩,(R u106 Z2179 106),(R Z3206 u128 128)⟩,⟨⟨(R u77 Z641 77),Z5998,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1556,Z7005,Z1556,Z1556⟩,(R u106 Z2379 106),Z3498⟩,⟨⟨(R u78 Z798 78),Z6296,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u106 Z1752 106),Z7248,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u53 Z2724 53),Z3778⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),(R (R Z5197 u23 23) u87 87),(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,⟨Z1182,Z6570,Z1182,Z1182⟩,⟨Z2008,Z7701,Z2008,Z2008⟩,(R u121 Z2976 121)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z5637 u48 48) u112 112),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1438,Z6834,Z1438,Z1438⟩,Z2207,(R u64 Z3277 64)⟩,⟨⟨(R u78 Z693 78),Z6054,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1605 u87 87) u91 91),Z7072,(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,Z2438,Z3589⟩,⟨⟨Z897,Z6328,Z897,Z897⟩,⟨Z1818,Z7400,Z1818,Z1818⟩,(R u117 Z2744 117),Z3868⟩⟩,⟨⟨⟨(R Z277 u66 66),(R (R Z5290 u23 23) u87 87),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u57 Z1242 57),Z6630,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2031,Z7759,Z2031,Z2031⟩,(R u121 Z3027 121)⟩,⟨⟨(R u4 Z548 4),(R (R Z5796 u48 48) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u77 Z1485 77),Z6890,(R u77 Z1485 77),(R u77 Z1485 77)⟩,Z2237,Z3373⟩,⟨⟨(R Z728 u13 13),Z6114,(R Z728 u13 13),(R Z728 u13 13)⟩,⟨(R u64 Z1626 64),Z7132,(R u64 Z1626 64),(R u64 Z1626 64)⟩,(R u57 (R u53 Z2525 53) 57),Z3644⟩,⟨⟨(R u4 Z973 4),Z6378,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z7444,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,(R u117 Z2785 117),(R (R Z4923 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5383 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1313,Z6722,Z1313,Z1313⟩,(R u121 (R u106 Z2112 106) 121),Z3105⟩,⟨⟨(R u68 Z587 68),Z5914,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1527,Z6942,Z1527,Z1527⟩,(R u106 Z2284 106),Z3422⟩,⟨⟨(R u77 Z746 77),Z6186,(R u77 Z746 77),(R u77 Z746 77)⟩,⟨(R u1 Z1663 1),Z7198,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u116 Z2645 116),Z3727⟩,⟨⟨Z1023,Z6460,Z1023,Z1023⟩,⟨Z1924,Z7518,Z1924,Z1924⟩,(R u120 (R u116 Z2898 116) 120),(R (R Z5039 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R (R Z5060 u23 23) u87 87),(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u117 Z1067 117),Z6478,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1945,Z7528,Z1945,Z1945⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z5402 u48 48) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1328,Z6749,Z1328,Z1328⟩,(R u121 Z2123 121),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 (R u77 Z626 77) 78),Z5970,(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,⟨(R u78 Z1532 78),Z6976,(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R Z2319 u13 13),Z3467⟩,⟨⟨Z756,Z6196,Z756,Z756⟩,⟨(R u65 Z1700 65),Z7209,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2665,Z3737⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5131 u48 48) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1116,Z6538,Z1116,Z1116⟩,⟨Z1974,Z7657,Z1974,Z1974⟩,(R u121 Z2944 121)⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z5571 u48 48) u112 112),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1394,Z6800,Z1394,Z1394⟩,(R u106 Z2185 106),(R u64 Z3221 64)⟩,⟨⟨(R u78 (R u77 Z681 77) 78),Z6008,(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,⟨Z1569,Z7039,Z1569,Z1569⟩,Z2401,Z3550⟩,⟨⟨(R u65 Z843 65),Z6306,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z7253,Z1782,Z1782⟩,(R u53 Z2731 53),Z3806⟩⟩,⟨⟨⟨Z228,(R (R Z5234 u23 23) u87 87),Z228,Z228⟩,⟨(R Z1208 u56 56),Z6588,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2014,Z7719,Z2014,Z2014⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z5691 u48 48) u112 112),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1444 u91 91),Z6845,(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2220,Z3321⟩,⟨⟨Z705,Z6068,Z705,Z705⟩,⟨(R u64 Z1615 64),Z7089,(R u64 Z1615 64),(R u64 Z1615 64)⟩,Z2446,Z3596⟩,⟨⟨(R Z914 u66 66),Z6338,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u4 Z1833 4),Z7428,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2751 117),Z3877⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u23 23),(R (R (R (R Z5297 u23 23) u48 48) u87 87) u112 112),(R (R Z306 u3 3) u23 23),(R (R Z306 u3 3) u23 23)⟩,⟨(R u121 Z1279 121),Z6644,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2056 u48 48) u56 56),Z7784,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,(R Z3050 u91 91)⟩,⟨⟨(R u4 Z560 4),(R (R Z5822 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1504,Z6906,Z1504,Z1504⟩,Z2242,Z3382⟩,⟨⟨(R u77 Z734 77),Z6130,(R u77 Z734 77),(R u77 Z734 77)⟩,⟨Z1638,Z7141,Z1638,Z1638⟩,Z2560,Z3677⟩,⟨⟨(R u4 Z987 4),Z6409,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),Z7457,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2820 53),(R (R Z4984 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5072 u23 23) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,Z6493,Z1087,Z1087⟩,⟨Z1954,Z7588,Z1954,Z1954⟩,(R u121 Z2932 121)⟩,⟨⟨(R u68 Z367 68),Z5510,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1336,Z6756,Z1336,Z1336⟩,(R u106 Z2164 106),Z3158⟩,⟨⟨(R u78 (R u77 Z631 77) 78),Z5982,(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,⟨(R u78 Z1538 78),Z6986,(R u78 Z1538 78),(R u78 Z1538 78)⟩,(R u77 Z2334 77),Z3472⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z6210,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1724,Z7235,Z1724,Z1724⟩,(R u120 (R u116 Z2699 116) 120),Z3743⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R Z5172 u48 48) u112 112),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1121,Z6546,Z1121,Z1121⟩,⟨Z1982,Z7682,Z1982,Z1982⟩,(R u57 Z2948 57)⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z5601 u48 48) u112 112),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1409,Z6823,Z1409,Z1409⟩,Z2189,(R Z3259 u128 128)⟩,⟨⟨(R u78 (R u77 Z685 77) 78),Z6020,(R u78 (R u77 Z685 77) 78),(R u78 (R u77 Z685 77) 78)⟩,⟨Z1589,Z7044,Z1589,Z1589⟩,Z2415,Z3574⟩,⟨⟨Z859,Z6312,Z859,Z859⟩,⟨(R Z1791 u3 3),Z7261,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u117 Z2737 117),Z3837⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R (R (R (R Z5261 u23 23) u48 48) u87 87) u112 112),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u120 Z1223 120),Z6604,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2024,Z7736,Z2024,Z2024⟩,(R u57 Z3010 57)⟩,⟨⟨Z526,Z5724,Z526,Z526⟩,⟨Z1469,Z6857,Z1469,Z1469⟩,Z2224,Z3341⟩,⟨⟨Z713,Z6080,Z713,Z713⟩,⟨(R u64 Z1619 64),Z7118,(R u64 Z1619 64),(R u64 Z1619 64)⟩,(R Z2450 u112 112),Z3620⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z6358,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R u68 Z1853 68),Z7435,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2760 53),Z3883⟩⟩,⟨⟨⟨(R (R Z332 u67 67) u87 87),Z5339,(R (R Z332 u67 67) u87 87),(R (R Z332 u67 67) u87 87)⟩,⟨Z1293,Z6676,Z1293,Z1293⟩,⟨(R u120 Z2066 120),Z7799,(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R Z3076 u52 52)⟩,⟨⟨(R u4 Z566 4),(R (R Z5842 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1511,Z6913,Z1511,Z1511⟩,(R Z2266 u42 42),Z3390⟩,⟨⟨Z738,Z6146,Z738,Z738⟩,⟨Z1649,Z7191,Z1649,Z1649⟩,(R u116 Z2598 116),Z3691⟩,⟨⟨(R u116 (R u68 Z1006 68) 116),Z6428,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u117 Z1907 117),Z7475,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2843 117),(R (R Z5005 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z5083,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,Z6510,Z1098,Z1098⟩,⟨Z1963,Z7602,Z1963,Z1963⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z5535 u48 48) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1340,Z6781,Z1340,Z1340⟩,(R u106 Z2175 106),(R u64 Z3174 64)⟩,⟨⟨(R u78 (R u77 Z635 77) 78),Z5989,(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u78 Z1546 78),Z6995,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2356,Z3491⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z6218,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1744,Z7243,Z1744,Z1744⟩,(R u120 (R u116 Z2709 116) 120),Z3756⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z5184,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,⟨Z1126,Z6553,Z1126,Z1126⟩,⟨Z1998,Z7692,Z1998,Z1998⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z464 u2 2) u42 42),(R (R Z5633 u48 48) u112 112),(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨Z1433,Z6830,Z1433,Z1433⟩,Z2196,(R u64 Z3265 64)⟩,⟨⟨(R u78 Z689 78),Z6044,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1602 u91 91),Z7050,(R Z1602 u91 91),(R Z1602 u91 91)⟩,Z2419,Z3583⟩,⟨⟨(R Z887 u2 2),Z6322,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R Z1815 u67 67),Z7279,(R Z1815 u67 67),(R Z1815 u67 67)⟩,(R u117 Z2741 117),Z3860⟩⟩,⟨⟨⟨(R u78 Z268 78),(R (R Z5283 u23 23) u87 87),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1229 u87 87),Z6612,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2028,Z7751,Z2028,Z2028⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R (R Z5737 u48 48) u112 112),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨(R Z1473 u13 13),Z6871,(R Z1473 u13 13),(R Z1473 u13 13)⟩,Z2233,Z3355⟩,⟨⟨Z723,Z6102,Z723,Z723⟩,⟨Z1623,Z7124,Z1623,Z1623⟩,(R u57 (R u53 Z2512 53) 57),Z3637⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u91 91),Z6370,(R (R (R Z968 u67 67) u87 87) u91 91),(R (R (R Z968 u67 67) u87 87) u91 91)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z7439,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,(R u120 (R u117 Z2781 117) 120),Z3891⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5350,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1305,Z6717,Z1305,Z1305⟩,⟨Z2083,Z7827,Z2083,Z2083⟩,(R u116 Z3093 116)⟩,⟨⟨(R u68 Z581 68),(R (R Z5851 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1521 u14 14),Z6936,(R Z1521 u14 14),(R Z1521 u14 14)⟩,(R u106 Z2272 106),Z3417⟩,⟨⟨(R u77 Z743 77),Z6174,(R u77 Z743 77),(R u77 Z743 77)⟩,⟨(R Z1656 u128 128),Z7195,(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2611,Z3719⟩,⟨⟨(R u68 Z1013 68),Z6453,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1914 117),Z7509,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u120 (R u116 Z2892 116) 120),Z5028⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),Z5114,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1108,Z6524,Z1108,Z1108⟩,⟨Z1969,Z7645,Z1969,Z1969⟩,(R u121 Z2940 121)⟩,⟨⟨Z387,Z5564,Z387,Z387⟩,⟨(R u27 Z1352 27),Z6787,(R u27 Z1352 27),(R u27 Z1352 27)⟩,(R u106 Z2180 106),(R Z3207 u128 128)⟩,⟨⟨(R u77 Z644 77),Z6000,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1557,Z7006,Z1557,Z1557⟩,(R u106 (R u78 Z2381 78) 106),Z3505⟩,⟨⟨(R Z809 u112 112),Z6298,(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u106 Z1755 106),Z7249,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2725 53),Z3780⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5199 u23 23) u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1203 u23 23),Z6572,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2009,Z7702,Z2009,Z2009⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u106 Z476 106),Z5638,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1439,Z6835,Z1439,Z1439⟩,Z2212,(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨(R u78 Z696 78),Z6058,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1606,Z7076,Z1606,Z1606⟩,Z2439,Z3591⟩,⟨⟨Z899,Z6330,Z899,Z899⟩,⟨(R u4 Z1822 4),Z7401,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2745 117),Z3873⟩⟩,⟨⟨⟨Z281,(R (R (R (R Z5292 u23 23) u48 48) u87 87) u112 112),Z281,Z281⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6632,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z2051 u48 48) u56 56),Z7760,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z5800 u48 48) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u77 Z1487 77),Z6891,(R u77 Z1487 77),(R u77 Z1487 77)⟩,Z2238,Z3375⟩,⟨⟨Z730,Z6118,Z730,Z730⟩,⟨Z1633,Z7133,Z1633,Z1633⟩,(R u121 (R u117 Z2538 117) 121),Z3645⟩,⟨⟨(R u4 Z976 4),Z6382,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1871,Z7447,Z1871,Z1871⟩,(R u117 Z2786 117),(R (R (R (R Z4930 u23 23) u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R Z5390 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,Z6723,Z1316,Z1316⟩,(R u121 (R u106 Z2115 106) 121),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z589 68),Z5954,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1528,Z6943,Z1528,Z1528⟩,(R Z2293 u112 112),Z3424⟩,⟨⟨(R u77 Z747 77),Z6189,(R u77 Z747 77),(R u77 Z747 77)⟩,⟨(R u1 Z1674 1),Z7199,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u116 Z2646 116),Z3729⟩,⟨⟨(R u53 Z1032 53),Z6462,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1935,Z7522,Z1935,Z1935⟩,(R u120 Z2901 120),(R (R Z5040 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22486 ok22486)
