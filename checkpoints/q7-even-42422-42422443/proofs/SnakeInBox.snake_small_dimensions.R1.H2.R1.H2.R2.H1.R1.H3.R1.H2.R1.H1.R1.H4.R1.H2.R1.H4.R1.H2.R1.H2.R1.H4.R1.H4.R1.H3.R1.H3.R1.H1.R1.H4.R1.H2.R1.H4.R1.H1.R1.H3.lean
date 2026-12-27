import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s9873 : Store4 := (node (node (node (node (node (lf 1138821) (lf 69825364418639) (lf 119853210615892) (lf 1138821)) (node (lf 1269787) (lf 13577312605488510795824) (lf 846754799432466446) (lf 1269787)) (node (lf 103915460010125) (lf 3416479) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893214411) (lf 117656670666838) (lf 13893214411) (lf 13893214411))) (node (node (lf 1187973) (lf 129757943210148) (lf 119855223930970) (lf 1187973)) (node (lf 270349) (lf 1007675) (lf 846758097967349780) (lf 270349)) (node (lf 11879702697) (lf 86870344859678) (lf 11879702697) (lf 11879702697)) (node (lf 122609573945487) (lf 783713200071098398) (lf 122609573945487) (lf 122609573945487))) (node (node (lf 13624369291) (lf 892971) (lf 5903651734897633214476) (lf 13624369291)) (node (lf 34636696870927) (lf 3522861) (lf 96761184387094) (lf 34636696870927)) (node (lf 4094124085) (lf 8926494772) (lf 4094124085) (lf 4094124085)) (node (lf 14497276102) (lf 1026916379263762478) (lf 14497276102) (lf 14497276102))) (node (node (lf 5436219409) (lf 8389500973) (lf 846754799297937422) (lf 5436219409)) (node (lf 1433769) (lf 3375457) (lf 7969840201240773361690) (lf 1433769)) (node (lf 12617908384) (lf 1026933973664432206) (lf 12617908384) (lf 12617908384)) (node (lf 1024097) (lf 125351037239354) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1089541) (lf 122610245099679) (lf 7516979284) (lf 1089541)) (node (lf 120407194820747) (lf 8389566565) (lf 1044913185855356942) (lf 120407194820747)) (node (lf 8707709976289488486540) (lf 3359103) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504387) (lf 119855693922394) (lf 14698504387) (lf 14698504387))) (node (node (lf 1253521) (lf 108203214782563847118798918) (lf 8322416736) (lf 1253521)) (node (lf 499733) (lf 14093884496544902398014) (lf 8560172037099036901396) (lf 499733)) (node (lf 31339638464533) (lf 94566925893676) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125265038) (lf 86869740781598) (lf 8781650092566125265038) (lf 8781650092566125265038))) (node (node (lf 774698310208405636) (lf 1941707) (lf 720652910354235404) (lf 774698310208405636)) (node (lf 86441664369572614550798358) (lf 3375413) (lf 999902477677985814) (lf 86441664369572614550798358)) (node (lf 8389107771) (lf 119855693643834) (lf 8389107771) (lf 8389107771)) (node (lf 119311374549144) (lf 95665968119854) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 14027071633) (lf 7584211047) (lf 1044913185855029262) (lf 14027071633)) (node (lf 3825541157) (lf 3457381) (lf 1044919782925123610) (lf 3825541157)) (node (lf 56630687948871) (lf 113258624172110) (lf 56630687948871) (lf 56630687948871)) (node (lf 1024077) (lf 8456503354) (lf 1024077) (lf 1024077)))) (node (node (node (lf 565253) (lf 122609909481630) (lf 126452159529044) (lf 565253)) (node (lf 1812111373) (lf 7852433461) (lf 693635710233821204) (lf 1812111373)) (node (lf 11142328850567662002218) (lf 3473791) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 1062963875027697860) (lf 125353252061284) (lf 1062963875027697860) (lf 1062963875027697860))) (node (node (lf 1646745) (lf 1908841) (lf 5903597691702104670220) (lf 1646745)) (node (lf 18144022454287) (lf 3514795) (lf 792718200033984534) (lf 18144022454287)) (node (lf 1405154423310975000) (lf 95666437570606) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 62128917192783) (lf 95661404356654) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 43433863667727) (lf 1663147) (lf 846753699786588172) (lf 43433863667727)) (node (lf 122056462254222) (lf 3309881) (lf 6936696432321592819738) (lf 122056462254222)) (node (lf 1548460) (lf 927853682350473292) (lf 1548460) (lf 1548460)) (node (lf 14698496154) (lf 8322187316) (lf 14698496154) (lf 14698496154))) (node (node (lf 10201768068) (lf 8523735119) (lf 693632412101591054) (lf 10201768068)) (node (lf 3154485291) (lf 3375473) (lf 846766893926121508) (lf 3154485291)) (node (lf 1035945575462789314) (lf 126452763508820) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 69825498701911) (lf 113256140800078) (lf 69825498701911) (lf 69825498701911)))) (node (node (node (lf 1613957) (lf 843875) (lf 117655261151318) (lf 1613957)) (node (lf 221197) (lf 1908953) (lf 6493992585651732906004) (lf 221197)) (node (lf 62125695672361) (lf 927828393583034398) (lf 62125695672361) (lf 62125695672361)) (node (lf 1062962225558880396) (lf 8926494832) (lf 1062962225558880396) (lf 1062962225558880396))) (node (node (lf 11476770955) (lf 15638241481) (lf 6936642381429482881036) (lf 11476770955)) (node (lf 34636831121423) (lf 3391773) (lf 972862187813158934) (lf 34636831121423)) (node (lf 11585104750433446215706) (lf 95666438111278) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 114912791167120) (lf 95663954542638) (lf 114912791167120) (lf 114912791167120))) (node (node (lf 927828394321764490) (lf 8389533805) (lf 666610814337318926) (lf 927828394321764490)) (node (lf 88521290481808) (lf 3522875) (lf 792718200973688858) (lf 88521290481808)) (node (lf 69823216607263) (lf 112159112544332) (lf 69823216607263) (lf 69823216607263)) (node (lf 745557) (lf 6443139130) (lf 745557) (lf 745557))) (node (node (lf 5973155865) (lf 16040714415) (lf 720654009865863182) (lf 5973155865)) (node (lf 11745452171) (lf 3424627) (lf 936852081955291196) (lf 11745452171)) (node (lf 15638012103) (lf 8322187271) (lf 15638012103) (lf 15638012103)) (node (lf 69825498701855) (lf 113257214640206) (lf 69825498701855) (lf 69825498701855))))) (node (node (node (node (lf 1597573) (lf 69825364418591) (lf 119855089664084) (lf 1597573)) (node (lf 3959676955) (lf 974965) (lf 7674692289463813898254) (lf 3959676955)) (node (lf 6936768500368374268044) (lf 3441021) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698520779) (lf 117656670683222) (lf 14698520779) (lf 14698520779))) (node (node (lf 1253509) (lf 1062977070777794724) (lf 126451354222688) (lf 1253509)) (node (lf 499745) (lf 14020088513050675347516) (lf 7231970434992514236436) (lf 499745)) (node (lf 11879702673) (lf 86870345089054) (lf 11879702673) (lf 11879702673)) (node (lf 8191291231262545068174) (lf 86865311334430) (lf 8191291231262545068174) (lf 8191291231262545068174))) (node (node (lf 7453250302387237781643) (lf 909387) (lf 693631312187310092) (lf 7453250302387237781643)) (node (lf 52231030431771) (lf 3359023) (lf 103358120001558) (lf 52231030431771)) (node (lf 68723570860085) (lf 8926511156) (lf 68723570860085) (lf 68723570860085)) (node (lf 14899929286) (lf 1035923578652721198) (lf 14899929286) (lf 14899929286))) (node (node (lf 9731956877) (lf 15906676941) (lf 78069486501902) (lf 9731956877)) (node (lf 1892527) (lf 3408225) (lf 8191201130125690634266) (lf 1892527)) (node (lf 13356277955) (lf 1035941172919189582) (lf 13356277955) (lf 13356277955)) (node (lf 8389304397) (lf 126450683084858) (lf 8389304397) (lf 8389304397)))) (node (node (node (lf 106501) (lf 122610245034143) (lf 8322285652) (lf 106501)) (node (lf 10604470410) (lf 8389566549) (lf 720657306387398676) (lf 10604470410)) (node (lf 8707709974640019669132) (lf 3383707) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698504331) (lf 119855693938778) (lf 14698504331) (lf 14698504331))) (node (node (lf 1384593) (lf 13208400242012188368994) (lf 8456634464) (lf 1384593)) (node (lf 499725) (lf 14093884496544365527102) (lf 7674737328758622568468) (lf 499725)) (node (lf 11363716799950966136868) (lf 94566925942828) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8781650092016033906830) (lf 86869740879902) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 918813498284261508) (lf 1941675) (lf 6493992581253686394892) (lf 918813498284261508)) (node (lf 86441664369572614550798350) (lf 3424565) (lf 114354578505750) (lf 86441664369572614550798350)) (node (lf 4094074925) (lf 125353251864634) (lf 4094074925) (lf 4094074925)) (node (lf 104576584825607806998102042) (lf 6442926132) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 46732801155093) (lf 8523751535) (lf 5903651735997144842254) (lf 46732801155093)) (node (lf 3825606697) (lf 3424615) (lf 6493992592248802672672) (lf 3825606697)) (node (lf 127008023109831) (lf 117656670355540) (lf 127008023109831) (lf 127008023109831)) (node (lf 1826911) (lf 112156629172300) (lf 1826911) (lf 1826911)))) (node (node (node (lf 1155205) (lf 6510288977) (lf 8322416724) (lf 1155205)) (node (lf 4093861909) (lf 8523800679) (lf 6936669407425293664276) (lf 4093861909)) (node (lf 1071953480082866318) (lf 3506559) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 936861435992506508) (lf 125353252077668) (lf 936861435992506508) (lf 936861435992506508))) (node (node (lf 900812294652559492) (lf 62129454243941) (lf 5682263784414951669772) (lf 900812294652559492)) (node (lf 34636831121435) (lf 3383707) (lf 846761396367736854) (lf 34636831121435)) (node (lf 11585104751533025091626) (lf 918829990421299246) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 62128917192781) (lf 95663954493486) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 113811198697611) (lf 130857723052202) (lf 7674692288364302270476) (lf 113811198697611)) (node (lf 1318945) (lf 3359035) (lf 720660606935629850) (lf 1318945)) (node (lf 34638576082975) (lf 963882479369502796) (lf 34638576082975) (lf 34638576082975)) (node (lf 794715) (lf 125351037239348) (lf 794715) (lf 794715))) (node (node (lf 47830836387863) (lf 8523735087) (lf 7674539167076483022862) (lf 47830836387863)) (node (lf 3959791659) (lf 3457393) (lf 972874282441359408) (lf 3959791659)) (node (lf 5973352521) (lf 8926396500) (lf 5973352521) (lf 5973352521)) (node (lf 53332690001951) (lf 113258019848270) (lf 53332690001951) (lf 53332690001951)))) (node (node (node (lf 122887) (lf 57731139018789) (lf 117656066457686) (lf 122887)) (node (lf 499739) (lf 1900760) (lf 6936714443421567451156) (lf 499739)) (node (lf 62125695672337) (lf 86870344761374) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062963875027648652) (lf 8926511216) (lf 1062963875027648652) (lf 1062963875027648652))) (node (node (lf 13624254603) (lf 15638241449) (lf 666609714825691148) (lf 13624254603)) (node (lf 17044242358287) (lf 3408159) (lf 1044919782924828694) (lf 17044242358287)) (node (lf 11585104751532957843482) (lf 8925954100) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5839167571) (lf 95663954755630) (lf 5839167571) (lf 5839167571))) (node (node (lf 927837191354310794) (lf 7584194605) (lf 693632409685639182) (lf 927837191354310794)) (node (lf 55528894341157) (lf 3547567) (lf 846761396367982618) (lf 55528894341157)) (node (lf 1548465) (lf 113258623828046) (lf 1548465) (lf 1548465)) (node (lf 1024091) (lf 126450682986554) (lf 1024091) (lf 1024091))) (node (node (lf 10805780629) (lf 62129454063665) (lf 6936768483318561112078) (lf 10805780629)) (node (lf 1417261) (lf 3449251) (lf 999902477678002236) (lf 1417261)) (node (lf 15638012101) (lf 8926511188) (lf 15638012101) (lf 15638012101)) (node (lf 69825364451415) (lf 113258019946574) (lf 69825364451415) (lf 69825364451415))))) (node (node (node (node (lf 1597579) (lf 69825364353055) (lf 125351037239380) (lf 1597579)) (node (lf 6107389979) (lf 974931) (lf 936826793187852302) (lf 6107389979)) (node (lf 8707709976289488486564) (lf 3473789) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698537163) (lf 119855693693018) (lf 14698537163) (lf 14698537163))) (node (node (lf 1384581) (lf 127558718357668) (lf 126452159529056) (lf 1384581)) (node (lf 4093812749) (lf 14093884496544902529118) (lf 7674692292762348781588) (lf 4093812749)) (node (lf 797232803100295312) (lf 86870345105438) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781587041621250719886) (lf 86869874737182) (lf 8781587041621250719886) (lf 8781587041621250719886))) (node (node (lf 1155085) (lf 909355) (lf 6936669403027247153164) (lf 1155085)) (node (lf 34636696838159) (lf 3457327) (lf 103358254252054) (lf 34636696838159)) (node (lf 4094124077) (lf 112159112134714) (lf 4094124077) (lf 4094124077)) (node (lf 53332287348821) (lf 95665028595758) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 10805715087) (lf 15906676909) (lf 936826793187524622) (lf 10805715087)) (node (lf 15436464296) (lf 3490145) (lf 936833390257618970) (lf 15436464296)) (node (lf 55531042086981) (lf 113258624057422) (lf 55531042086981) (lf 55531042086981)) (node (lf 696397) (lf 7516979258) (lf 696397) (lf 696397)))) (node (node (node (lf 172037) (lf 122610177982622) (lf 8456503380) (lf 172037)) (node (lf 14631002250) (lf 8389566517) (lf 846758097832820756) (lf 14631002250)) (node (lf 8707709976289488437388) (lf 3408255) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 8926494816) (lf 1679437) (lf 1679437))) (node (node (lf 1646737) (lf 13208400242012121219142) (lf 8456732768) (lf 1646737)) (node (lf 10478020867438598586380) (lf 115457101795695841518534718) (lf 8560181044298291658772) (lf 10478020867438598586380)) (node (lf 11363716799950764670996) (lf 94566926483500) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1712209) (lf 94566322176044) (lf 1712209) (lf 1712209))) (node (node (lf 918828891648401540) (lf 1958091) (lf 6936714439023520940044) (lf 918828891648401540)) (node (lf 122606352326811) (lf 3522869) (lf 118753161887766) (lf 122606352326811)) (node (lf 68723570810925) (lf 8926494778) (lf 68723570810925) (lf 68723570810925)) (node (lf 14899962058) (lf 8456192052) (lf 14899962058) (lf 14899962058))) (node (node (lf 5704687637) (lf 8523735143) (lf 6493947546356924235790) (lf 5704687637)) (node (lf 1384613) (lf 3457383) (lf 792723698129174564) (lf 1384613)) (node (lf 963883583378350274) (lf 119855693643860) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 53332690034767) (lf 112158508220492) (lf 53332690034767) (lf 53332690034767)))) (node (node (node (lf 1220741) (lf 12986944728738332016672) (lf 8456732756) (lf 1220741)) (node (lf 221205) (lf 8523800663) (lf 6936696429023057936404) (lf 221205)) (node (lf 1450033) (lf 3539327) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 126452763689062) (lf 8707800064226900869260) (lf 8707800064226900869260))) (node (node (lf 9597722763) (lf 62129454227529) (lf 5903624713299868942348) (lf 9597722763)) (node (lf 18144022421519) (lf 3260681) (lf 84666556301334) (lf 18144022421519)) (node (lf 11585104751533025091610) (lf 95666437783598) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 62128917192777) (lf 95665967759406) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 113811198828687) (lf 1941613) (lf 7969840193544191967244) (lf 113811198828687)) (node (lf 10805829785) (lf 3391803) (lf 6936714446720102334490) (lf 10805829785)) (node (lf 69823216705583) (lf 981896877879017548) (lf 69823216705583) (lf 69823216705583)) (node (lf 6107603021) (lf 8322285620) (lf 6107603021) (lf 6107603021))) (node (node (lf 1253401) (lf 16040911055) (lf 7969687072256372719630) (lf 1253401)) (node (lf 3959808043) (lf 3482023) (lf 7969876242132420296752) (lf 3959808043)) (node (lf 13490512069) (lf 8322187269) (lf 13490512069) (lf 13490512069)) (node (lf 69825498701903) (lf 963883576398102606) (lf 69825498701903) (lf 69825498701903)))) (node (node (node (lf 188423) (lf 107598678076773038304280612) (lf 117656200675414) (lf 188423)) (node (lf 2214764557) (lf 1024123) (lf 6936768486617095995412) (lf 2214764557)) (node (lf 11215841098488869093392) (lf 963857190602063902) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232238784583) (lf 8456732677) (lf 52232238784583) (lf 52232238784583))) (node (node (lf 10403045515) (lf 1049465172316979368) (lf 720652908340887564) (lf 10403045515)) (node (lf 34636696870935) (lf 3490079) (lf 87965091233814) (lf 34636696870935)) (node (lf 1548349) (lf 8926167092) (lf 1548349) (lf 1548349)) (node (lf 5704818709) (lf 95665833803822) (lf 5704818709) (lf 5704818709))) (node (node (lf 1187857) (lf 8389501029) (lf 720654007852515342) (lf 1187857)) (node (lf 94569275629700) (lf 3539291) (lf 846761396502233114) (lf 94569275629700)) (node (lf 1548449) (lf 981897977390645326) (lf 1548449) (lf 1548449)) (node (lf 794709) (lf 8322187322) (lf 794709) (lf 794709))) (node (node (lf 14563877013) (lf 13577312605488510992464) (lf 792711603903922190) (lf 14563877013)) (node (lf 26941055082509) (lf 3375485) (lf 8560181070686570725444) (lf 26941055082509)) (node (lf 14564335817) (lf 981902375437156438) (lf 14564335817) (lf 14564335817)) (node (lf 69825364451407) (lf 117654187327572) (lf 69825364451407) (lf 69825364451407))))) (node (node (node (node (lf 13020250244) (lf 122610245099727) (lf 126450683084884) (lf 13020250244)) (node (lf 50031738740763) (lf 13651140118578578866258) (lf 972855590743687182) (lf 50031738740763)) (node (lf 8707655931444491223180) (lf 3539325) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197963) (lf 1035947769988956250) (lf 13893197963) (lf 13893197963))) (node (node (lf 1646725) (lf 129757741613220) (lf 126452293746784) (lf 1646725)) (node (lf 172045) (lf 14093884496544902529086) (lf 7969840197942238478356) (lf 172045)) (node (lf 33538930286613) (lf 783720902088310828) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781650092566125297806) (lf 86867861733406) (lf 8781650092566125297806) (lf 8781650092566125297806))) (node (node (lf 5167751181) (lf 1958125) (lf 6936696424625011425292) (lf 5167751181)) (node (lf 52231030431767) (lf 3309873) (lf 936852081955274774) (lf 52231030431767)) (node (lf 68723570860077) (lf 8926167098) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564384921) (lf 95665833902126) (lf 14564384921) (lf 14564384921))) (node (node (lf 10805715085) (lf 15906480301) (lf 972855590743359502) (lf 10805715085)) (node (lf 3288670245) (lf 3514795) (lf 972862187813453850) (lf 3288670245)) (node (lf 1026930679425286276) (lf 113258624155726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1024085) (lf 8322285626) (lf 1024085) (lf 1024085)))) (node (node (node (lf 303109) (lf 122610177917086) (lf 126451354222676) (lf 303109)) (node (lf 270363) (lf 7852564533) (lf 5903651739295679725588) (lf 270363)) (node (lf 1433647) (lf 3441023) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 8926511200) (lf 114912724033677) (lf 114912724033677))) (node (node (lf 1384601) (lf 130857454854342) (lf 5460875833932270125068) (lf 1384601)) (node (lf 18144022454295) (lf 3416479) (lf 720660604922314774) (lf 18144022454295)) (node (lf 171527639466008) (lf 95666437521454) (lf 171527639466008) (lf 171527639466008)) (node (lf 62127843434573) (lf 94566322274348) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 25840603766799) (lf 1958059) (lf 6936768482219049484300) (lf 25840603766799)) (node (lf 122056529404046) (lf 3277113) (lf 127550328651798) (lf 122056529404046)) (node (lf 8389107765) (lf 8456192005) (lf 8389107765) (lf 8389107765)) (node (lf 14899962010) (lf 6443139124) (lf 14899962010) (lf 14899962010))) (node (node (lf 1220740) (lf 7449927759) (lf 6936669404126758780942) (lf 1220740)) (node (lf 15637749925) (lf 3285391) (lf 6936768495413189017636) (lf 15637749925)) (node (lf 1035941177416278210) (lf 125353251864660) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 69825498701915) (lf 112158508318796) (lf 69825498701915) (lf 69825498701915)))) (node (node (node (lf 1351813) (lf 827491) (lf 1035945568885276758) (lf 1351813)) (node (lf 4093861901) (lf 7986798679) (lf 720657308400746516) (lf 4093861901)) (node (lf 62125695688749) (lf 95666437472263) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062963875027697804) (lf 126452763705446) (lf 1062963875027697804) (lf 1062963875027697804))) (node (node (lf 10403029131) (lf 15638257893) (lf 666609714423037964) (lf 10403029131)) (node (lf 34636831121431) (lf 3293449) (lf 936833390257324054) (lf 34636831121431)) (node (lf 94905178124558541550600218) (lf 1026916381478387758) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 941365585509941392) (lf 95663149236270) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 783713206245908618) (lf 7584194661) (lf 5903624714399380570126) (lf 783713206245908618)) (node (lf 10805829777) (lf 3473723) (lf 6936768489915630878746) (lf 10805829777)) (node (lf 69823216705567) (lf 112159112527948) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389353557) (lf 8456503348) (lf 8389353557) (lf 8389353557))) (node (node (lf 3825410069) (lf 16040911023) (lf 8559982882616152113166) (lf 3825410069)) (node (lf 11745468587) (lf 3359091) (lf 118753161887800) (lf 11745468587)) (node (lf 14027399367) (lf 8926494804) (lf 14027399367) (lf 14027399367)) (node (lf 53332689936415) (lf 1035941170838765646) (lf 53332689936415) (lf 53332689936415)))) (node (node (node (lf 79791760605869320014184452) (lf 128108474179749) (lf 119855089713242) (lf 79791760605869320014184452)) (node (lf 270357) (lf 1040507) (lf 846758097833099284) (lf 270357)) (node (lf 11879702701) (lf 981871589111578654) (lf 11879702701) (lf 11879702701)) (node (lf 122609573945543) (lf 8926511228) (lf 122609573945543) (lf 122609573945543))) (node (node (lf 11476885643) (lf 909421) (lf 846753699786309644) (lf 11476885643)) (node (lf 52228882915351) (lf 3457325) (lf 846773490995822614) (lf 52228882915351)) (node (lf 33539064504365) (lf 119855693643828) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232641470535) (lf 963865984212058158) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 3288473615) (lf 7315693613) (lf 792711602964185102) (lf 3288473615)) (node (lf 125355601207428) (lf 3318163) (lf 7674692296060883664922) (lf 125355601207428)) (node (lf 1450145) (lf 113258623926350) (lf 1450145) (lf 1450145)) (node (lf 794701) (lf 117654187327546) (lf 794701) (lf 794701))) (node (node (lf 14563942553) (lf 13577312605488510992432) (lf 846754799298215950) (lf 14563942553)) (node (lf 90673421238059478307651620) (lf 3391869) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638077641) (lf 117656670437462) (lf 15638077641) (lf 15638077641)) (node (lf 69825364451359) (lf 117656066375764) (lf 69825364451359) (lf 69825364451359))))))
set_option maxRecDepth 524288 in
private def p9873 : Prog := (q (q (ReplayFast.packedGroup 6 0x3340948401081a0c940c18035039a08440c1851d01c6001409a816f00fe070201ac183039a07ac10383fd06020a54204826b05fe0c4417680e3080e018c1154029809e04a404181e7083e00a40e6403182b2014422c4029809e04a40f3841f019a020c002804f0106079c06683ab0252107c0f5842d00e607941f7813b0062106c214826b052a00a40d68035031e0a6c11880ed02be057408182a5075e0c4412d830e806b034c0f3829503ca0fbc01a8199008a074404083d500da0a9418682b9015a05041f3403583ce07941f78267075e0ab41f34029827600c410880290a3a032401b81630322066c01a8247034900de28e813b005200c410880c902ce098c0cb804b034a093c01b8029053603b40af815d05a90326064803702c605d414d4037806e0742018c207038e07440e9803082c707640c8413b800a04d628e802f01b211e4034819305be065a018c031005a019c064403181b200c406480cb806e022a064c193032e098c0b140838252079c0f2841f03060fba039c07f01b200b403380690252079c0f2841f07de065c0c98263000a059a027c1dd03c2013a038c07b00e10016002808b03a1013e094840303be0fb40c180cd03a207340f58415009e084c0398207082a0ea40e983d107ba05740ab814109f101ce1ff829500e60bfc209407381020ea4186850300e6055c1ee407387a20f740a08134809f1054094840303be0fb40c181cd03d607440408379019a0ea41ba80d30276081c1ff8301052a020c1de815905f60c4c15882bd0192032c039804f082608540af81b509e604bc27b40838252100c0ef83ed0306073409d820707fe10540f5827908260a540ef83ed030603341d482ff061a140c1ee808305ea0eb209dc4150252100c0ef83ed030607340f581d1010203341d480d307e6104c0d8821505c60b8428184ff02760f72024c0370091074e034851b03710336066812983a604a2066c1db019a0c2620081e7083d033618480cd06490fae12c8058864b07a40f383ea8613102c0f280cd07dd076e0ef81e103ba100c1f680cd830603320ecc2670092066a066c1d1019a0732098c209039904a60ed81d90815043609481308207040c125810c82f7019c024403b864a00ca000c001006500e601c803b04a503b60bd830881bb03b406e44798026019c01942d9805a1432091c15505b20aa208ec12302391136123824b0225058e0b181668847135422680910935103e15b82a485a70864169430f859609f211bc237053506a60f081e70775018e118829a80b30a340a182a280af103c211404b806a018c024804b00b2015c0c0827905e9066e0cd82490325068e0d181a885eb099c17a430b86b607f41b64309843e059a0bac16302ea08dc0b34059806a018c02c40d581aa148216dc5150267141409940fd893a126c07e84388577098414582a282eb05d416d413782a603d428782bb026d01f603e8070860301fc0e4802d01b10a3e05d847884eb09cc1e2422f84ea05ac117421d81b60a3c10e42fb82b20a7a09dc1570556091409d42f781ee044a17ac0f704a50a1e14382fc85e70944084402f805600bc06c42e784ca089a16fc26302cd0ade18482a282470adc00f405b807a016a090c123024200ca126c06901b104be075812e834709340d142db82c605c20e5c2a103950b5600982d485a70a5c28f42a985420b4a114c219045104de1508136853f0a7c154422b843208aa15cc30105710a1e1858286859b0b6c16642c185b60b0215ec2e705790b2e17a82f2858f0bec16542b785be0b1a143c2f7050d007e15b801e84d309a410c830e8a2f055c043813485cb0a7c1724133854204ca09dc2a1027504d6150813482730a8409c421d842e0872283c2710a2d012e009804a80df0054037404d80260132038c01500e1037600b80dc81bf005c06f41678032059a24bc29d0a0d1126030812e81ff097c06d80fe838f071c0e043158892029c24b42d985b20b6c18a42b3853a0aca294c1e706f5149e07a852582aa0b1614e82c48a4701dc0974345868a078c1a3425d85120974151c29d05450afe17a82be85a703d409942c585460b1429142b385660b4a18ac315054d0b0e18582c280d701ac09742e985ea0ba2114c26d04510e4e14782f985f60be41434329828e050c19442dd872600ca0e5c13703960b6416d82dc85db0bd4176452385a6148614f8132845b0864116451f82d208a2168c2df05a10bfe13582a4855f0abc17f42b385660bf415141a780aa069a155c29f05551476016851b80620362172c27105550ac615882e48a3306140e642a7853e0a4c13682a6861f08cc11542eb85d60c3a28bc29504020a9228ac29f054d0c26162830885d70bec17542ef81ea0442116c16904590b3e10481c2854b0a7c15242c586160bf215ac2f5058904be097801f059e0bbc15a4513802e03b406f451181ee099c0c18252833f05dc0cf81b882f305e401941018202012216ac0490096099c08240498026012215dc2d506020aea287c15300a2032a156c29f02ae020c28282ac8a1b00a40e441ab84f206aa285c089000d035618582d2819f0354067440f83ba103a284c29f02aa09cc07a82ab0a0a04da0a2c18303a1020e14f81570106051407981368a0f0a34130814d05451416186850386020b52280c185040e073227fc30b0611) (q (ReplayFast.packedGroup 6 0x6402380230012009c139834d01ea0aa406f82d6804700240354019827a006200ac0270046005400b849900a213bc09384ec80a3004c00b844b002a12640ae809d09d5009e01180090732011c08a8117065a032409e834d02aa03d40b380d505060b24028812c804700040108013002e00940118115024a056c00cc0d300120e6402382730026006409f838d0722009c12b82f1050206b40d9835704ce0652011c0090732011c00a80130046045c19680c902ba0d340aa80ac804700241cc804704e6009c17880230722005c00c8135044a095404140278012011c13982c3069a0554177402384ae0ddc1c680230032009c13f8281046208cc10d81b1072a0d9c11783810392071427a406b82aa0d32028c06d06ed011e0008339001303ec099804704b20024028806b01a20caa035c05101f6011c12c808d00d60d1c06d818303ae0d2206dc0fb04ce05d2046c1e7067901ae0a1808680a300041978001008e0cc41f58305059603ec004832704b209ac009801900a2045414081ad033501461338013002e0734083400981f604cc023825904d600040048051062e0cd4198814701e604ec182830305d20afc16582c7065e023408c811b01de0cdc06d8199046a04ac035812c81df03c407d408d8002005c00c827f01fe08c4077833680a303ec099804704b209ac00b8019029a045c19d808d00a20c141a582cb04c6020c111413385160a24078836e81f7000407d804704b20d140a4808782aa021a07dc1e9066503461948526810f03d4099404783ce0dca000c04703ce0002023c001002a004c00b8019004a009c068834100da011c19680f7027e038c0b18399072208f4133808706ae0594254404786820054009801701f605440a584390722011c078835682d309ac13f413f802e006417340878466021a068c341027a0d3409f81f7065900061bb80d1067a0a3401280230042009c000800306e609ac12c840f0526038c1b840d1867a050c1a3408d892e0a8c0a3833a810f038c1ca403b842e0e4a01ac4d3051e12f2001c529073d0006019803b06f6021c01d803500660004001836d03f60daa001c00303d605a2000c035010e01540f58000810f00ec0198087061600cc0018035011a0b3c071816e811b021c01d803306b608041b5408780760dec019403b806a00cc001803b011a038c0b782cf010e0da41c781ed0715021e043838503ea0d72046c03b03d600d402a800181a200040b68131011905b60c2808c810f07bc0fe835e807700cc01a803b031a000c0f5808706b207ec100835506a205a60da80e302e1021e0198087031a000c0bb80e302da08f40c08169035e08041b1823306c906be1cd8233072d05a600a8019035e0da41cb8169095a06f427e41af8402079c1b3418185ba08041b04177806a00cc00181eb030205da0c6c1e70701021e01d8033010e03c41a94087806600ec01a81eb031a08040718003002e0064113824904c6021c1a8418d86b203c61318134807700d4019800303d600ec078818502ef038c04340f181e2078c1c040f1800605b4071818d002a05dc1b4839702d206dc1cd81af01e212aa0bbc20103e500ee01d8177073e075c1c5417783f6078c1c4403b83aa0df201ac033006a05dc01d81f90a020c740f8832083f30c640fa832082ef00d40bb803283e7078c1b3417782ee07cc10181f90a020dfa0f9c177071e07cc280838283ef047c064417782ee08140fc835e82ef0da40fb838e806b00cc01a817703fe0dec0ff81d7073d05de01980350636075c191403587120e2c071838704da0a4c18f833f06da0a441a48157028600d2094c17702520c220efc07b01b101fe03f80d883b700b40ecc40d03ce10b2016c1e103ba1052015c02d005608f20cbc0eb089105f60be81b882ef078409481dd0805021e0438177032d074e039850b039d053e0a781ca8217042c09641cd84a2092c0ba413384e604ca0bbc17702e1070e14b81c282730acc09c41338266145414182c48397096415141c384de08b2045c295081d00f601e808a8383081417241b5830a065a0d2c1a507c506ae0f881a7852a0bfa0d2c1dd07b5016e0ab805a8333097c10e4105823e04120cbc0550355064e135827c832309dc288410581ee04120c7c055023e05ae13c82f680b7145c282805a809f05ac0e14035806a013a0c4c26b04e20fe20bac019002606620a5c0db0296126a0b3c15504e603d416d411380aa09e4043825102250426127810882c7047c083414d828e03cc13085248277051c15d4137850e016209ac019002e089a088c183032d042e166830681db0a2c14e81bb01d903c6036834281df098c11140ed84320a5c17c40df856a0442069c24904a2042a064c0170026040a056c315013e028421d408784f2069a041c23104fd01ce0c481cc80b707fc04382ab053e09141218285039501460a680f1022e125c07f82c1060d013e15b8514806303bc018404584de0b4a020c293045100fe2058259081100d611f824105b500c610f80de8053010401f8252800b03340698129009e00a420083a708160c940c18071081a00141dd803507e2074402d8205010200c4054813707b100d6066804f005204a42008005077610341d3815900e200d40228095015214241ec4045881605742508037829e0f3a01ac1eb0a31001602780290816) (ReplayFast.packedGroup 6 0x1d4006804b002e002c0b98015003a00ac0cb8008800f000400d80390086057c012844d002603640ef8075003202bc055802901ee00440b9801f00060414018802101d604bc05a80068043130c26d80bb08fd000e0af844d009a05ec0018048803f05cc0878027001600ac06e80eb003e011421140138002057c00d80390086043c02e8067004e03740388013002e0024005802b084605cc01680210032007c022c11d05a2014c07e404382be009403f8065053200a200dc001027a0094002801b006b012c01a403981be03ea014c0a300d609ec014803908ee02f40364039818a030425d402980d6028c13d8039005100960228024805313a4272827b09b1000e13c8029000500ce02183a500660f32021c051008605541d0405182ae05640284047808e132427180bd09f5011e02384dd018e12ca02ac20d03a206141084051877207741db4047818602fc2624039899e02ec24440038072000a01fc06503bd00961d581e70049007e0b98079003d009e0818083011a011a012c3d9079e009400083a6804b102c013803f00b20bf427f840d02ae0092013c4010816050c02d840c804b0a9c0e0840707e2009401383fc809f0a340a1810b07d501260a2820e808b07740f083a8808301a40cf4023804602b405c80c5014d008e01180948077120426280bb09b900de05484390132124a016c0eb01ce13c2015c0f90056025c0528490805710dc04984428047028404f842e804301e403b84a68023017c0308482800f0044251400182520004098818b0412001a00dc09d013603c200cc01d0036118200bc4e108aa02442534015891a12cc048843e8027137c252809108a5002624e844f0122135a000c001002a004c0ee83fe8003004c00b81e10002004c068801303ba00240d5831105da070c20840098026038c00440018002005400981dd07e5005e016801280030004094400981d20a540ee81e107a200241ee401583c2004a003c073000d000610580008027076407d8017002a004c212805104d6008c03181eb054a0c44176822a802701440f5826b054a0c34157801303ce0f3a00bc01503d6005c1f283df07ce069c18682af00260f2a00bc017083210a40a480e30111005e00a81eb006e005c20d829502ce038c1e3401784d6096404380e307660efc146808a802b00dc01d804501f6008c00c841b05361094216823100420fec0c7805502a2033c07080170472005200bc02b047a005c0bf81a28033006420e83d7084e013c18180ed0819006602b823100320a2c06a401984d6014412c81cb081e0c1418182ed059605a40c98115035a044c00c841707ea067402040198402012200ac019002a035c0b0405780460a6a024c3f101da0fda01dc0450046015c069803b07d20f241eb80f5051a01f404081cf010900ee02b8049053608c401d823b01c900ee02882590162072c207830506060bb401d83e104d2069201dc051010e0efc1e083c3076601040df803a81630a3414483d2808b038c0798037004608dc022808988560f9405b83c4808b02241dc83bb078e0f041d983c9051606ec12c8217052a0112044c08901b60f9a044c0db016e10b203ec2590271014614a8293082d008e09480ef00460512024c26b04e9008e09480ff03d60334105808903b601f416c8023009205440284023831202c416c808101de0a6407d803700460f641f383df05160964045402384ce044428481070322047c0b08101004602cc079c3fd03ce106a059c29501e60c4418682ed055e02cc1fd81c3084902ce12e80b2820f06a41e340ff800204a202bc4190856015c1f283c5052e059a07dc42903ce102207cc451093e024426d4085884202141f4400d89be13e405e84c680170034005843881ef03dc07c84cd0176121a07cc0bd0182119a023c0470a2503de23a84e7018a12e206dc1db03ce036c1ec40f383120a92078c44701321342059c1e7080900de01b81e7016503be19283ef03ca102a01bc037081503a60f081dd0779037e0f080d080770a8401d40db807e021c1dd40d5851a0f3a069c0d3078d03460ee841280d701ac06840d3885a0f9c091842480a701dc02940d188fa117c05e846c819301a40dc40a7887a029c24540958862029c22b408f811e025422080a7091d025604c8095086902de14a8166816b003429140a9812a02a2059c3e702820f52058c2d902f9023e04f808f014210ca054c0a701521112051c0a3096e11cc06284e4814702c405184648163030405d84ca815f11ec26b80bb097d02ae26384830176137a051c0bd09090276051809c8137026c0558440813b02840478444811b09241794083848e0422028c08300a202a405584348107028c04f80a10871014622380a70929013e14681ca806b014401a804f08d60314257406d88ca09ec234406b80d6136406284b080d7030405d84c080a3013c02880b9016e116a029c0e90219014625a84d3016a11c2027c04f018202cc05e845c809f00d405880af08c5011e07b826504a5011614e813680870ec40ac83a28067054c1da4027852a080c14f4025840e013a011c2650441008602282eb0a0d000600081d2800f000400340198002048200bc00102f10056000803280270a340a74003830e03e402980428003000400140098282059a000c0090682009c00080210026005c0128015024a))) (q (ReplayFast.packedGroup 2 0x1c401b40038002006c0ae80030072010c28e802f02be0094025847900ea006405780ab004200ec07b801102e603ac0198051032e02d4007839d009e0d3a001c15d000214740af801b004a001c12680690192068403d816b0076000c00a80c5017a11ba003c001003600e4021815f004a001c032803f01b2) (q (ReplayFast.packedGroup 1 0x9401e8022800f00040658003800600040128035000601bc04740038006006c0ae8001008e0092001c0010006010412681c700a9000e00d815d0006) (ReplayFast.packedGroup 0 0xa01bc00380010006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9873 : (runProg 5 (evenMask 217) (s9873,get4 s9873 0) p9873).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  intro h14 h46 h64 h75 h78 h91 h95 h96 h106 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u92 := (R u124 (R u96 (R u91 Z1427 91) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u89 := (R (R (R (R u91 (R Z1390 u75 75) 91) u92 92) u95 95) u123 123)
  have u83 := (R (R (R (R u91 (R Z1392 u75 75) 91) u92 92) u95 95) u123 123)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u67 := (R u83 (R u68 (R u65 Z117 65) 68) 83)
  have u81 := (R u89 (R u83 (R u65 Z851 65) 83) 89)
  have u19 := (R u83 Z917 83)
  have u25 := (R u89 Z1235 89)
  have u90 := (R u121 (R u91 (R u89 Z1265 89) 91) 121)
  have u93 := (R u121 (R u91 (R u89 Z1274 89) 91) 121)
  have u73 := (R u121 (R u91 (R u89 Z1277 89) 91) 121)
  have good : Claims4 f s9873 := ⟨⟨⟨⟨⟨(R u65 Z20 65),Z2418,(R (R Z5761 u106 106) u112 112),(R u65 Z20 65)⟩,⟨Z599,(R Z2883 u64 64),(R Z6992 u95 95),Z599⟩,⟨Z1119,Z3875,Z1119,Z1119⟩,⟨(R u117 Z1900 117),(R Z4614 u126 126),(R u117 Z1900 117),(R u117 Z1900 117)⟩⟩,⟨⟨(R u68 Z164 68),(R (R Z2608 u113 113) u122 122),(R (R Z5822 u112 112) u127 127),(R u68 Z164 68)⟩,⟨(R u46 (R u14 Z667 14) 46),(R u57 (R u53 Z3123 53) 57),(R Z7128 u95 95),(R u46 (R u14 Z667 14) 46)⟩,⟨(R u96 Z1213 96),(R Z4094 u112 112),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2012,(R Z4921 u90 90),Z2012,Z2012⟩⟩,⟨⟨(R u65 Z219 65),(R u53 Z2725 53),Z6764,(R u65 Z219 65)⟩,⟨Z719,Z3534,(R (R Z7229 u75 75) u95 95),Z719⟩,⟨(R u14 Z1506 14),(R (R Z4306 u90 90) u126 126),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R (R Z2239 u75 75) u105 105) u123 123),(R Z5292 u112 112),(R (R (R Z2239 u75 75) u105 105) u123 123),(R (R (R Z2239 u75 75) u105 105) u123 123)⟩⟩,⟨⟨(R u4 Z353 4),(R u53 Z2762 53),(R Z6907 u75 75),(R u4 Z353 4)⟩,⟨(R u91 (R u83 Z948 83) 91),Z3758,Z7357,(R u91 (R u83 Z948 83) 91)⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),Z4530,(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨(R u46 (R u14 Z2364 14) 46),(R (R Z5566 u93 93) u112 112),(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩⟩⟩,⟨⟨⟨Z35,Z2440,(R (R (R Z5770 u106 106) u112 112) u120 120),Z35⟩,⟨Z640,(R u57 Z2951 57),(R Z7007 u95 95),Z640⟩,⟨Z1126,Z3880,Z1126,Z1126⟩,⟨(R u117 Z1914 117),(R Z4642 u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩⟩,⟨⟨(R u68 Z168 68),Z2634,(R (R (R Z5848 u112 112) u120 120) u126 126),(R u68 Z168 68)⟩,⟨(R u46 (R u14 Z671 14) 46),(R Z3234 u64 64),Z7150,(R u46 (R u14 Z671 14) 46)⟩,⟨Z1302,(R Z4126 u90 90),Z1302,Z1302⟩,⟨Z2028,(R (R Z5019 u106 106) u126 126),Z2028,Z2028⟩⟩,⟨⟨(R Z275 u78 78),(R u117 Z2740 117),(R Z6784 u95 95),(R Z275 u78 78)⟩,⟨Z728,Z3563,(R Z7254 u75 75),Z728⟩,⟨(R u14 Z1510 14),(R Z4390 u93 93),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z5297 u112 112) u127 127),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩⟩,⟨⟨(R u68 Z378 68),(R u53 Z2807 53),(R Z6915 u75 75),(R u68 Z378 68)⟩,⟨(R u4 Z984 4),Z3780,(R Z7368 u95 95),(R u4 Z984 4)⟩,⟨Z1782,(R Z4550 u127 127),Z1782,Z1782⟩,⟨(R u46 (R u14 Z2368 14) 46),(R (R (R Z5571 u93 93) u112 112) u127 127),(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z2452 u112 112) u127 127),(R (R Z5781 u106 106) u126 126),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u14 Z657 14),(R u57 Z2956 57),(R Z7057 u92 92),(R u14 Z657 14)⟩,⟨(R Z1151 u19 19),Z3884,(R Z1151 u19 19),(R Z1151 u19 19)⟩,⟨(R Z1971 u110 110),(R Z4686 u126 126),(R Z1971 u110 110),(R Z1971 u110 110)⟩⟩,⟨⟨(R u68 Z172 68),Z2666,Z6716,(R u68 Z172 68)⟩,⟨Z707,Z3337,(R Z7176 u75 75),Z707⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z4198 u93 93),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2038,(R (R Z5194 u90 90) u93 93),Z2038,Z2038⟩⟩,⟨⟨Z301,(R u117 Z2751 117),(R Z6829 u92 92),Z301⟩,⟨(R (R Z757 u75 75) u95 95),Z3586,Z7297,(R (R Z757 u75 75) u95 95)⟩,⟨(R (R (R (R Z1551 u78 78) u90 90) u93 93) u126 126),Z4470,(R (R (R (R Z1551 u78 78) u90 90) u93 93) u126 126),(R (R (R (R Z1551 u78 78) u90 90) u93 93) u126 126)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z5380 u90 90) u106 106) u126 126),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R u53 Z2820 53),(R Z6923 u95 95),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u53 Z1027 53),Z3826,(R Z7512 u92 92),(R u53 Z1027 53)⟩,⟨(R Z1815 u67 67),(R Z4570 u106 106),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2407,(R (R Z5710 u106 106) u112 112),Z2407,Z2407⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 (R u53 Z2518 53) 57),(R (R Z5798 u112 112) u120 120),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u46 (R u14 Z661 14) 46),(R u128 (R u124 Z3095 124) 128),Z7083,(R u46 (R u14 Z661 14) 46)⟩,⟨Z1195,Z4078,Z1195,Z1195⟩,⟨(R Z1975 u110 110),(R (R Z4714 u120 120) u126 126),(R Z1975 u110 110),(R Z1975 u110 110)⟩⟩,⟨⟨(R u65 Z207 65),(R u124 Z2706 124),Z6738,(R u65 Z207 65)⟩,⟨Z713,Z3452,(R Z7183 u75 75),Z713⟩,⟨(R Z1472 u25 25),(R Z4246 u126 126),(R Z1472 u25 25),(R Z1472 u25 25)⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z5228 u93 93) u112 112),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩⟩,⟨⟨(R Z329 u67 67),(R u53 Z2755 53),(R Z6892 u95 95),(R Z329 u67 67)⟩,⟨(R (R Z806 u78 78) u112 112),Z3596,(R Z7334 u95 95),(R (R Z806 u78 78) u112 112)⟩,⟨Z1573,(R Z4510 u127 127),Z1573,Z1573⟩,⟨(R u46 (R u14 Z2355 14) 46),(R (R (R Z5544 u93 93) u106 106) u112 112),(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩⟩,⟨⟨(R u4 Z566 4),(R u117 Z2848 117),(R Z6937 u95 95),(R u4 Z566 4)⟩,⟨(R u117 Z1065 117),Z3837,(R Z7735 u95 95),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),(R (R Z4583 u106 106) u126 126),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2411,(R (R Z5734 u112 112) u120 120),Z2411,Z2411⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2420,(R (R Z5766 u106 106) u126 126),(R u65 Z23 65)⟩,⟨(R u14 Z602 14),(R u57 Z2914 57),Z6995,(R u14 Z602 14)⟩,⟨Z1123,Z3876,Z1123,Z1123⟩,⟨(R u117 Z1905 117),(R Z4618 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩⟩,⟨⟨(R u68 Z165 68),(R Z2609 u113 113),(R (R Z5843 u112 112) u120 120),(R u68 Z165 68)⟩,⟨(R u46 (R u14 Z668 14) 46),(R Z3180 u64 64),Z7129,(R u46 (R u14 Z668 14) 46)⟩,⟨(R u96 Z1216 96),(R Z4114 u126 126),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2025,(R (R Z4938 u90 90) u93 93),Z2025,Z2025⟩⟩,⟨⟨Z225,(R u53 Z2728 53),(R Z6768 u92 92),Z225⟩,⟨Z721,Z3536,(R (R Z7238 u75 75) u92 92),Z721⟩,⟨Z1507,(R (R Z4310 u90 90) u127 127),Z1507,Z1507⟩,⟨(R (R (R Z2241 u75 75) u105 105) u123 123),(R Z5293 u112 112),(R (R (R Z2241 u75 75) u105 105) u123 123),(R (R (R Z2241 u75 75) u105 105) u123 123)⟩⟩,⟨⟨(R u68 Z361 68),(R u117 Z2785 117),(R (R Z6908 u75 75) u95 95),(R u68 Z361 68)⟩,⟨(R u91 (R u83 Z961 83) 91),Z3759,Z7359,(R u91 (R u83 Z961 83) 91)⟩,⟨(R u65 Z1689 65),Z4534,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u46 Z2365 46),(R (R Z5567 u93 93) u112 112),(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z2442,(R (R (R Z5772 u106 106) u112 112) u126 126),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R (R Z646 u73 73) u78 78) u93 93),(R u57 Z2952 57),(R Z7038 u75 75),(R (R (R Z646 u73 73) u78 78) u93 93)⟩,⟨Z1127,Z3881,Z1127,Z1127⟩,⟨(R u117 Z1917 117),(R Z4646 u127 127),(R u117 Z1917 117),(R u117 Z1917 117)⟩⟩,⟨⟨(R u68 Z169 68),(R Z2635 u19 19),(R (R (R Z5849 u112 112) u120 120) u127 127),(R u68 Z169 68)⟩,⟨(R u46 (R u14 Z672 14) 46),(R Z3235 u64 64),Z7152,(R u46 (R u14 Z672 14) 46)⟩,⟨(R Z1310 u25 25),(R Z4134 u93 93),(R Z1310 u25 25),(R Z1310 u25 25)⟩,⟨Z2029,(R (R Z5040 u112 112) u126 126),Z2029,Z2029⟩⟩,⟨⟨(R Z276 u78 78),(R u117 Z2741 117),Z6794,(R Z276 u78 78)⟩,⟨Z729,Z3566,(R (R Z7259 u75 75) u95 95),Z729⟩,⟨(R u14 Z1517 14),(R Z4398 u93 93),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2321,(R (R (R Z5333 u90 90) u93 93) u112 112),Z2321,Z2321⟩⟩,⟨⟨Z456,(R u53 Z2808 53),Z6917,Z456⟩,⟨(R u4 Z987 4),Z3787,Z7399,(R u4 Z987 4)⟩,⟨Z1808,(R Z4554 u106 106),Z1808,Z1808⟩,⟨Z2401,(R (R Z5665 u106 106) u112 112),Z2401,Z2401⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u46 Z2465 46),(R (R (R Z5784 u106 106) u120 120) u126 126),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u14 Z658 14),(R u57 Z3010 57),Z7058,(R u14 Z658 14)⟩,⟨(R Z1179 u95 95),Z3885,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z1972 u110 110),(R Z4690 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩⟩,⟨⟨(R u68 (R Z174 u67 67) 68),Z2667,Z6732,(R u68 (R Z174 u67 67) 68)⟩,⟨Z708,Z3341,(R Z7178 u75 75),Z708⟩,⟨(R Z1469 u25 25),Z4206,(R Z1469 u25 25),(R Z1469 u25 25)⟩,⟨Z2044,(R (R Z5201 u90 90) u112 112),Z2044,Z2044⟩⟩,⟨⟨Z323,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z6842,Z323⟩,⟨Z758,Z3589,(R Z7298 u95 95),Z758⟩,⟨Z1567,Z4478,Z1567,Z1567⟩,⟨(R u46 (R u14 Z2352 14) 46),(R (R Z5397 u90 90) u112 112),(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩⟩,⟨⟨Z500,(R u53 Z2821 53),Z6926,Z500⟩,⟨(R u53 Z1032 53),Z3829,(R Z7655 u95 95),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R (R Z4574 u106 106) u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2408,(R (R Z5715 u106 106) u126 126),Z2408,Z2408⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z2576,(R (R Z5800 u112 112) u126 126),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u46 (R u14 Z662 14) 46),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z7085,(R u46 (R u14 Z662 14) 46)⟩,⟨Z1198,(R Z4082 u106 106),Z1198,Z1198⟩,⟨(R Z1976 u110 110),(R (R Z4718 u120 120) u127 127),(R Z1976 u110 110),(R Z1976 u110 110)⟩⟩,⟨⟨(R u65 Z208 65),(R u124 Z2707 124),(R Z6739 u95 95),(R u65 Z208 65)⟩,⟨Z716,Z3462,(R Z7186 u75 75),Z716⟩,⟨(R Z1473 u25 25),(R (R Z4258 u90 90) u93 93),(R Z1473 u25 25),(R Z1473 u25 25)⟩,⟨(R u57 Z2086 57),(R (R Z5270 u106 106) u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R Z333 u67 67),(R u53 Z2757 53),(R Z6901 u75 75),(R Z333 u67 67)⟩,⟨Z882,Z3620,(R Z7343 u92 92),Z882⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z4514 u106 106),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u46 (R u14 Z2358 14) 46),(R (R Z5546 u93 93) u106 106),(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩⟩,⟨⟨(R u68 Z583 68),Z2878,Z6972,(R u68 Z583 68)⟩,⟨Z1076,Z3861,(R Z7738 u95 95),Z1076⟩,⟨(R u68 Z1860 68),(R (R Z4586 u106 106) u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2413,(R (R Z5736 u112 112) u126 126),Z2413,Z2413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z2421,(R (R Z5768 u106 106) u112 112),(R u65 Z30 65)⟩,⟨(R u14 Z609 14),(R u57 Z2921 57),(R Z7003 u95 95),(R u14 Z609 14)⟩,⟨Z1124,Z3877,Z1124,Z1124⟩,⟨(R u117 Z1911 117),(R Z4622 u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩⟩,⟨⟨(R u68 Z166 68),(R (R Z2610 u113 113) u122 122),(R (R Z5845 u112 112) u126 126),(R u68 Z166 68)⟩,⟨(R u14 Z669 14),(R Z3232 u64 64),Z7131,(R u14 Z669 14)⟩,⟨(R Z1231 u120 120),(R Z4118 u127 127),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2026,(R (R Z4951 u90 90) u127 127),Z2026,Z2026⟩⟩,⟨⟨Z228,(R u53 Z2729 53),Z6769,Z228⟩,⟨Z722,Z3540,(R (R Z7248 u75 75) u95 95),Z722⟩,⟨(R u14 Z1508 14),(R Z4374 u93 93),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2243,(R (R Z5294 u112 112) u120 120),Z2243,Z2243⟩⟩,⟨⟨(R u68 Z365 68),(R u117 Z2786 117),(R Z6911 u75 75),(R u68 Z365 68)⟩,⟨(R u83 (R (R Z966 u67 67) u81 81) 83),Z3762,(R Z7364 u95 95),(R u83 (R (R Z966 u67 67) u81 81) 83)⟩,⟨Z1729,(R Z4538 u120 120),Z1729,Z1729⟩,⟨(R u46 (R u14 Z2366 14) 46),(R (R (R Z5568 u93 93) u112 112) u120 120),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z2450 u112 112) u127 127),(R (R (R Z5773 u106 106) u112 112) u127 127),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R (R Z650 u73 73) u78 78) u93 93),(R u57 Z2953 57),(R Z7043 u75 75),(R (R (R Z650 u73 73) u78 78) u93 93)⟩,⟨Z1128,Z3882,Z1128,Z1128⟩,⟨Z1924,(R (R Z4666 u112 112) u126 126),Z1924,Z1924⟩⟩,⟨⟨(R u68 Z170 68),(R Z2639 u19 19),(R (R (R Z5852 u112 112) u126 126) u127 127),(R u68 Z170 68)⟩,⟨(R u14 Z673 14),Z3237,Z7156,(R u14 Z673 14)⟩,⟨(R Z1313 u25 25),(R Z4182 u126 126),(R Z1313 u25 25),(R Z1313 u25 25)⟩,⟨Z2030,(R (R Z5155 u106 106) u126 126),Z2030,Z2030⟩⟩,⟨⟨(R Z280 u78 78),(R u117 Z2744 117),Z6796,(R Z280 u78 78)⟩,⟨Z735,Z3570,(R (R Z7260 u75 75) u95 95),Z735⟩,⟨Z1518,(R (R Z4414 u93 93) u126 126),Z1518,Z1518⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z5339 u90 90) u93 93) u127 127),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩⟩,⟨⟨(R u14 Z459 14),(R u53 Z2817 53),Z6920,(R u14 Z459 14)⟩,⟨(R u83 (R u68 Z999 68) 83),Z3789,(R Z7501 u92 92),(R u83 (R u68 Z999 68) 83)⟩,⟨(R Z1813 u67 67),(R Z4558 u106 106),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2403,(R (R Z5670 u106 106) u126 126),Z2403,Z2403⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z2479 u64 64),(R (R (R Z5788 u106 106) u126 126) u127 127),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u46 (R u14 Z659 14) 46),(R u57 Z3011 57),Z7072,(R u46 (R u14 Z659 14) 46)⟩,⟨Z1182,Z3886,Z1182,Z1182⟩,⟨Z1973,(R Z4702 u126 126),Z1973,Z1973⟩⟩,⟨⟨(R u65 Z202 65),Z2678,Z6733,(R u65 Z202 65)⟩,⟨Z710,Z3355,(R (R Z7179 u75 75) u95 95),Z710⟩,⟨(R Z1470 u25 25),(R Z4214 u106 106),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2047,(R (R Z5207 u90 90) u127 127),Z2047,Z2047⟩⟩,⟨⟨Z327,Z2753,Z6843,Z327⟩,⟨(R u96 Z790 96),Z3591,Z7310,(R u96 Z790 96)⟩,⟨Z1568,Z4482,Z1568,Z1568⟩,⟨(R u46 Z2353 46),(R (R (R Z5401 u90 90) u112 112) u126 126),(R u46 Z2353 46),(R u46 Z2353 46)⟩⟩,⟨⟨Z546,(R u117 Z2844 117),Z6927,Z546⟩,⟨(R u53 Z1038 53),Z3830,Z7662,(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),(R (R Z4581 u106 106) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2409,(R Z5718 u112 112),Z2409,Z2409⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z2582,(R (R Z5801 u112 112) u127 127),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u14 Z663 14),(R u57 (R u53 Z3110 53) 57),Z7108,(R u14 Z663 14)⟩,⟨(R Z1203 u32 32),Z4086,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1982,(R (R Z4729 u126 126) u127 127),Z1982,Z1982⟩⟩,⟨⟨(R u65 Z212 65),(R Z2715 u120 120),(R Z6749 u75 75),(R u65 Z212 65)⟩,⟨Z717,Z3465,(R (R Z7193 u75 75) u95 95),Z717⟩,⟨Z1500,(R (R Z4274 u90 90) u106 106),Z1500,Z1500⟩,⟨(R u46 Z2154 46),(R (R Z5275 u106 106) u126 126),(R u46 Z2154 46),(R u46 Z2154 46)⟩⟩,⟨⟨Z334,(R u53 Z2758 53),(R Z6902 u75 75),Z334⟩,⟨(R (R Z911 u81 81) u90 90),Z3741,(R Z7353 u95 95),(R (R Z911 u81 81) u90 90)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z4522,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u46 (R u14 Z2361 14) 46),(R (R (R Z5549 u93 93) u106 106) u126 126),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩⟩,⟨⟨(R u68 Z587 68),(R Z2880 u64 64),(R Z6973 u95 95),(R u68 Z587 68)⟩,⟨Z1088,Z3873,Z7801,Z1088⟩,⟨(R u68 Z1862 68),Z4590,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2415,(R (R Z5754 u106 106) u112 112),Z2415,Z2415⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z2438,(R (R Z5769 u106 106) u112 112),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z615,(R u57 (R Z2929 u25 25) 57),(R Z7004 u95 95),Z615⟩,⟨Z1125,Z3879,Z1125,Z1125⟩,⟨(R u117 Z1913 117),Z4630,(R u117 Z1913 117),(R u117 Z1913 117)⟩⟩,⟨⟨(R u68 Z167 68),(R (R Z2611 u113 113) u122 122),(R (R Z5846 u112 112) u127 127),(R u68 Z167 68)⟩,⟨(R u46 (R u14 Z670 14) 46),(R Z3233 u64 64),Z7132,(R u46 (R u14 Z670 14) 46)⟩,⟨Z1300,Z4122,Z1300,Z1300⟩,⟨Z2027,(R (R Z5014 u106 106) u112 112),Z2027,Z2027⟩⟩,⟨⟨(R u14 Z248 14),(R u117 Z2737 117),Z6783,(R u14 Z248 14)⟩,⟨Z724,Z3550,(R Z7251 u75 75),Z724⟩,⟨Z1509,(R (R Z4382 u93 93) u106 106),Z1509,Z1509⟩,⟨(R u124 Z2278 124),(R (R Z5296 u112 112) u126 126),(R u124 Z2278 124),(R u124 Z2278 124)⟩⟩,⟨⟨(R u68 Z371 68),(R u117 Z2789 117),(R Z6912 u75 75),(R u68 Z371 68)⟩,⟨(R u4 Z982 4),Z3763,(R Z7365 u95 95),(R u4 Z982 4)⟩,⟨(R Z1762 u106 106),(R Z4546 u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u46 (R u14 Z2367 14) 46),(R (R (R Z5570 u93 93) u112 112) u126 126),(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z2451 u112 112) u127 127),(R (R Z5779 u106 106) u120 120),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u46 (R u14 Z656 14) 46),(R u57 Z2955 57),Z7053,(R u46 (R u14 Z656 14) 46)⟩,⟨Z1129,Z3883,Z1129,Z1129⟩,⟨Z1963,(R (R Z4670 u112 112) u127 127),Z1963,Z1963⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z2660 u113 113) u123 123),Z6713,(R u68 Z171 68)⟩,⟨Z706,Z3331,(R Z7173 u75 75),Z706⟩,⟨(R (R (R Z1419 u27 27) u32 32) u60 60),(R Z4190 u90 90),(R (R (R Z1419 u27 27) u32 32) u60 60),(R (R (R Z1419 u27 27) u32 32) u60 60)⟩,⟨Z2033,(R (R Z5176 u112 112) u126 126),Z2033,Z2033⟩⟩,⟨⟨Z289,(R u117 Z2745 117),Z6819,Z289⟩,⟨(R (R Z756 u75 75) u95 95),Z3585,(R (R Z7263 u75 75) u95 95),(R (R Z756 u75 75) u95 95)⟩,⟨(R u14 Z1519 14),(R (R Z4417 u93 93) u127 127),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z5375 u90 90) u106 106) u112 112),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩⟩,⟨⟨(R (R (R (R Z491 u73 73) u78 78) u90 90) u106 106),(R u53 Z2818 53),Z6922,(R (R (R (R Z491 u73 73) u78 78) u90 90) u106 106)⟩,⟨(R u68 Z1012 68),Z3823,Z7502,(R u68 Z1012 68)⟩,⟨(R Z1814 u67 67),(R Z4566 u106 106),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2404,(R (R Z5691 u112 112) u126 126),Z2404,Z2404⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 (R u53 Z2512 53) 57),(R Z5797 u112 112),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u14 Z660 14),(R u57 Z3013 57),(R Z7073 u95 95),(R u14 Z660 14)⟩,⟨Z1186,Z3907,Z1186,Z1186⟩,⟨(R Z1974 u110 110),(R Z4706 u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩⟩,⟨⟨(R u65 Z206 65),(R u124 Z2694 124),(R Z6737 u92 92),(R u65 Z206 65)⟩,⟨Z711,Z3357,(R Z7182 u75 75),Z711⟩,⟨Z1471,Z4230,Z1471,Z1471⟩,⟨(R Z2079 u120 120),(R (R Z5225 u93 93) u106 106),(R Z2079 u120 120),(R Z2079 u120 120)⟩⟩,⟨⟨(R Z328 u67 67),(R u53 Z2754 53),Z6886,(R Z328 u67 67)⟩,⟨(R u96 Z792 96),Z3594,Z7333,(R u96 Z792 96)⟩,⟨Z1569,(R Z4506 u126 126),Z1569,Z1569⟩,⟨(R u46 Z2354 46),(R (R (R Z5402 u90 90) u112 112) u127 127),(R u46 Z2354 46),(R u46 Z2354 46)⟩⟩,⟨⟨(R u4 Z560 4),(R u117 Z2845 117),Z6930,(R u4 Z560 4)⟩,⟨(R u117 Z1053 117),Z3833,(R (R Z7700 u92 92) u95 95),(R u117 Z1053 117)⟩,⟨(R u68 Z1851 68),(R (R Z4582 u106 106) u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2410,(R Z5733 u112 112),Z2410,Z2410⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z2602,(R (R Z5821 u112 112) u126 126),(R u4 Z158 4)⟩,⟨(R u46 (R u14 Z665 14) 46),(R u57 (R u53 Z3116 53) 57),(R Z7118 u92 92),(R u46 (R u14 Z665 14) 46)⟩,⟨(R u96 Z1210 96),Z4090,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2008,(R (R Z4730 u126 126) u127 127),Z2008,Z2008⟩⟩,⟨⟨(R u65 Z218 65),(R u53 Z2721 53),(R Z6754 u75 75),(R u65 Z218 65)⟩,⟨Z718,Z3531,(R Z7228 u75 75),Z718⟩,⟨Z1505,(R Z4282 u90 90),Z1505,Z1505⟩,⟨Z2200,(R Z5278 u112 112),Z2200,Z2200⟩⟩,⟨⟨(R u4 Z340 4),(R u53 Z2760 53),(R Z6905 u75 75),(R u4 Z340 4)⟩,⟨(R (R Z914 u81 81) u90 90),Z3756,Z7356,(R (R Z914 u81 81) u90 90)⟩,⟨(R u128 (R u96 Z1652 96) 128),(R Z4526 u112 112),(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u46 (R u14 Z2363 14) 46),(R (R Z5552 u93 93) u112 112),(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩⟩,⟨⟨(R u68 Z590 68),(R Z2881 u64 64),(R Z6982 u92 92),(R u68 Z590 68)⟩,⟨Z1098,Z3874,Z1098,Z1098⟩,⟨(R u68 Z1863 68),(R Z4594 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2417,(R (R Z5759 u106 106) u126 126),Z2417,Z2417⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9873 ok9873)
