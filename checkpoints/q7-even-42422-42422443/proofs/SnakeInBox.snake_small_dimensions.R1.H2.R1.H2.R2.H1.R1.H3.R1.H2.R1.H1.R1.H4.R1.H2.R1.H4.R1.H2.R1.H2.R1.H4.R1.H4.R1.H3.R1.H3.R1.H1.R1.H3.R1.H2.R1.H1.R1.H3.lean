import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s43785 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 16443547829) (lf 8191327243009885143088) (lf 155659)) (node (lf 6862972516324592599178) (lf 3473779) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1035945575865442498) (lf 9298086850338686091310) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 69825364451407) (lf 1022421579755667488) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 113259362508938) (lf 14093884496544902398014) (lf 113259362508938) (lf 113259362508938)) (node (lf 7583703087) (lf 126455917625396) (lf 7583703087) (lf 7583703087)) (node (lf 8707800064226900869260) (lf 8412679170193105797178) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 57731139018789) (lf 1022439173821022268) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2214797333) (lf 3178785) (lf 2214797333) (lf 2214797333)) (node (lf 12819161239) (lf 136355548954736) (lf 12819161239) (lf 12819161239)) (node (lf 8265082710607389065360) (lf 8265123247394833252438) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 893027) (lf 8117423154432903200782) (lf 893027) (lf 893027))) (node (node (lf 125906229436579) (lf 3457359) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341883) (lf 123159932829786) (lf 8523341883) (lf 8523341883)) (node (lf 8120901657) (lf 1022405085873045518) (lf 8120901657) (lf 8120901657)) (node (lf 16040911023) (lf 7969822190140798730272) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 335897) (lf 2023655) (lf 7674701321951836094524) (lf 335897)) (node (lf 103915460059301) (lf 3506557) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638012103) (lf 8412553066105004310580) (lf 15638012103) (lf 15638012103)) (node (lf 1008928926708973774) (lf 1022435873675477028) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 10805715087) (lf 16980582625) (lf 10805715087) (lf 10805715087)) (node (lf 1080961228892078224) (lf 117661435084876) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 122609573945543) (lf 8855365009061525962828) (lf 122609573945543) (lf 122609573945543)) (node (lf 108203214782563297027211302) (lf 1022435875957178438) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7969822190145161576596) (lf 3326247) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622809) (lf 117659421818926) (lf 16711622809) (lf 16711622809)) (node (lf 5973368853) (lf 9298276023513268551766) (lf 5973368853) (lf 5973368853)) (node (lf 1958115) (lf 8117288049742616723476) (lf 1958115) (lf 1958115))) (node (node (lf 1324114368627269666) (lf 3490135) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 4094042145) (lf 138553901154406) (lf 4094042145) (lf 4094042145)) (node (lf 104576584825608357357961290) (lf 1022407285298987028) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16175145169) (lf 7969930276531855818784) (lf 16175145169) (lf 16175145169)))) (node (node (node (lf 2885902347) (lf 16712114393) (lf 8117540284307098763344) (lf 2885902347)) (node (lf 8707709976289488486540) (lf 1785946) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107521091) (lf 8412697181293080428596) (lf 6107521091) (lf 6107521091)) (node (lf 12986944728738600517664) (lf 1022438072832983078) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 5570256915) (lf 3383707) (lf 5570256915) (lf 5570256915)) (node (lf 31339638579237) (lf 138552290541646) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125265038) (lf 8855464088253328293964) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129454243913) (lf 1044959923018727518) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1318945) (lf 3424565) (lf 1318945) (lf 1318945)) (node (lf 103916399648939) (lf 119859250413626) (lf 103916399648939) (lf 103916399648939)) (node (lf 52232641470535) (lf 9150621011627589025888) (lf 52232641470535) (lf 52232641470535)) (node (lf 7315693613) (lf 6789122477532624715798) (lf 7315693613) (lf 7315693613))) (node (node (lf 3825606697) (lf 3408225) (lf 3825606697) (lf 3825606697)) (node (lf 14161633475) (lf 8412553061706957799468) (lf 14161633475) (lf 14161633475)) (node (lf 9224362949183415074970) (lf 1022413882503069718) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2023669) (lf 7674692301558441803812) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1207006484530044938) (lf 14020088513050675347548) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 105015240155279) (lf 131952938975276) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132458639373) (lf 9372062981116543303732) (lf 51132458639373) (lf 51132458639373)) (node (lf 15101304993) (lf 1022421581366280248) (lf 15101304993) (lf 15101304993))) (node (node (lf 98966248267922) (lf 3260687) (lf 98966248267922) (lf 98966248267922)) (node (lf 6936804533563976614036) (lf 139652607492186) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 101553901350691461298454544) (lf 8855419053356566134862) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 136904835916005) (lf 8191237151226128269324) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11208532131) (lf 3178821) (lf 11208532131) (lf 11208532131)) (node (lf 4094074925) (lf 119860592590926) (lf 4094074925) (lf 4094074925)) (node (lf 122609976631447) (lf 1022407284762116108) (lf 122609976631447) (lf 122609976631447)) (node (lf 7584211047) (lf 6789140497428692369440) (lf 7584211047) (lf 7584211047))) (node (node (lf 3959791659) (lf 3228009) (lf 3959791659) (lf 3959791659)) (node (lf 56630151012419) (lf 7527109347266800336942) (lf 56630151012419) (lf 56630151012419)) (node (lf 139103322218701) (lf 1022418280818081818) (lf 139103322218701) (lf 139103322218701)) (node (lf 2007157) (lf 8560118009296671146032) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 548899) (lf 8121147479) (lf 8117414170323392626744) (lf 548899)) (node (lf 33538393350181) (lf 3408249) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286983) (lf 8486484154289517969454) (lf 5973286983) (lf 5973286983)) (node (lf 12913288357932668993614) (lf 1022435873407041568) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 1187857) (lf 17114783935) (lf 1187857) (lf 1187857)) (node (lf 7583703057) (lf 139650057355316) (lf 7583703057) (lf 7583703057)) (node (lf 1695823) (lf 8265123232001670463546) (lf 1695823) (lf 1695823)) (node (lf 107598678076771388835266596) (lf 1022435875420307518) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5972959257) (lf 3326241) (lf 5972959257) (lf 5972959257)) (node (lf 1107986675349635222) (lf 139654889193596) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8855446076609772716176) (lf 9298140915524447191126) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 909411) (lf 8191327224318187470862) (lf 909411) (lf 909411))) (node (node (lf 125906229502117) (lf 3244369) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 139652607492186) (lf 17114325179) (lf 17114325179)) (node (lf 136903762043081) (lf 1022418280012775438) (lf 136903762043081) (lf 136903762043081)) (node (lf 9372026984762097385646) (lf 7969840204539308245024) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 1253521) (lf 66528440295481) (lf 8117504244514963456060) (lf 1253521)) (node (lf 97318390243469) (lf 3408255) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564335817) (lf 7600977391653600460852) (lf 14564335817) (lf 14564335817)) (node (lf 1843297) (lf 1044959919126413348) (lf 1843297) (lf 1843297))) (node (node (lf 11879456909) (lf 139654890193136) (lf 11879456909) (lf 11879456909)) (node (lf 3959840787) (lf 126457528238156) (lf 3959840787) (lf 3959840787)) (node (lf 122609573945487) (lf 8486466156383682871372) (lf 122609573945487) (lf 122609573945487)) (node (lf 128108608413863) (lf 1022435876628267088) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1270046982567772170) (lf 3457325) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1531963) (lf 131953073193006) (lf 1531963) (lf 1531963)) (node (lf 6241853461) (lf 9298167939321234718810) (lf 6241853461) (lf 6241853461)) (node (lf 1859787) (lf 7674638249566820237332) (lf 1859787) (lf 1859787))) (node (node (lf 127005338427555) (lf 3359067) (lf 127005338427555) (lf 127005338427555)) (node (lf 1441185969645944864) (lf 6862972516317008347180) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 122610379350227) (lf 1022420479438716948) (lf 122610379350227) (lf 122610379350227)) (node (lf 8892402629997261095088) (lf 8117540257918819696672) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 11476770955) (lf 16711884985) (lf 8191345279398627213400) (lf 11476770955)) (node (lf 34637904994343) (lf 1966192) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980235) (lf 8486511179185817124916) (lf 13758980235) (lf 13758980235)) (node (lf 123710025212065) (lf 1022420481317765168) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 14161191059) (lf 3260681) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 125358687682646) (lf 33538661720085) (lf 33538661720085)) (node (lf 62127843434573) (lf 9150666036628746534988) (lf 62127843434573) (lf 62127843434573)) (node (lf 66528037642341) (lf 6493974566855176880140) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10805772432) (lf 3309881) (lf 10805772432) (lf 10805772432)) (node (lf 9224227824150620029098) (lf 138550948364346) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 103367511432038939215151126) (lf 9298240002412830916708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177957) (lf 8117288050842128351254) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879653543) (lf 3514795) (lf 11879653543) (lf 11879653543)) (node (lf 6778593349) (lf 8043699245025388494892) (lf 6778593349) (lf 6778593349)) (node (lf 53332555817037) (lf 1130511268676403222) (lf 53332555817037) (lf 53332555817037)) (node (lf 2007219) (lf 8560280132286187012132) (lf 2007219) (lf 2007219)))) (node (node (node (lf 94567664820362) (lf 114852565098911132447113276) (lf 94567664820362) (lf 94567664820362)) (node (lf 105015105904783) (lf 123156980039726) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939107644646129676) (lf 8265060181606887161914) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15101206689) (lf 1022435875017654328) (lf 15101206689) (lf 15101206689))) (node (node (lf 152833727062034) (lf 3277077) (lf 152833727062034) (lf 152833727062034)) (node (lf 9002857884217955877012) (lf 136354475212896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912858316945) (lf 8412724217184495861838) (lf 114912858316945) (lf 114912858316945)) (node (lf 136905372803301) (lf 5903624714399380570126) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 8338730055520019054755) (lf 3293509) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399665325) (lf 131955220676686) (lf 103916399665325) (lf 103916399665325)) (node (lf 8191327264458147414166) (lf 1022420478901846028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523735143) (lf 8191093047033168429088) (lf 8523735143) (lf 8523735143))) (node (node (lf 3959775267) (lf 3391851) (lf 3959775267) (lf 3959775267)) (node (lf 12027736550504451858498) (lf 8264979110216524578862) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1135030266232520908) (lf 1022425977399590938) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8121131061) (lf 8117414165925346115632) (lf 8121131061) (lf 8121131061))))) (node (node (node (node (lf 1597579) (lf 17114800375) (lf 8560145035292481929272) (lf 1597579)) (node (lf 90671650296583557193433100) (lf 3506553) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7047028805) (lf 8486529190285791756334) (lf 7047028805) (lf 7047028805)) (node (lf 123710025162959) (lf 1022408385884373028) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 5435957263) (lf 9408965512754617893054) (lf 5435957263) (lf 5435957263)) (node (lf 132503030849709) (lf 119859250413626) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232238784527) (lf 8412724206189379584058) (lf 52232238784527) (lf 52232238784527)) (node (lf 9003074085041039229092) (lf 1022431477776384068) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12416393367) (lf 3260709) (lf 12416393367) (lf 12416393367)) (node (lf 3825639449) (lf 119858310889516) (lf 3825639449) (lf 3825639449)) (node (lf 6107619411) (lf 8486529212276024311894) (lf 6107619411) (lf 6107619411)) (node (lf 811051) (lf 7969669061156398088212) (lf 811051) (lf 811051))) (node (node (lf 1026919682631049378) (lf 3375445) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 4228358201) (lf 138553498501216) (lf 4228358201) (lf 4228358201)) (node (lf 1117015867454570648) (lf 1022431474152505358) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 13577312605488510992464) (lf 7969849211738563002400) (lf 13577312605488510992464) (lf 13577312605488510992464)))) (node (node (node (lf 1646745) (lf 13872496543863466164280) (lf 8117540274411494113342) (lf 1646745)) (node (lf 130304007577741) (lf 3539327) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 8486421107193269551156) (lf 1663051) (lf 1663051)) (node (lf 53332690018385) (lf 1022420480646676518) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 14027202705) (lf 138555110064352) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 139651667968076) (lf 12148170915) (lf 12148170915)) (node (lf 122609439694991) (lf 8265123241897275113548) (lf 122609439694991) (lf 122609439694991)) (node (lf 9076843046387410583718) (lf 1130525566220091472) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 120409073868947) (lf 3457327) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 112162266251316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12544308438262711205956) (lf 9298194960918998990938) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1663147) (lf 8117396136133673811988) (lf 1663147) (lf 1663147))) (node (node (lf 1384489) (lf 3490139) (lf 1384489) (lf 1384489)) (node (lf 4765294659) (lf 7527082324569524437036) (lf 4765294659) (lf 4765294659)) (node (lf 121510733439131) (lf 1022431474555158548) (lf 121510733439131) (lf 121510733439131)) (node (lf 958515) (lf 8560280130087163756576) (lf 958515) (lf 958515)))) (node (node (node (lf 13624270987) (lf 1040507) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 98967589650476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698504387) (lf 8486529193584326639668) (lf 14698504387) (lf 14698504387)) (node (lf 15101321425) (lf 1022425978875985968) (lf 15101321425) (lf 15101321425))) (node (node (lf 12013756563) (lf 3195149) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740197) (lf 138552827412566) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 8412679181188222074958) (lf 62128917192781) (lf 62128917192781)) (node (lf 66527500738601) (lf 8191075021639542636556) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 123156108083344) (lf 3473723) (lf 123156108083344) (lf 123156108083344)) (node (lf 9224227823600260169882) (lf 123158993305676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 119311441748167) (lf 9298276037806919712880) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980484325) (lf 8117396137233185439766) (lf 16980484325) (lf 16980484325))) (node (node (lf 12416524453) (lf 3457381) (lf 12416524453) (lf 12416524453)) (node (lf 125907840344261) (lf 8486466138791496826924) (lf 125907840344261) (lf 125907840344261)) (node (lf 68725718605901) (lf 1022435872735952918) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023603) (lf 8560118003799113007142) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1171471) (lf 16980484285) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 136351119769646) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 7896134307331279798330) (lf 114912724033677) (lf 114912724033677)) (node (lf 843875) (lf 1022421581634715708) (lf 843875) (lf 843875))) (node (node (lf 14429659287) (lf 3227927) (lf 14429659287) (lf 14429659287)) (node (lf 12416606359) (lf 131956697071716) (lf 12416606359) (lf 12416606359)) (node (lf 123709085556937) (lf 8486529207877977800782) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905372803241) (lf 8117288046444081840142) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 29140078370853) (lf 3227975) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916332548268) (lf 119861129461846) (lf 103916332548268) (lf 103916332548268)) (node (lf 9076798001593970114710) (lf 1022431474018287628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523735087) (lf 6936768493214165762080) (lf 8523735087) (lf 8523735087))) (node (node (lf 11611234467) (lf 3408241) (lf 11611234467) (lf 11611234467)) (node (lf 118211393151171) (lf 7600977388355065577518) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332690034775) (lf 1022439171539320858) (lf 53332690034775) (lf 53332690034775)) (node (lf 958565) (lf 8191210149419573297200) (lf 958565) (lf 958565))))) (node (node (node (node (lf 106663500726410) (lf 17114783975) (lf 8191291218610912624696) (lf 106663500726410)) (node (lf 90673421238059478307602444) (lf 3391869) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99135754527527676485877828) (lf 7600896326860307644468) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 140202699612375) (lf 1022421580024102948) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 3288604689) (lf 17114800369) (lf 3288604689) (lf 3288604689)) (node (lf 797232803100295312) (lf 131953878499386) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644900102929465358) (lf 9298276008120105762874) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1892455) (lf 1022439174357893188) (lf 1892455) (lf 1892455))) (node (node (lf 14563877013) (lf 3211559) (lf 14563877013) (lf 14563877013)) (node (lf 11511308765289616048152) (lf 138550008840236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14698569923) (lf 8855473100950141190230) (lf 14698569923) (lf 14698569923)) (node (lf 1941731) (lf 6789122476433113088020) (lf 1941731) (lf 1941731))) (node (node (lf 1324083581899038754) (lf 3490133) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 4228325409) (lf 138553766936676) (lf 4228325409) (lf 4228325409)) (node (lf 1794139) (lf 1044959917650018318) (lf 1794139) (lf 1794139)) (node (lf 13577312604388730732592) (lf 8117450185926272122912) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1006739467) (lf 16712130777) (lf 8191291225207982391364) (lf 1006739467)) (node (lf 130304812884109) (lf 1523770) (lf 130304812884109) (lf 130304812884109)) (node (lf 5167996939) (lf 8855364995867386429492) (lf 5167996939) (lf 5167996939)) (node (lf 53332555800609) (lf 1022425978204897318) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1812111379) (lf 3293443) (lf 1812111379) (lf 1812111379)) (node (lf 1466515) (lf 125358150811726) (lf 1466515) (lf 1466515)) (node (lf 8781650092566125297862) (lf 8486511192379956658252) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66527500755045) (lf 1044959922616074328) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 119859250946194) (lf 3277107) (lf 119859250946194) (lf 119859250946194)) (node (lf 94905178124557991190806554) (lf 136351522422836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1761367) (lf 8486529217773582450784) (lf 1761367) (lf 1761367)) (node (lf 7584194637) (lf 8117414150532183326740) (lf 7584194637) (lf 7584194637))) (node (node (lf 7046766631) (lf 3277151) (lf 7046766631) (lf 7046766631)) (node (lf 13624713411) (lf 7527109346167288709164) (lf 13624713411) (lf 13624713411)) (node (lf 120410684874907) (lf 1044959918052671508) (lf 120410684874907) (lf 120410684874907)) (node (lf 811091) (lf 8560081973902582349860) (lf 811091) (lf 811091)))) (node (node (node (lf 1155085) (lf 2089211) (lf 1155085) (lf 1155085)) (node (lf 105015240155307) (lf 119858310889516) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535388921869) (lf 8855473082258443518004) (lf 44535388921869) (lf 44535388921869)) (node (lf 15101305049) (lf 1022438073504071728) (lf 15101305049) (lf 15101305049))) (node (node (lf 1243022086067363858) (lf 3326221) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 134702859493557) (lf 126458467762266) (lf 134702859493557) (lf 134702859493557)) (node (lf 101553901350691461298487368) (lf 9298122896727891165262) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 108807751456828358694338600) (lf 7010591487311040937996) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2885984291) (lf 3408193) (lf 2885984291) (lf 2885984291)) (node (lf 8389107771) (lf 136353133035596) (lf 8389107771) (lf 8389107771)) (node (lf 122610110881943) (lf 1022398488668962828) (lf 122610110881943) (lf 122610110881943)) (node (lf 16980484269) (lf 7674566195271317061658) (lf 16980484269) (lf 16980484269))) (node (node (lf 15637881001) (lf 3424615) (lf 15637881001) (lf 15637881001)) (node (lf 125358017388738) (lf 9372080991117006307372) (lf 125358017388738) (lf 125358017388738)) (node (lf 8389369933) (lf 1022405086678351898) (lf 8389369933) (lf 8389369933)) (node (lf 1859795) (lf 7674674293757002055728) (lf 1859795) (lf 1859795)))) (node (node (node (lf 113809185431691) (lf 69826975096895) (lf 113809185431691) (lf 113809185431691)) (node (lf 1450033) (lf 117659824472116) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 8486430117691059191866) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859779) (lf 1130517868296405052) (lf 1859779) (lf 1859779))) (node (node (lf 1677910037) (lf 3162395) (lf 1677910037) (lf 1677910037)) (node (lf 12416508055) (lf 131956831289446) (lf 12416508055) (lf 12416508055)) (node (lf 132505178579089) (lf 9298194954321929224270) (lf 132505178579089) (lf 132505178579089)) (node (lf 9150634525732254580904) (lf 8117360104038119899150) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10773348927599102173218) (lf 3375433) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1135011022429913260) (lf 131955757547606) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 66526963769431) (lf 1044959917515800588) (lf 66526963769431) (lf 66526963769431)) (node (lf 16175194319) (lf 8117360113933724549152) (lf 16175194319) (lf 16175194319))) (node (node (lf 12550791339) (lf 3506545) (lf 12550791339) (lf 12550791339)) (node (lf 963883583378350274) (lf 7896134300734210031662) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 69825498701911) (lf 1130494776672829472) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712114405) (lf 8117504237917893689392) (lf 16712114405) (lf 16712114405)))))) (node (node (node (node (node (lf 286731) (lf 1135043461982748852) (lf 8191345257408394657840) (lf 286731)) (node (lf 1417261) (lf 3506547) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 8043744282121173909550) (lf 1646665) (lf 1646665)) (node (lf 69825364418639) (lf 1022424878290599968) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 927837190414786698) (lf 14093884496544365527102) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3288702993) (lf 131953475846196) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898132620) (lf 8486466146488078221370) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 64328208785445) (lf 1044959920737026108) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 3825410069) (lf 3211553) (lf 3825410069) (lf 3825410069)) (node (lf 855785096216887446) (lf 138554572243056) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8855378520966094717072) (lf 8486484176279750525014) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1007725) (lf 7969885230639977381902) (lf 1007725) (lf 1007725))) (node (node (lf 99517413531813) (lf 3490127) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 125358956118106) (lf 8523341871) (lf 8523341871)) (node (lf 103972048137830297584074776) (lf 1022407284896333838) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114718415) (lf 8117396142730743578656) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 598041) (lf 2023639) (lf 7969876248729490063420) (lf 598041)) (node (lf 95119232770189) (lf 3539325) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 8486340042399976734772) (lf 14027399365) (lf 14027399365)) (node (lf 1144037465621479638) (lf 1130522264732368932) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 11879456911) (lf 16980517089) (lf 11879456911) (lf 11879456911)) (node (lf 1466419) (lf 119860458373196) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 9150512914241415659596) (lf 131405666967751) (lf 131405666967751)) (node (lf 131407277777063) (lf 1022438074980466758) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1269787) (lf 3162411) (lf 1269787) (lf 1269787)) (node (lf 136901614280873) (lf 119858445107246) (lf 136901614280873) (lf 136901614280873)) (node (lf 6241804357) (lf 9372062999808240975958) (lf 6241804357) (lf 6241804357)) (node (lf 2056431) (lf 8191075026037589147668) (lf 2056431) (lf 2056431))) (node (node (lf 11745435815) (lf 3178841) (lf 11745435815) (lf 11745435815)) (node (lf 3825606689) (lf 136355548954736) (lf 3825606689) (lf 3825606689)) (node (lf 104576584825608357357961242) (lf 1022408384810631188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16175145137) (lf 8117504229121800667168) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 5033385995) (lf 16712114361) (lf 8191327260602071187536) (lf 5033385995)) (node (lf 8707709974640019669132) (lf 1835104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893214411) (lf 8486484157588052852788) (lf 13893214411) (lf 13893214411)) (node (lf 12986944728738600452128) (lf 1022439172344627238) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 10134659219) (lf 3178761) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 139651802185806) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781650092016033906830) (lf 9150611993433217990732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454243881) (lf 5903597691702104670220) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 6509830169) (lf 3473717) (lf 6509830169) (lf 6509830169)) (node (lf 103916399648923) (lf 123157785346106) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232641372183) (lf 9298194964217533874272) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389501005) (lf 7231844335302459260950) (lf 8389501005) (lf 8389501005))) (node (node (lf 7046832169) (lf 3440993) (lf 7046832169) (lf 7046832169)) (node (lf 8338874188302428700867) (lf 8486340038001930223660) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224371956382669815962) (lf 1022418280549646358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056437) (lf 8117414159328276348964) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1207006484530069517) (lf 14020088513050675347516) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 131404458762415) (lf 136350985551916) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827939109294114947140) (lf 7600977394952135344186) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15101272273) (lf 1022424879901212728) (lf 15101272273) (lf 15101272273))) (node (node (lf 12080816274) (lf 3178773) (lf 12080816274) (lf 12080816274)) (node (lf 9002857885867424759972) (lf 125359358771296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 101553901350691461164236816) (lf 9150566958536455831630) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 136905372803303) (lf 8117504218126684389388) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476967587) (lf 3195205) (lf 11476967587) (lf 11476967587)) (node (lf 8389107765) (lf 123159127523406) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068487) (lf 1022408384273760268) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523751535) (lf 6936714450018637217824) (lf 8523751535) (lf 8523751535))) (node (node (lf 3154468899) (lf 3309929) (lf 3154468899) (lf 3154468899)) (node (lf 56630687948871) (lf 7600896323561772761134) (lf 56630687948871) (lf 56630687948871)) (node (lf 1135030266232520908) (lf 1022420479841370138) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8389599349) (lf 7010609521500759752752) (lf 8389599349) (lf 8389599349))))) (node (node (node (node (lf 1161964990027153418) (lf 8523800679) (lf 8191201146618365050936) (lf 1161964990027153418)) (node (lf 26941055082509) (lf 3424633) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028807) (lf 9150566940944269787182) (lf 7047028807) (lf 7047028807)) (node (lf 123710025195735) (lf 1022438072430329888) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1140973581) (lf 17114718431) (lf 1140973581) (lf 1140973581)) (node (lf 91882494582086001678942224) (lf 112162668904506) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535523139599) (lf 8412697184591615311930) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307766132901) (lf 1022438074443595838) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 5973155865) (lf 3178789) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974287171734) (lf 95669054717996) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1728595) (lf 9371927891819419615318) (lf 1728595) (lf 1728595)) (node (lf 909387) (lf 5903633724897170210836) (lf 909387) (lf 909387))) (node (node (lf 810742502202319010) (lf 3260753) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 140200551866543) (lf 125359358771296) (lf 140200551866543) (lf 140200551866543)) (node (lf 136903762043033) (lf 1022420479036063758) (lf 136903762043033) (lf 136903762043033)) (node (lf 1974385) (lf 8117414157129253093408) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1384593) (lf 66528440164409) (lf 8117540273311982485564) (lf 1384593)) (node (lf 130304007577765) (lf 3441023) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638077641) (lf 8043699249423435006004) (lf 15638077641) (lf 15638077641)) (node (lf 53332690051161) (lf 1022413883576811558) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 14026940557) (lf 139654890193120) (lf 14026940557) (lf 14026940557)) (node (lf 11289668610479358230546) (lf 131955086458956) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 131405666967695) (lf 8855401037858544992332) (lf 131405666967695) (lf 131405666967695)) (node (lf 131407143297191) (lf 1130522267685158992) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1270064574753816586) (lf 3522861) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 34638710399003) (lf 136351119769646) (lf 34638710399003) (lf 34638710399003)) (node (lf 5973254165) (lf 9371954915616207143002) (lf 5973254165) (lf 5973254165)) (node (lf 1859755) (lf 8117360107336654782484) (lf 1859755) (lf 1859755))) (node (node (lf 15503515811) (lf 3391835) (lf 15503515811) (lf 15503515811)) (node (lf 1441185969377509408) (lf 7895990184446622285868) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 122610379350219) (lf 1022421578950361108) (lf 122610379350219) (lf 122610379350219)) (node (lf 974965) (lf 8191327234213792120864) (lf 974965) (lf 974965)))) (node (node (node (lf 13624254603) (lf 136904835801273) (lf 8560289170271767347292) (lf 13624254603)) (node (lf 26941189316623) (lf 2031736) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893198019) (lf 8855446060660679245876) (lf 13893198019) (lf 13893198019)) (node (lf 123710025179345) (lf 1130506872374657072) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10403111059) (lf 3293449) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337380) (lf 126458199326806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192783) (lf 9298239989218691383372) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129454227529) (lf 7231844329804901122060) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 123156108083344) (lf 3359035) (lf 123156108083344) (lf 123156108083344)) (node (lf 9224227824150620029082) (lf 113263388508236) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 103367511405016791359471638) (lf 9298276031209849946212) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980517101) (lf 7674638250666331865110) (lf 16980517101) (lf 16980517101))) (node (node (lf 12416524455) (lf 3375461) (lf 12416524455) (lf 12416524455)) (node (lf 6778626117) (lf 8855355984270085161004) (lf 6778626117) (lf 6778626117)) (node (lf 68725987057755) (lf 1022425977131155478) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 6789194543922755797030) (lf 2056439) (lf 2056439)))) (node (node (node (lf 112159850864778) (lf 16980549853) (lf 112159850864778) (lf 112159850864778)) (node (lf 105015105872015) (lf 125356003328046) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082829) (lf 8412634134196832010298) (lf 114912724082829) (lf 114912724082829)) (node (lf 8302034753247350751392) (lf 1022438074040942648) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1252047977019793426) (lf 3293461) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 9002857885867424645268) (lf 138553498501216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 132505178595529) (lf 8486511193479468286030) (lf 132505178595529) (lf 132505178595529)) (node (lf 136904835899593) (lf 7305604285601620901902) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1351717) (lf 3342661) (lf 1351717) (lf 1351717)) (node (lf 139100906021045) (lf 136353267253326) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076798002144061571222) (lf 1022421578413490188) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7449927759) (lf 7674593220167616217120) (lf 7449927759) (lf 7449927759))) (node (node (lf 3959775243) (lf 3457387) (lf 3959775243) (lf 3959775243)) (node (lf 12027736550504854519879) (lf 8412553062806469427246) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 138553297944780) (lf 1022431474957811738) (lf 138553297944780) (lf 138553297944780)) (node (lf 8389566565) (lf 8191201142220318539824) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 1335443) (lf 16712130791) (lf 7674728341350577111096) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 3187075) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973352521) (lf 9298276001523035996206) (lf 5973352521) (lf 5973352521)) (node (lf 140202833862871) (lf 1022413883442593828) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 2214731789) (lf 17114833145) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849681) (lf 123157785346106) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232104501263) (lf 8855446063959214129210) (lf 52232104501263) (lf 52232104501263)) (node (lf 8707908163813707907236) (lf 1022435875822960708) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14563877015) (lf 3309861) (lf 14563877015) (lf 14563877015)) (node (lf 8120639541) (lf 123156845821996) (lf 8120639541) (lf 8120639541)) (node (lf 14698602707) (lf 8855464093750886432854) (lf 14698602707) (lf 14698602707)) (node (lf 614443) (lf 5903651739295679725588) (lf 614443) (lf 614443))) (node (node (lf 1026919682631073957) (lf 3391829) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4228358193) (lf 139653010145376) (lf 4228358193) (lf 4228358193)) (node (lf 1117012018962432152) (lf 1022435872199081998) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 13577312605488510992432) (lf 8117423164328507850784) (lf 13577312605488510992432) (lf 13577312605488510992432)))) (node (node (node (lf 1646761) (lf 13872496543863466033208) (lf 8560289153779092930622) (lf 1646761)) (node (lf 103915460010125) (lf 1409068) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 8855355988668131672116) (lf 5302231115) (lf 5302231115)) (node (lf 53332690018337) (lf 1130506871703568422) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7674638256168252850316) (lf 3162371) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148170899) (lf 117661569302606) (lf 12148170899) (lf 12148170899)) (node (lf 122609439662223) (lf 8486484170782192386124) (lf 122609439662223) (lf 122609439662223)) (node (lf 9076870067985174806694) (lf 1044959922079203408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 120409073868939) (lf 3309873) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665754) (lf 123157382692916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12544308438262711205908) (lf 9298276025712291807322) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 9224444023323630321834) (lf 7231970434992514236436) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2751782949) (lf 3539291) (lf 2751782949) (lf 2751782949)) (node (lf 5570601027) (lf 8412526040109193527340) (lf 5570601027) (lf 5570601027)) (node (lf 121510733373595) (lf 1022435872601735188) (lf 121510733373595) (lf 121510733373595)) (node (lf 974947) (lf 8560289137286418513952) (lf 974947) (lf 974947)))) (node (node (node (lf 11476885643) (lf 1007707) (lf 11476885643) (lf 11476885643)) (node (lf 91277957880799342247591950) (lf 102266124582956) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14698504331) (lf 8855464075059188760628) (lf 14698504331) (lf 14698504331)) (node (lf 123710025113761) (lf 1022431476434206768) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 14161240211) (lf 3244301) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995749) (lf 139652339056726) (lf 103915996995749) (lf 103915996995749)) (node (lf 62127843418129) (lf 8486466157483194499150) (lf 62127843418129) (lf 62127843418129)) (node (lf 66528037642313) (lf 8191093036038052151308) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 123156108083344) (lf 3522875) (lf 123156108083344) (lf 123156108083344)) (node (lf 1548349) (lf 125358016593996) (lf 1548349) (lf 1548349)) (node (lf 119311441748119) (lf 9372081032898448162936) (lf 119311441748119) (lf 119311441748119)) (node (lf 15906676941) (lf 7674728322658879438870) (lf 15906676941) (lf 15906676941))) (node (node (lf 15637749925) (lf 3506533) (lf 15637749925) (lf 15637749925)) (node (lf 112163609419970) (lf 9371909854331165917228) (lf 112163609419970) (lf 112163609419970)) (node (lf 6510321741) (lf 1022438071759241238) (lf 6510321741) (lf 6510321741)) (node (lf 2056419) (lf 8117423167627042734118) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1215997189231337482) (lf 16980353213) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 8781505959783715651726) (lf 102266661453876) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960662733) (lf 8043708259921224646714) (lf 130306960662733) (lf 130306960662733)) (node (lf 811075) (lf 1022424880169648188) (lf 811075) (lf 811075))) (node (node (lf 14429642899) (lf 3277079) (lf 14429642899) (lf 14429642899)) (node (lf 12819308711) (lf 136354743648356) (lf 12819308711) (lf 12819308711)) (node (lf 132505178579145) (lf 8855464089352839921742) (lf 132505178579145) (lf 132505178579145)) (node (lf 9150666052579048063176) (lf 8191075022739054264334) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 55528894341157) (lf 3260743) (lf 55528894341157) (lf 55528894341157)) (node (lf 1135011022429913260) (lf 123159664394326) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1777753) (lf 1022435872064864268) (lf 1777753) (lf 1777753)) (node (lf 7449731119) (lf 7231916398394055458848) (lf 7449731119) (lf 7449731119))) (node (node (lf 12550774955) (lf 3441009) (lf 12550774955) (lf 12550774955)) (node (lf 127007486173379) (lf 8043699246124900122670) (lf 127007486173379) (lf 127007486173379)) (node (lf 53332690034767) (lf 1044959918455324698) (lf 53332690034767) (lf 53332690034767)) (node (lf 7852564533) (lf 7674728336952530599984) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 204817) (lf 17114783959) (lf 8191345261806441168952) (lf 204817)) (node (lf 97318390292645) (lf 3416479) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512069) (lf 7896044232040197341236) (lf 13490512069) (lf 13490512069)) (node (lf 140202699612367) (lf 1022424878559035428) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 5436088337) (lf 17114800353) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026328744) (lf 136351925076026) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 100949364644899552838074382) (lf 8265069198701746569292) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 57731273252903) (lf 1130525565414785092) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12416458905) (lf 3227943) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 102266258800686) (lf 12416622745) (lf 12416622745)) (node (lf 14698569875) (lf 9150621006130030886998) (lf 14698569875) (lf 14698569875)) (node (lf 2056429) (lf 6936696429023057936404) (lf 2056429) (lf 2056429))) (node (node (lf 10847144907794660253730) (lf 3359063) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 4228259873) (lf 139653278580836) (lf 4228259873) (lf 4228259873)) (node (lf 52233044189211) (lf 1022399588717477908) (lf 52233044189211) (lf 52233044189211)) (node (lf 132507192074449) (lf 8191237162221244547104) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1812045835) (lf 16712130745) (lf 8560226106682844512324) (lf 1812045835)) (node (lf 6936768500368374268044) (lf 1671244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214723) (lf 9298086853637220974644) (lf 5302214723) (lf 5302214723)) (node (lf 53332555735073) (lf 1022431475763118118) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 3422724115) (lf 3416479) (lf 3422724115) (lf 3422724115)) (node (lf 12550824099) (lf 126457662455886) (lf 12550824099) (lf 12550824099)) (node (lf 8191291231262545068174) (lf 8855446073854818779212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 57731273498697) (lf 1130531064315183192) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 119859250946186) (lf 3309875) (lf 119859250946186) (lf 119859250946186)) (node (lf 105016045559987) (lf 112162668904506) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232775721031) (lf 8855464099248444571744) (lf 52232775721031) (lf 52232775721031)) (node (lf 7584194605) (lf 8191201126827155750932) (lf 7584194605) (lf 7584194605))) (node (node (lf 3288670245) (lf 3318163) (lf 3288670245) (lf 3288670245)) (node (lf 14161584323) (lf 7600896322462261133356) (lf 14161584323) (lf 14161584323)) (node (lf 9224371956933029675210) (lf 1022405086409916438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 811059) (lf 7674674287159932289060) (lf 811059) (lf 811059)))) (node (node (node (lf 1206988890464952330) (lf 2056411) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 97318524510351) (lf 123156845821996) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140421) (lf 9150620987438333214772) (lf 51132727140421) (lf 51132727140421)) (node (lf 123709890961569) (lf 1022439173015715888) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 99516071190675) (lf 3162383) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973625493) (lf 131956025983066) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553310987325458780586000) (lf 9371909873022863589454) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 108807751488355205487591464) (lf 7674674273965792755724) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3422855203) (lf 3522881) (lf 3422855203) (lf 3422855203)) (node (lf 33539064504365) (lf 138552156323916) (lf 33539064504365) (lf 33539064504365)) (node (lf 119311441649815) (lf 1022399588180606988) (lf 119311441649815) (lf 119311441649815)) (node (lf 15906480301) (lf 8191075029336124031002) (lf 15906480301) (lf 15906480301))) (node (node (lf 8560118009301034123428) (lf 3457383) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125358017413317) (lf 6862999539014284247086) (lf 125358017413317) (lf 125358017413317)) (node (lf 123709890977997) (lf 1022407285701640218) (lf 123709890977997) (lf 123709890977997)) (node (lf 1859763) (lf 7969822198936891752496) (lf 1859763) (lf 1859763)))) (node (node (node (lf 113811198713999) (lf 69826438225983) (lf 113811198713999) (lf 113811198713999)) (node (lf 3288719405) (lf 119858847760436) (lf 3288719405) (lf 3288719405)) (node (lf 130306960629901) (lf 8855364999165921312826) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859747) (lf 1022435875286089788) (lf 1859747) (lf 1859747))) (node (node (lf 2214797335) (lf 3195163) (lf 2214797335) (lf 2214797335)) (node (lf 16577405079) (lf 136354877866086) (lf 16577405079) (lf 16577405079)) (node (lf 132506252353737) (lf 9298239990318203011150) (lf 132506252353737) (lf 132506252353737)) (node (lf 9150666052579047833768) (lf 7674674275065304383502) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10773348927599370633253) (lf 3440973) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 138551150149804) (lf 136353804124246) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332287348761) (lf 1022398488803180558) (lf 53332287348761) (lf 53332287348761)) (node (lf 16175194287) (lf 8191147090228696973344) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745452171) (lf 3359091) (lf 11745452171) (lf 11745452171)) (node (lf 1035941177416278210) (lf 8043708253324154880046) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 69825498701903) (lf 1022413883174158368) (lf 69825498701903) (lf 69825498701903)) (node (lf 16712114357) (lf 8191291214212866113584) (lf 16712114357) (lf 16712114357)))))) (node (node (node (node (node (lf 548875) (lf 8523817079) (lf 8560289146082511536176) (lf 548875)) (node (lf 26941055131685) (lf 3252619) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528773) (lf 8486466139891008454702) (lf 4899528773) (lf 4899528773)) (node (lf 12913153249393756520526) (lf 1022425977802244128) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 113261375783055) (lf 115457101795695841518534718) (lf 113261375783055) (lf 113261375783055)) (node (lf 7583703085) (lf 136351522422836) (lf 7583703085) (lf 7583703085)) (node (lf 8707854107422429315212) (lf 9298122885732774887482) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 107598678076773038304280644) (lf 1022424880303865918) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5972893717) (lf 3244321) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287270054) (lf 138555109113976) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8855446076609906966672) (lf 8855419057754612645974) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 893003) (lf 8117504219226196017166) (lf 893003) (lf 893003))) (node (node (lf 125905692598437) (lf 3178833) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705583) (lf 126458467762266) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622509769) (lf 1022408384407977998) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114718383) (lf 8191183119025716002848) (lf 17114718383) (lf 17114718383)))) (node (node (node (lf 598057) (lf 2039929) (lf 8117450201319434911804) (lf 598057)) (node (lf 103915460059277) (lf 3359103) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564270277) (lf 9150422829054728552500) (lf 14564270277) (lf 14564270277)) (node (lf 1144037465621479630) (lf 1022438072698765348) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 14026940559) (lf 16712081633) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 123158993305676) (lf 3959857203) (lf 3959857203)) (node (lf 114912858267791) (lf 9298086866831360507980) (lf 114912858267791) (lf 114912858267791)) (node (lf 135805324288199) (lf 1022439174492110918) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 50031738707987) (lf 3244331) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614280857) (lf 123156980039726) (lf 136901614280857) (lf 136901614280857)) (node (lf 6241804309) (lf 9372081014206750490710) (lf 6241804309) (lf 6241804309)) (node (lf 1958091) (lf 8560009907512451268628) (lf 1958091) (lf 1958091))) (node (node (lf 15503532199) (lf 3277145) (lf 15503532199) (lf 15503532199)) (node (lf 1441185969646010416) (lf 138554572243056) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 104576584825608357357895706) (lf 1022413882368851988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 132506789224625) (lf 8191291205416773091360) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 9597722763) (lf 16712016089) (lf 8191345275000580702288) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 1867876) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980291) (lf 9298140896832749518900) (lf 13758980291) (lf 13758980291)) (node (lf 12986944727638820388896) (lf 1044959919260631078) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 10403094675) (lf 3211529) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 119861129461846) (lf 33538930286613) (lf 33538930286613)) (node (lf 1712209) (lf 8855473095452583051340) (lf 1712209) (lf 1712209)) (node (lf 66527500755017) (lf 7674485122781442850828) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 6509830161) (lf 3178809) (lf 6509830161) (lf 6509830161)) (node (lf 103916399583387) (lf 125356808634426) (lf 103916399583387) (lf 103916399583387)) (node (lf 103367511432038939215151174) (lf 9150621013826612281444) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8389500973) (lf 7674566193072293806102) (lf 8389500973) (lf 8389500973))) (node (node (lf 7046897705) (lf 3473761) (lf 7046897705) (lf 7046897705)) (node (lf 1613893) (lf 9150422824656682041388) (lf 1613893) (lf 1613893)) (node (lf 1810525) (lf 1130506870629826582) (lf 1810525) (lf 1810525)) (node (lf 2007267) (lf 8117504231320823922724) (lf 2007267) (lf 2007267)))) (node (node (node (lf 112711552835723) (lf 14020088513050675216444) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221903) (lf 112161863598126) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827885064449117683724) (lf 7896125300132025040954) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 123709622460577) (lf 1022425979412856888) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 12080840853) (lf 3195157) (lf 12080840853) (lf 12080840853)) (node (lf 9002857885867424759956) (lf 126458870415456) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085573325) (lf 9298140911126400680014) (lf 123709085573325) (lf 123709085573325)) (node (lf 132506789404841) (lf 8191291194421656813580) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013838499) (lf 3227973) (lf 12013838499) (lf 12013838499)) (node (lf 8389107757) (lf 125358150811726) (lf 8389107757) (lf 8389107757)) (node (lf 122609976533143) (lf 1022413881831981068) (lf 122609976533143) (lf 122609976533143)) (node (lf 7584211023) (lf 7674584212968361459744) (lf 7584211023) (lf 7584211023))) (node (node (lf 3959808043) (lf 3342697) (lf 3959808043) (lf 3959808043)) (node (lf 12027664488512367419458) (lf 7896044228741662457902) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 123160135155916) (lf 1022421579353014298) (lf 123160135155916) (lf 123160135155916)) (node (lf 8121131109) (lf 7674692308155511570480) (lf 8121131109) (lf 8121131109))))) (node (node (node (node (lf 1204363) (lf 8523800663) (lf 7674701319752812838968) (lf 1204363)) (node (lf 33538393350157) (lf 3449251) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416069) (lf 8855446057362144362542) (lf 5436416069) (lf 5436416069)) (node (lf 123710025195727) (lf 1022439171941974048) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 2214731791) (lf 17114718399) (lf 2214731791) (lf 2214731791)) (node (lf 97318524526761) (lf 113262180548666) (lf 97318524526761) (lf 97318524526761)) (node (lf 52232238784583) (lf 8486484160886587736122) (lf 52232238784583) (lf 52232238784583)) (node (lf 128108474179749) (lf 1044959920871243838) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10268893333) (lf 3195173) (lf 10268893333) (lf 10268893333)) (node (lf 1107989973884518550) (lf 102266124582956) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 712787) (lf 8412724221582542372950) (lf 712787) (lf 712787)) (node (lf 909355) (lf 6789077440436839301140) (lf 909355) (lf 909355))) (node (node (lf 1026915284316102818) (lf 3293521) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 17114325167) (lf 131956428636256) (lf 17114325167) (lf 17114325167)) (node (lf 1117015867454570696) (lf 1022424877082640398) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 62129856913457) (lf 8191201133424225517600) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1646737) (lf 66527500640313) (lf 8191327249606954909756) (lf 1646737)) (node (lf 103915728511117) (lf 3473791) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638143177) (lf 8265060178308352278580) (lf 15638143177) (lf 15638143177)) (node (lf 53332690051153) (lf 1130500274633703462) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 11879587985) (lf 139654890127584) (lf 11879587985) (lf 11879587985)) (node (lf 1482931) (lf 136353133035596) (lf 1482931) (lf 1482931)) (node (lf 122609439695047) (lf 9150548943038434689100) (lf 122609439695047) (lf 122609439695047)) (node (lf 9076870068535266394310) (lf 1022438075651555408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1270064576834265106) (lf 3359023) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 34638576115739) (lf 138550143057966) (lf 34638576115739) (lf 34638576115739)) (node (lf 7852499013) (lf 8486529214475047567450) (lf 7852499013) (lf 7852499013)) (node (lf 2056395) (lf 7674674278363839266836) (lf 2056395) (lf 2056395))) (node (node (lf 15503581351) (lf 3440987) (lf 15503581351) (lf 15503581351)) (node (lf 1441184869865881632) (lf 8043564137036567134252) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 122610379350171) (lf 1022424877485293588) (lf 122610379350171) (lf 122610379350171)) (node (lf 958563) (lf 8560262115688654241824) (lf 958563) (lf 958563)))) (node (node (node (lf 10403045515) (lf 9187586568371679461560) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 2064508) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698537163) (lf 9298167918430513791028) (lf 14698537163) (lf 14698537163)) (node (lf 15101321433) (lf 1022421580829409328) (lf 15101321433) (lf 15101321433))) (node (node (lf 12013723795) (lf 3326217) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 131955757547606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750412305) (lf 8043744299713359953998) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129454227497) (lf 7674566187574735667212) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 15033704600) (lf 3391803) (lf 15033704600) (lf 15033704600)) (node (lf 9224227824150619963546) (lf 117661435084876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103367511432038389123694614) (lf 9298240003512342544486) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16175177933) (lf 8117360108436166410262) (lf 16175177933) (lf 16175177933))) (node (node (lf 15637749927) (lf 3391845) (lf 15637749927) (lf 15637749927)) (node (lf 11953940561512800755778) (lf 8043744281021662281772) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6241869901) (lf 1022431474689376278) (lf 6241869901) (lf 6241869901)) (node (lf 2023651) (lf 8117360117232259432486) (lf 2023651) (lf 2023651)))) (node (node (node (lf 112161729912970) (lf 16980549821) (lf 112161729912970) (lf 112161729912970)) (node (lf 7010555477762724118670) (lf 126455514972206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793849485) (lf 8486421110491804434490) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859683) (lf 1022439173552586808) (lf 1859683) (lf 1859683))) (node (node (lf 152837887819799) (lf 3162391) (lf 152837887819799) (lf 152837887819799)) (node (lf 12819308723) (lf 139653010145376) (lf 12819308723) (lf 12819308723)) (node (lf 132506252353743) (lf 9298167932724164952142) (lf 132506252353743) (lf 132506252353743)) (node (lf 136904835899561) (lf 6493974567954688507918) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 55528357404707) (lf 3162439) (lf 55528357404707) (lf 55528357404707)) (node (lf 139100906021037) (lf 138552290541646) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076770979996205891734) (lf 1022424876948422668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7449927727) (lf 8191102054232423186464) (lf 7449927727) (lf 7449927727))) (node (node (lf 90067113590792198824411146) (lf 3285391) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 118211393167559) (lf 8486340039101441851438) (lf 118211393167559) (lf 118211393167559)) (node (lf 138553499295948) (lf 1022435873004388378) (lf 138553499295948) (lf 138553499295948)) (node (lf 1024117) (lf 7969849220534656024624) (lf 1024117) (lf 1024117))))) (node (node (node (node (lf 1597587) (lf 16712130775) (lf 7674737348549831868472) (lf 1597587)) (node (lf 90673421238059478307651596) (lf 3219847) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 9372080992216517935150) (lf 7047094345) (lf 7047094345)) (node (lf 140202833862863) (lf 1022418281489170468) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 3288473613) (lf 17114833137) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833321) (lf 125356808634426) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929465414) (lf 9298167921729048674362) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9003056068993060733092) (lf 1130522266879852612) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10805780629) (lf 3326245) (lf 10805780629) (lf 10805780629)) (node (lf 8120639529) (lf 125355869110316) (lf 8120639529) (lf 8120639529)) (node (lf 14430134467) (lf 9150611998930776129622) (lf 14430134467) (lf 14430134467)) (node (lf 109412288176133264657432618) (lf 6051252713483388846100) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1368103) (lf 3424597) (lf 1368103) (lf 1368103)) (node (lf 4228358177) (lf 126459138850916) (lf 4228358177) (lf 4228358177)) (node (lf 9150593986187843141784) (lf 1022438071222370318) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13577312605488510795824) (lf 8191210140623480274976) (lf 13577312605488510795824) (lf 13577312605488510795824)))) (node (node (node (lf 109962438312080) (lf 13872496542763149099064) (lf 7674737355146901635140) (lf 109962438312080)) (node (lf 130304812884133) (lf 1425454) (lf 130304812884133) (lf 130304812884133)) (node (lf 5167996995) (lf 8043708256622689763380) (lf 5167996995) (lf 5167996995)) (node (lf 53332689952801) (lf 1022421580158320678) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1204243) (lf 3195139) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 119860592590926) (lf 1532083) (lf 1532083)) (node (lf 131405532684431) (lf 9298140910026889052236) (lf 131405532684431) (lf 131405532684431)) (node (lf 1908841) (lf 1022438076188426328) (lf 1908841) (lf 1908841))) (node (node (lf 102264984453258) (lf 3162419) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550600218) (lf 125356405981236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12544308438262308438036) (lf 9372063002007264231514) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 7584194661) (lf 7674692292762348781588) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288670247) (lf 3162463) (lf 3288670247) (lf 3288670247)) (node (lf 97322144410151951708749891) (lf 9150395803058917769260) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122610245066955) (lf 1022438071625023508) (lf 122610245066955) (lf 122610245066955)) (node (lf 974931) (lf 6789194542823244169252) (lf 974931) (lf 974931)))) (node (node (node (lf 13624369291) (lf 1007675) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 112161729380396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1679437) (lf 9150611980239078457396) (lf 1679437) (lf 1679437)) (node (lf 15101321377) (lf 1022435874480783408) (lf 15101321377) (lf 15101321377))) (node (node (lf 7748434236364146507923) (lf 3260685) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 123159932829786) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192777) (lf 8855401038958056620110) (lf 62128917192777) (lf 62128917192777)) (node (lf 66528037642281) (lf 7674638245168773726220) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1335331) (lf 3350935) (lf 1335331) (lf 1335331)) (node (lf 4094124085) (lf 126457528238156) (lf 4094124085) (lf 4094124085)) (node (lf 122610110881991) (lf 127558583541864) (lf 122610110881991) (lf 122610110881991)) (node (lf 15906676909) (lf 8117504223624242528278) (lf 15906676909) (lf 15906676909))) (node (node (lf 12416589993) (lf 3359079) (lf 12416589993) (lf 12416589993)) (node (lf 1026932878649893058) (lf 8486484153190006341676) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8389402717) (lf 1022439171270885398) (lf 8389402717) (lf 8389402717)) (node (lf 2056403) (lf 8117504232420335550502) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1216014781417381898) (lf 9335178535360133824700) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 8781505959783715618958) (lf 112162266251316) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510062301325) (lf 8265069188806141919290) (lf 121510062301325) (lf 121510062301325)) (node (lf 1876195) (lf 1022425979681292348) (lf 1876195) (lf 1876195))) (node (node (lf 117657945956498) (lf 3293463) (lf 117657945956498) (lf 117657945956498)) (node (lf 12819308695) (lf 138553766936676) (lf 12819308695) (lf 12819308695)) (node (lf 132506252353741) (lf 9150611994532729618510) (lf 132506252353741) (lf 132506252353741)) (node (lf 9150666052579048063144) (lf 8117315068041846112270) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10773132750418941878306) (lf 3293511) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 138551150198964) (lf 125358687682646) (lf 138551150198964) (lf 138551150198964)) (node (lf 6510288983) (lf 1022438071088152588) (lf 6510288983) (lf 6510288983)) (node (lf 16175194343) (lf 7674638256163890004000) (lf 16175194343) (lf 16175194343))) (node (node (lf 11611234443) (lf 3457393) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044291) (lf 8265060175009817395246) (lf 127008023044291) (lf 127008023044291)) (node (lf 69825498701915) (lf 1022407286104293408) (lf 69825498701915) (lf 69825498701915)) (node (lf 958517) (lf 8560172052492199690288) (lf 958517) (lf 958517))))) (node (node (node (node (lf 335889) (lf 2089207) (lf 8560280143281303289912) (lf 335889)) (node (lf 103915728511147) (lf 3441021) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399367) (lf 8043618184630142189620) (lf 14027399367) (lf 14027399367)) (node (lf 140202699579599) (lf 1022425978070679588) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 5436219409) (lf 17114734817) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026328720) (lf 138550948364346) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122609573945547) (lf 8412643151291691417676) (lf 122609573945547) (lf 122609573945547)) (node (lf 108203214782563847118798918) (lf 1044959921273897028) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14563942553) (lf 3260711) (lf 14563942553) (lf 14563942553)) (node (lf 16711622837) (lf 112161863598126) (lf 16711622837) (lf 16711622837)) (node (lf 981902380672499858) (lf 9298194958719975735382) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1941707) (lf 7674566191972782178324) (lf 1941707) (lf 1941707))) (node (node (lf 1324114368224616482) (lf 3408215) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 4094107697) (lf 131956831289446) (lf 4094107697) (lf 4094107697)) (node (lf 51133398278171) (lf 1022401787740766228) (lf 51133398278171) (lf 51133398278171)) (node (lf 16175194321) (lf 8560172043696106668064) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 2885787659) (lf 136905775456441) (lf 8191345268403510935620) (lf 2885787659)) (node (lf 8707709976289488486564) (lf 1687630) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 8412679166894570913844) (lf 6107553867) (lf 6107553867)) (node (lf 53332287299617) (lf 1022435873809694758) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 131955220676686) (lf 12550824083) (lf 12550824083)) (node (lf 8781587041621250719886) (lf 9298167931624653324364) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 57731273498665) (lf 1022439175968505948) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 981886983751221386) (lf 3375413) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559979) (lf 113262180548666) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232775720983) (lf 9298185957018279116896) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389501029) (lf 8117504222524730900500) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825541157) (lf 3342687) (lf 3825541157) (lf 3825541157)) (node (lf 13624729795) (lf 7896044227642150830124) (lf 13624729795) (lf 13624729795)) (node (lf 9224371956933029675162) (lf 1022407285433204758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 679987) (lf 8117396144929766834212) (lf 679987) (lf 679987)))) (node (node (node (lf 1207006482650996746) (lf 2056379) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 105015240155303) (lf 125355869110316) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535388872717) (lf 9298194940028278063156) (lf 44535388872717) (lf 44535388872717)) (node (lf 15101305041) (lf 1044959919931719728) (lf 15101305041) (lf 15101305041))) (node (node (lf 98966248267922) (lf 3211535) (lf 98966248267922) (lf 98966248267922)) (node (lf 134702591025301) (lf 136354072559706) (lf 134702591025301) (lf 134702591025301)) (node (lf 101553901283135817486237712) (lf 8265123242996786741326) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 108807751488355205353373736) (lf 8117396131735627300876) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 3422871587) (lf 3547567) (lf 3422871587) (lf 3422871587)) (node (lf 68723570860085) (lf 139651667968076) (lf 68723570860085) (lf 68723570860085)) (node (lf 135804250415255) (lf 1022401787203895308) (lf 135804250415255) (lf 135804250415255)) (node (lf 9298240007367613317292) (lf 7674674281662374150170) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1400875) (lf 3178857) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 7896017207143898185774) (lf 1630279) (lf 1630279)) (node (lf 139103322218715) (lf 1022408385213284378) (lf 139103322218715) (lf 139103322218715)) (node (lf 1728691) (lf 8117396151526836600880) (lf 1728691) (lf 1728691)))) (node (node (node (lf 113811198697611) (lf 14093884496544902529118) (lf 113811198697611) (lf 113811198697611)) (node (lf 62125695688749) (lf 123157382692916) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132676) (lf 9298086856935755857978) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1876069) (lf 1130522266342981692) (lf 1876069) (lf 1876069))) (node (node (lf 3825410071) (lf 3244315) (lf 3825410071) (lf 3825410071)) (node (lf 12819259559) (lf 138553901154406) (lf 12819259559) (lf 12819259559)) (node (lf 132506252353681) (lf 9298276019115222040654) (lf 132506252353681) (lf 132506252353681)) (node (lf 9150666052578913616040) (lf 8117396132835138928654) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 99517413499043) (lf 3457357) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564735) (lf 138552827412566) (lf 1564735) (lf 1564735)) (node (lf 8120967257) (lf 1022399588314824718) (lf 8120967257) (lf 8120967257)) (node (lf 17114718439) (lf 6936804522011184791584) (lf 17114718439) (lf 17114718439))) (node (node (lf 12550758563) (lf 3391859) (lf 12550758563) (lf 12550758563)) (node (lf 1035945575462789314) (lf 8265069182209072152622) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 52232909938767) (lf 1022418281220735008) (lf 52232909938767) (lf 52232909938767)) (node (lf 16980549861) (lf 8560226095687728234544) (lf 16980549861) (lf 16980549861)))))) (node (node (node (node (node (lf 286739) (lf 8121147495) (lf 7674692312553558081592) (lf 286739)) (node (lf 24741897609229) (lf 3375481) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416071) (lf 9298122879135705120814) (lf 5436416071) (lf 5436416071)) (node (lf 12913288357932669026382) (lf 1022431475360464928) (lf 12913288357932669026382) (lf 12913288357932669026382))) (node (node (lf 113261375774858) (lf 17114783967) (lf 113261375774858) (lf 113261375774858)) (node (lf 7583703081) (lf 138550545711156) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898083468) (lf 9371909862027747311674) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 107598678076773038304280612) (lf 1022431477373730878) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3825475609) (lf 3277089) (lf 3825475609) (lf 3825475609)) (node (lf 1107989974287270038) (lf 139654620758136) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8855446076609906933904) (lf 9150566962934502342742) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 892971) (lf 8191291195521168441358) (lf 892971) (lf 892971))) (node (node (lf 125906229469349) (lf 3211601) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 138553095848026) (lf 12819325103) (lf 12819325103)) (node (lf 136904298930391) (lf 1022413881966198798) (lf 136904298930391) (lf 136904298930391)) (node (lf 16040714415) (lf 7674692299359418548256) (lf 16040714415) (lf 16040714415)))) (node (node (node (lf 1188989886728962064) (lf 66528440295513) (lf 8191237177614407335996) (lf 1188989886728962064)) (node (lf 103915728511141) (lf 3383707) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012101) (lf 9371783757939645825076) (lf 15638012101) (lf 15638012101)) (node (lf 1144037465621446862) (lf 1022439172210409508) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 10805715085) (lf 1144052860462170336) (lf 10805715085) (lf 10805715085)) (node (lf 3959840803) (lf 125358016593996) (lf 3959840803) (lf 3959840803)) (node (lf 131406606508239) (lf 8412679180088710447180) (lf 131406606508239) (lf 131406606508239)) (node (lf 135805324288167) (lf 1044959921408114758) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 50031738707979) (lf 3375405) (lf 50031738707979) (lf 50031738707979)) (node (lf 1116994424494424216) (lf 126455514972206) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6241853509) (lf 8486511200076538052698) (lf 6241853509) (lf 6241853509)) (node (lf 1958059) (lf 7674584206371291693076) (lf 1958059) (lf 1958059))) (node (node (lf 11745419427) (lf 3342681) (lf 11745419427) (lf 11745419427)) (node (lf 1441185969646010400) (lf 139654889193596) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 104576584816600607743361050) (lf 1022418280415428628) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16174948529) (lf 8560226086891635212320) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 10403029131) (lf 16712016057) (lf 8560280156475442823248) (lf 10403029131)) (node (lf 1433647) (lf 1884262) (lf 1433647) (lf 1433647)) (node (lf 14698520779) (lf 8412724202890844700724) (lf 14698520779) (lf 14698520779)) (node (lf 15101321437) (lf 1022418282294476848) (lf 15101321437) (lf 15101321437))) (node (node (lf 12013707411) (lf 3227913) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 123159664394326) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412365) (lf 9150621000632472748108) (lf 53331750412365) (lf 53331750412365)) (node (lf 66527500754985) (lf 8191020978444014092300) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1297089471455625232) (lf 3277113) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105015911211163) (lf 126456320278586) (lf 105015911211163) (lf 105015911211163)) (node (lf 103366625961301253300994070) (lf 9298194966416557129828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7315497005) (lf 7969714098252183502870) (lf 7315497005) (lf 7315497005))) (node (node (lf 11342766245) (lf 3490145) (lf 11342766245) (lf 11342766245)) (node (lf 6778560579) (lf 7600977387255553949740) (lf 6778560579) (lf 6778560579)) (node (lf 6510321755) (lf 1022424877619511318) (lf 6510321755) (lf 6510321755)) (node (lf 2007251) (lf 8191291207615796346916) (lf 2007251) (lf 2007251)))) (node (node (node (lf 112711552868493) (lf 14020088513050138345532) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105904807) (lf 119858445107246) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114947084) (lf 8043699252721969889338) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15101272225) (lf 1022431476971077688) (lf 15101272225) (lf 15101272225))) (node (node (lf 1237015) (lf 3227925) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 131956428636256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132505178595533) (lf 9371927887421373104206) (lf 132505178595533) (lf 132505178595533)) (node (lf 136904835915977) (lf 8191345237617185357836) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11476983971) (lf 3260741) (lf 11476983971) (lf 11476983971)) (node (lf 68723570810925) (lf 126457662455886) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076798002144061571270) (lf 1022418279878557708) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7584210991) (lf 7969732118148251156512) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154468875) (lf 3359083) (lf 3154468875) (lf 3154468875)) (node (lf 12027736546106405347394) (lf 8043618181331607306286) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 138553499295962) (lf 1022424877887946778) (lf 138553499295962) (lf 138553499295962)) (node (lf 991349) (lf 7969840213335401267248) (lf 991349) (lf 991349))))) (node (node (node (node (lf 1335435) (lf 7986798679) (lf 8191210153817619808312) (lf 1335435)) (node (lf 33538124849165) (lf 3473785) (lf 33538124849165) (lf 33538124849165)) (node (lf 5973286981) (lf 9298167915131978907694) (lf 5973286981) (lf 5973286981)) (node (lf 140202833862875) (lf 1044959918857977888) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 3288473615) (lf 17114587327) (lf 3288473615) (lf 3288473615)) (node (lf 97318524526737) (lf 117660227125306) (lf 97318524526737) (lf 97318524526737)) (node (lf 44535523106831) (lf 9298140900131284402234) (lf 44535523106831) (lf 44535523106831)) (node (lf 9003074085041039229124) (lf 1022425980218163268) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10805780631) (lf 3227941) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 117659287601196) (lf 1515577) (lf 1515577)) (node (lf 745555) (lf 9371954913417183887446) (lf 745555) (lf 745555)) (node (lf 811083) (lf 7674521155976508391444) (lf 811083) (lf 811083))) (node (node (lf 1026919682362613922) (lf 3342673) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 139650796044462) (lf 136354475212896) (lf 139650796044462) (lf 139650796044462)) (node (lf 1008925627905540248) (lf 1022425976594284558) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 62129454063665) (lf 7674701306558673305632) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1384601) (lf 13872496543863466164312) (lf 8560280145480326545468) (lf 1384601)) (node (lf 130304812916909) (lf 3506559) (lf 130304812916909) (lf 130304812916909)) (node (lf 8560262142083443769540) (lf 8412634130898297126964) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 53332690051105) (lf 1022418281623388198) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 14027071633) (lf 139654621692128) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 138552156323916) (lf 12550840499) (lf 12550840499)) (node (lf 113813078204559) (lf 9371909871923351961676) (lf 113813078204559) (lf 113813078204559)) (node (lf 9076870068535266394278) (lf 1022439175163199568) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1270064576834265098) (lf 3440943) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 32439015923739) (lf 102266661453876) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241689621) (lf 9298185953719744233562) (lf 6241689621) (lf 6241689621)) (node (lf 2056363) (lf 7969822183543728963604) (lf 2056363) (lf 2056363))) (node (node (lf 1035923583082487970) (lf 3473755) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1597507) (lf 8486285994806401679404) (lf 1597507) (lf 1597507)) (node (lf 121510733439179) (lf 1022425976996937748) (lf 121510733439179) (lf 121510733439179)) (node (lf 958547) (lf 8191345248612301635616) (lf 958547) (lf 958547)))) (node (node (node (lf 11476787339) (lf 1024123) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 2080894) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893197963) (lf 9371954894725486215220) (lf 13893197963) (lf 13893197963)) (node (lf 123710025179297) (lf 1022424879364341808) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 14161207443) (lf 3178765) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025196665124454420) (lf 136353804124246) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843434513) (lf 8265105228598277226574) (lf 62127843434513) (lf 62127843434513)) (node (lf 66527500738633) (lf 8117288045344570212364) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 15033704592) (lf 3440955) (lf 15033704592) (lf 15033704592)) (node (lf 9224218816401005428890) (lf 119860458373196) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610110882003) (lf 9298276032309361573990) (lf 122610110882003) (lf 122610110882003)) (node (lf 16175177901) (lf 7674674279463350894614) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879653541) (lf 3424613) (lf 11879653541) (lf 11879653541)) (node (lf 125907840311491) (lf 8412679162496524402732) (lf 125907840311491) (lf 125907840311491)) (node (lf 8389369947) (lf 1130517865746268182) (lf 8389369947) (lf 8389369947)) (node (lf 2023635) (lf 8560081975002093977638) (lf 2023635) (lf 2023635)))) (node (node (node (lf 112161729937549) (lf 16980484317) (lf 112161729937549) (lf 112161729937549)) (node (lf 8781505959783715651750) (lf 131953073193006) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 8855355991966666555450) (lf 121510062301381) (lf 121510062301381)) (node (lf 827491) (lf 1044959920468590648) (lf 827491) (lf 827491))) (node (node (lf 118207768879251) (lf 3211543) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416606375) (lf 126459138850916) (lf 12416606375) (lf 12416606375)) (node (lf 132505178595473) (lf 9371954909019137376334) (lf 132505178595473) (lf 132505178595473)) (node (lf 136905372803273) (lf 7674566188674247294990) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 55528894275619) (lf 3211591) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100905971885) (lf 139651802185806) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076798002144061472918) (lf 1022425976460066828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523735119) (lf 6789194540624220913696) (lf 8523735119) (lf 8523735119))) (node (node (lf 11745468587) (lf 3375473) (lf 11745468587) (lf 11745468587)) (node (lf 127007486189767) (lf 9297996778346138517550) (lf 127007486189767) (lf 127007486189767)) (node (lf 1826911) (lf 1022438072027676698) (lf 1826911) (lf 1826911)) (node (lf 8389566517) (lf 8117423173124600873008) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1597603) (lf 2040055) (lf 8117504242315940200504) (lf 1597603)) (node (lf 90673421238057828838834188) (lf 3375485) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 7527109350565335220276) (lf 7047159881) (lf 7047159881)) (node (lf 122610245099727) (lf 1022420480512458788) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 5435957261) (lf 17114833121) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833297) (lf 126456320278586) (lf 132503030833297) (lf 132503030833297)) (node (lf 100949364581849158054887438) (lf 8486529196882861523002) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9003074083391570215076) (lf 1022438074846249028) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 12416393365) (lf 3162407) (lf 12416393365) (lf 12416393365)) (node (lf 8120639513) (lf 136350985551916) (lf 8120639513) (lf 8120639513)) (node (lf 14430134419) (lf 9371972927815693402198) (lf 14430134419) (lf 14430134419)) (node (lf 1958125) (lf 6493974571253223391252) (lf 1958125) (lf 1958125))) (node (node (lf 56628003282983) (lf 3473749) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228325425) (lf 136354743648356) (lf 4228325425) (lf 4228325425)) (node (lf 1117015867454455960) (lf 1022439170734014478) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13577312605488242360368) (lf 7674728328156437577760) (lf 13577312605488242360368) (lf 13577312605488242360368)))) (node (node (node (lf 1138699) (lf 16712130793) (lf 8117504248913009967172) (lf 1138699)) (node (lf 130303739076749) (lf 1474612) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107537483) (lf 8265069185507607035956) (lf 6107537483) (lf 6107537483)) (node (lf 53332555800657) (lf 1022424878693253158) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 1466531) (lf 123159127523406) (lf 1466531) (lf 1466531)) (node (lf 131406606491791) (lf 8412724216084984234060) (lf 131406606491791) (lf 131406606491791)) (node (lf 62129454243941) (lf 1022439175700070488) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 119857170497674) (lf 3227955) (lf 119857170497674) (lf 119857170497674)) (node (lf 94905178115550791936065562) (lf 126455917625396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12544308438262711091220) (lf 9372081016405773746266) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8389533805) (lf 7969840197942238478356) (lf 8389533805) (lf 8389533805))) (node (node (lf 3825541159) (lf 3244383) (lf 3825541159) (lf 3825541159)) (node (lf 13356277955) (lf 9371756731943835041836) (lf 13356277955) (lf 13356277955)) (node (lf 122610245066907) (lf 1022439171136667668) (lf 122610245066907) (lf 122610245066907)) (node (lf 974899) (lf 7674638258362913259556) (lf 974899) (lf 974899)))) (node (node (node (lf 7453250302387237781643) (lf 2072827) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 117659287601196) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132727140427) (lf 9371972909123995729972) (lf 51132727140427) (lf 51132727140427)) (node (lf 123709890961617) (lf 1130522265537675312) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1220629) (lf 3293453) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 125358956118106) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192721) (lf 9150548944137946316878) (lf 62128917192721) (lf 62128917192721)) (node (lf 108807456308923179341512744) (lf 8117360102938608271372) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2617548835) (lf 3375425) (lf 2617548835) (lf 2617548835)) (node (lf 4094124077) (lf 131955086458956) (lf 4094124077) (lf 4094124077)) (node (lf 135804653084887) (lf 1022395190134030348) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980484301) (lf 7231844337501482516506) (lf 16980484301) (lf 16980484301))) (node (node (lf 15637815465) (lf 3408231) (lf 15637815465) (lf 15637815465)) (node (lf 125357748953282) (lf 9298276000423524368428) (lf 125357748953282) (lf 125357748953282)) (node (lf 68725987057741) (lf 1044959918186889238) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056371) (lf 6936804530807277813808) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1216014783430656015) (lf 2089087) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8781505959233624260750) (lf 113261777895476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 8412643141396086767674) (lf 130306155323533) (lf 130306155323533)) (node (lf 1892579) (lf 1022431477239513148) (lf 1892579) (lf 1892579))) (node (node (lf 1253401) (lf 3326231) (lf 1253401) (lf 1253401)) (node (lf 16577454265) (lf 139653278580836) (lf 16577454265) (lf 16577454265)) (node (lf 123709085556881) (lf 8855473096552094679118) (lf 123709085556881) (lf 123709085556881)) (node (lf 8855486620552901755048) (lf 7674638246268285353998) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10773348923201055662114) (lf 3342663) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 138551150198956) (lf 126458199326806) (lf 138551150198956) (lf 138551150198956)) (node (lf 8120901719) (lf 1022439170599796748) (lf 8120901719) (lf 8120901719)) (node (lf 17114734831) (lf 7969786161343779700768) (lf 17114734831) (lf 17114734831))) (node (node (lf 11745452195) (lf 3482023) (lf 11745452195) (lf 11745452195)) (node (lf 127008023109831) (lf 8486421103894734667822) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332690001999) (lf 1022408385615937568) (lf 53332690001999) (lf 53332690001999)) (node (lf 16980582645) (lf 7674737344151785357360) (lf 16980582645) (lf 16980582645))))) (node (node (node (node (lf 598033) (lf 16577781975) (lf 8560289150480558047288) (lf 598033)) (node (lf 97318390292621) (lf 3473789) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270279) (lf 8264979113515059462196) (lf 14564270279) (lf 14564270279)) (node (lf 9371954918371161194702) (lf 1022431475628900388) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 9731956877) (lf 16980582641) (lf 9731956877) (lf 9731956877)) (node (lf 1080961229026295952) (lf 113263388508236) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 114912858300559) (lf 8486430127586663841868) (lf 114912858300559) (lf 114912858300559)) (node (lf 108203214782563847118798886) (lf 1022431477910601798) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14564139161) (lf 3309863) (lf 14564139161) (lf 14564139161)) (node (lf 16711622825) (lf 113261375242286) (lf 16711622825) (lf 16711622825)) (node (lf 5973368901) (lf 9150666042126304673878) (lf 5973368901) (lf 5973368901)) (node (lf 1941675) (lf 7969714097152671875092) (lf 1941675) (lf 1941675))) (node (node (lf 1324114368627277863) (lf 3424599) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 4094107681) (lf 136354877866086) (lf 4094107681) (lf 4094107681)) (node (lf 52232909840411) (lf 1022405086275698708) (lf 52232909840411) (lf 52232909840411)) (node (lf 132507057856721) (lf 7674737335355692335136) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1812062219) (lf 16712114409) (lf 8191327255104513048646) (lf 1812062219)) (node (lf 8707655931444491223180) (lf 1753174) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302214667) (lf 9298122882434240004148) (lf 5302214667) (lf 5302214667)) (node (lf 12986944728738600517712) (lf 1130522264866586662) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 3422773267) (lf 3547567) (lf 3422773267) (lf 3422773267)) (node (lf 1482805) (lf 136353267253326) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297806) (lf 8486529206778466173004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528037642343) (lf 1044959922884509788) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 981886983751221386) (lf 3391797) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 117660227125306) (lf 105016045559963) (lf 105016045559963)) (node (lf 48934106488855) (lf 8855473106447699329120) (lf 48934106488855) (lf 48934106488855)) (node (lf 7315693645) (lf 8191291198819703324692) (lf 7315693645) (lf 7315693645))) (node (node (lf 7046766629) (lf 3375457) (lf 7046766629) (lf 7046766629)) (node (lf 14161600707) (lf 8043618180232095678508) (lf 14161600707) (lf 14161600707)) (node (lf 9224371956933029609626) (lf 1022408384944848918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 111830139851395718072385586) (lf 8560118002699601379364) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 9887797121270329483274) (lf 2072701) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 97318524477583) (lf 126455380754476) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132727140365) (lf 9150666023434607001652) (lf 51132727140365) (lf 51132727140365)) (node (lf 123709890896033) (lf 1022420481854636088) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10201768082) (lf 3244303) (lf 10201768082) (lf 10201768082)) (node (lf 103915996881045) (lf 138553095848026) (lf 103915996881045) (lf 103915996881045)) (node (lf 101553901350691461298487312) (lf 8486484171881704013902) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132506789404901) (lf 8191183108030599725068) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3422904355) (lf 3359043) (lf 3422904355) (lf 3422904355)) (node (lf 68723570860077) (lf 117661569302606) (lf 68723570860077) (lf 68723570860077)) (node (lf 122609976631495) (lf 1022405085738827788) (lf 122609976631495) (lf 122609976631495)) (node (lf 1957999) (lf 6125057710773940551712) (lf 1957999) (lf 1957999))) (node (node (lf 3154485291) (lf 3211625) (lf 3154485291) (lf 3154485291)) (node (lf 56629748359235) (lf 8043591159733843034158) (lf 56629748359235) (lf 56629748359235)) (node (lf 139103053766861) (lf 1022413882771505178) (lf 139103053766861) (lf 139103053766861)) (node (lf 9224480056518695862450) (lf 8191183127821809025072) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 95667176464522) (lf 14093884496544902529086) (lf 95667176464522) (lf 95667176464522)) (node (lf 3288719377) (lf 125356405981236) (lf 3288719377) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 8043744288718243676218) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 64328477483045) (lf 1022438074309378108) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 5972893719) (lf 3277083) (lf 5972893719) (lf 5972893719)) (node (lf 12819259543) (lf 139653412798566) (lf 12819259543) (lf 12819259543)) (node (lf 8855446076609906966728) (lf 9372062995410194464846) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 909421) (lf 7674692289463813898254) (lf 909421) (lf 909421))) (node (node (lf 125905692565667) (lf 3440975) (lf 125905692565667) (lf 125905692565667)) (node (lf 4228341807) (lf 139652339056726) (lf 4228341807) (lf 4228341807)) (node (lf 8120901705) (lf 1022401787338113038) (lf 8120901705) (lf 8120901705)) (node (lf 16040911055) (lf 7674674284960909033504) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550758539) (lf 3424627) (lf 12550758539) (lf 12550758539)) (node (lf 1035945575865450695) (lf 8486430111093989425198) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 69825364451415) (lf 1022420480244023328) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980549813) (lf 8117540266714912718896) (lf 16980549813) (lf 16980549813)))))))
set_option maxRecDepth 524288 in
private def p43785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x285446851d9815a00d28ebc85b0bcd47561e28530a3a7009c0bb91d1921a23128e7c65f02a547362e78ad6a397231c5028988a3930a5c01a490f940a243a8e3c0a50069471682d83a4a387047c01a413b90b6217409cc13b001a04e266cc60119b147060f0835f066946fe14891bd8ef609ca8ddd05f0fda1c1443051b98a260efc1fc51b7861a0c1406591b5822203d28d9c1bb02e9467e42d85bf0b7a1c948cf51b1a3221704399851b0a3246be0fa81f1003146b63a2836510cd428e85189a8933f28344cf51ab816200d24a9c95d12a5276e4fb89daa35309ec12a51a787ee1ab24a5ca25129621fe428887f0f6e0cc28d2c9c10c81468e8538a16a3431e4c13c826ea33f1f3c448519d8a2217c42d0519b80660a828ccd13d0e65449e39d9126a32f286c4e051158ce244528cac80b0ed221f28c9c0a30101464639487d90b81463e1f1869ca31b1adc3c9518b8dea46260ea8326a30f289c4ab5185888611f247cca1311f1460e48388c99192009a829c85d0e6207f40ff9052929326ec4a451818a2215224f5c76310f91c564f58714a2d71d3c226916aa29f21743ee82bb057a453c2e1517f8a32006245dc8bb143145f62648794a2f707e43995179a29a1cca8bbc85d03f20e2c3c283490fa222428baca271351428642e813308a642848b9488390a2220a8b9c85d03fe04cc1a75171805a00c40a5516f87ee053a8b6c76f110541d6427874506ca09ec43383a9138f286450d8958917b22f44e3459190ba41d22c6c5750a910a762c680310b210a6e14e802b053515be42e8389209915a62b787cf0ad145ae3bc8732a2d3113c2258018a2cf21444309165a236458e428880b0ed221fa8b0c1d70df11a8633886a0a2bf19dc3bf83f7103e1aca8aec443225d456e0e681c70d21279e33b867b035d230646089e70e2945663a790e7047a0a440d749b1917a26c28abc60110a245544308a17118226a45129090a2ab180421e876f10a21eac3d7887d0a0a16824d5ca1b1355454e229914ea2a30154098914f88a200628a6c449088a00628a5c87d0a0b14144d55149802a04da8a3c0550782034c00c514584ba0a7a8a1c2850f25450635b869ea27f2764515513d8cf219ec00c513b901a180c43e5139943e25f64fb897ca26f131425f51358f2644ce50c8a1b13e144c682c89eea25f1d6c86f512d8a1e17342d0512b8ec644a6428887ea24f0a143ca51258ea61cca891c6750ffa1d44348512183f209ca88fc6750eaa437a88ec27d0f29446e8868a24a2330c1c3ee857093b328344ec511783be09f412849e993d21c5288ac3e30d41444e054829ea22314342a2487d90a221f2887c9a9221b289c50b493193ee24c2885c0c301c123264f688c8a2130ae43ef80cf060d441e1db83fa85d7071c0b0818e85c30b843e482eaa20b02b40a95103845a01a2880ca15120504be28985bc825b04bc000812ca1ff032406387dea1fb00ec02d50fb855e0d2287cc82301e943de1568306a1eb1fec072414f9042053a879c7d10fba159a878c54f0aae1f7a877c0d30b6e14727d6d0ef1f5a10547d050ef882e104c7d350ed822e00d2355c6770d561cca875c161031943a633a867907a9439e0e481c70479439670284071c0d12b625683bd877a0fe2871c267068e059c100504fa09e43841ff83fd09420edc23e50e18836107423e504f895a413a7b7c1c3037e3dbc1148f60a1bf21740f98732a1bb1dfc86dc4430e653d7e0dc81bf1ebd037606280dca1b3031486bc11701b943560f7875b21a7111c39945638ac6157c3ef50d182360522867c41d0942141a866c7a10a11432e2108034a19308b415050c78cee216440c87dea18b08cc03450c380d201ac3ad823ca183029c0a450bf8856211c3d086fa921b285448650bd800605d43a08178a177046c0a850b9800a009c1f288c312db284c4b644f189e200d285bc1f3048608f41a790b5808e42ce054806aa16310ac01a50af8e0221a450b88c1129627ec19887110f7d1c0638087070f7e0cc44ff8a0d129d42b606180e2a10b216c3069084a15700a42c750a98f0e130a834c51310b641a42e1845107f5429e513894aa14b422c31f50a3944e26fa282c8bb145113fe27f802d0a09119e263843308cd42863ee85c2a0a341442e150738cde1fcc3a09072a13f0abc174509d9352143c1e588c1132214c284dc5750c7d426633a868ea12f23c450288dea12b208c3ef509390b6111c2e0509190a21dbc21e887d0f6a1682847c8570eae111c43a87c70b81256e51883a9117f22fc4ad508d856a1f7a845d059137d422643387070661421e42d85130c2e421622685baa107216c2898617089a170a840c7ef0e8a0d9c431507f90ba0ad41a4507d90e622b283dc8511102220c3d586ff10c541e6514894d9436253283bc2a5066141d615a81f9069141ce0b98688a0e3131c31f506f884e1bea836c851135226ac46088bb142e28a443086ff10f941ae46d8a13130941a622685130b85419e38a8a2913d3286c4f450658fc61d0c43150638af22024830c7e9062620ca82fc8530a1e173c2d0505d84f61dc41c183a510fe416e4ab9059944e289282bc8bd145d41562e98530a0a71704828c5190a3600620a7c6770f0206b4359414d829a00a40a7504f877a1002826c81d11211bd6014802f05411bce37980330de9) (q (ReplayFast.packedGroup 6 0x1fec172525d81d623b445b525b8ffa426292cc04d2325495e0268080a4ab139422184b8a4a7172421b89e4a4a317248f34339854a0ce2927c68513a714c44cc89d2a49b175c925c74310c149268878864a48f1d0c2e89217221e2182922c2a513fd490e0528084a48315f42e3863ea47f02bc0a55223917a18fa84dc5d52135485e28885d123cf10dc2d051e18bb616ea0c9c1cf0325477e0eb86f6a383143c8ddc43d0b4146c62988995135946b63f3857d105d46763a185d722cd463e30585130b7544b639e9166a22f0f2c342510183ca0ce2877c1d70df525fe4bf899f0a894326051808489771c9425d50b7876e0ff2857c9b10b41424645988b6a11315dc41749d5886e275283bc85123bd417642791e0a0af216c8d8505190ba42da7b7c84f215d289e4279088943719d49114a158572485a509c84f23751c0e42d90508e031c0c3804a0d90a24172505c80f231d28160e28f6e940718048484a018ce2415a4fdc85520ed27de33891e693eb075488049ed90aa47024f2c8532339278e42791ac93c31d9c88b49d590a644b24e7c54f21dd273605490c8866b215419a46858cde1a1234ec6710d39220642888808d3f19c434f49939436264a4e4ca1b139924d65138934876b289c1da49bd944e27524cdca271335002e4f6800a92cf27b44b3491d93da2472488c9ed122123564f688d491c327b4470498b93da262a4b9c9ed12e5233650288cc92e328144f04965940a259248dca05123523c650288f091cf2814473495d940a25c2495c95d125526864e489a0933327244cc471593ee1c524ddc9f713e926d65068a0a928328344a04995941a26524d3ca0d139d25564aa89bc92d725544b5498f92aa27924bcc955134d25de4aa898e92c725544bb49239376248a4afc9bb13c524ce4dd8932923f26ec48f49139376244a45aca15116924ee50a896291f7285447d4925942624920f6ca1303d922ce50988b29273284c4da49179426245a3dfca030f7d24de50087be926b27ec3df441992f210621dac95f07690aae49c82aa924b24d4155492392760aaa466c937055507b649181ec919724940f64027919a009a462c8cb004d230e4628026916f230c013400b916e002a45cc8b9001522d645a800aa2831d843389140a2db21448b6433190aa0cc219cc85506710cce42a8332866f215419b4861909e2182434c84f10d1219e4278866a0cb213c832488590a222122d2c8530b49168642985a08b47214c2d145a790a6169a343c66f0d0d1a263378688a3eb19dc8fa521d89ce48728dfc1ef237d440e0549102a2b719d48ad513b8ede44ea097c85b025d43ee42e90faa1d7071c87550e380a6438a85fc1d9217d431602390c491232164448504d90b241322dfc85b0b7d16f642d85bc86a321741a845c390b6170a2ddc85b0b75170642d85c0a11f177c84741698cf605a21e1c67907851ace33b86b28d2319d434846958cea1a52358c6770d611abe33b86ae8d5b19dc356434990ba0d221a5c85d06950d3642e834c869f21741a75081909e4202349c6750d251a5e33a869690eb215c43a468f8e921a3a8c8c85b232122ce459800aa47b01fc027805180a21cca91dc02701b2239446252398b5a04e291bc3fd0cf20efc3ef52358fbe035491652338e5607fc0fe92318fbe48be28a8517003148b6395922c9b573a24742852b1b5548b639480572279415e3b4869e930721443b78499110a415c4c1522b814a127c914c0510101489e0fc838704e5481e33b81ad240d48963a081730425469e40a87790cee1b8c8d352238cf61cac0c7823ea44310cc26384989a3b202c4068d1ca42b0c8490a521981e2486290fc11d02a5484e9098aaea43b1de490dc443097d48662c58568a42f004c06581af0619485618f8034a427173456f5211a0b2272a8cbc1e5070a484250cd197143148463b8910d909e4432512ca27144a458a907c7eb0e7a218e4278862a41b19dc9034943928624a64fb8928a41710f482f52098c9e05428c3c3e31d4924b68c3892ca0b7416c1d34865909e219283bc1e520ed481e371881323e9481610e8732a21b218c4a5d10d129526064fb8980a407288c45f83a4a2cb213c8b28862a40315443ef51ff854a0b2a4e8c2cb13a227dc4a151f184f647c28fec93112a147ee1ba8242a3f306cc7224d0b9a16009a8fbc0271a16018a8fac7750d5d47ce8538956a3e3077c12849a99352289c4df863e8d1f19d434751ef856a0c12347c7f90dd21a3a8f6c31d06f547ae4fb89d0a3d3216442e8261071d479e3b4869c918f281446380269213263c0a389551211479627091cba396009a8e8c02723a205d28f1c2eb061147863f5873d0cde0b9c172816b06a61a1c43191d9939e283450e515784ba06ba476ca1311d9440608d91d893fb286c4fe87be9a1f172c8ab4ce5828e339447848e5942a2392685d1db118932c62ec8cb099df02dc0754cdb99de17c42f985f519b533be6858cef0bfa343a685c5ff0c02333a680ccdd0c063402673cd0b0bee339a666c5f90bf6333265accb51a53171c2e68cbc996b34a42e98cb491a3440446844fd89fa00d25f7c38317dd27fe50689ff0f7d24fe50d893e9a13240446dca1311b53396502890499b3339466c8d0899cb17fc3018ce4a3bf202c3b4856d0ad617bc1ee8885227e1a728eec98723b7) (ReplayFast.packedGroup 6 0x1a748b188071aa54d8e33a8443111e318445587fd26c3215c17b82ed0ac6157a1e8c3210d32139c3a684430ef21e8c1e8802d014602a417b84bf09020bb44478c61216e0edc4558d1710ae4d841eb43d18f461a64221874d09ce1de49ba83d118c212fc9b891e905ee4d8a9b8c2610d32110c9b8537783ca09529bac44310b2223c44484bf26e709849b19371a16e12049b7c04500fd42de20d90b6a6c7075422183f107da00d4088856b0f8e1f743ec936126c64db61eb8480a6d7202c8b19367a4ea41de4da8a2a98c3191c308904e87a30c84455885703aa1e8c273874d08861de41768b3906361ffc01a841b21c2120443983d10e66096462bc21f05310f463a684e7088600d420d848107a219ec3958bb305d2037c00680c500d20d3c148838e984b055c0ba4bb38452063259cc2f505da0bdc45588570d3207543d184e70e9a110c22a877909120df43c58327006203dc08b811b0abe0fc468b8c3d0b8a177c439936107ae12049b1867b0e561f640c7856b09662ecc148838f069e048c59c9367176a30945cb86c70d8a309c1648e1f1c4237d4620c63d1485309e6bd8db10122472a612cc211b5a1a046d04c2185922ede710852b1c352ed66dc82c91c512ce63ec8b3918c2315c62786b90afa3ae259cc56b0bde19c483b9163145226ac59c86b9261231025d9c7d90ce20df414c838726ce4da45d98357184a30849b58c26976719c45da8bb717664dae35c9076a6d30d541b08a52a6cf36a49b2ce730a5639ea9b1c5630e6612fc10f8bd2a6c319d434885630e661f7c0b184bf009e48ba61ec3f110ae110c241847d10ea08b45e984bf187a158a68bc86b0ffa2f3e1eb847c8abf215c91b90b710d611f2190c69909ce1d343bc889f1132211c42187a90642157c90a83ed16f9157e221874d09ce1de401680a301520a4c25f8481216e0edc2af43218642139c3bc874d0f5207542218bcf07e20fb401a80a301520a4c25f84810abf157c1c7935d187b19d41eb4bcf863a1a6427387790e9a1ea40ea844306fa0c3c9b08bcf052e485487085c5187a1cf45644c3d987a1fac8b38ad2987b345c61e87ef22cd2f3e13c869908860df45e984bf209e17145e75361a1320f4485b4bd384c2028c14c4bcfa6c60d949b08bd3179e1fac8b353618e7a4d829b1d20310ce483c9b0c745179d4d7e441908b0c854d7642e82b521294d6e08c80e4a6b307cc1a652d7823a4b5c2c75339856a4ce29abc50d0a654d56053806ea6a71dfc0d586b2a6a303649a7c8e511dd4d363bf8732a697013409b5349813e01ba9a3c2b5060d4d160df88c8a6871f8c43252638fda498a9a0c2b507120d2a99fc73f26094cf6152835506654cee014829ea6730e1c0fc8350a66f2014440533581a614740088136a66720344405331835a0c32997c19504ad477604b84e323ba017a996c74310cd4cae06580f4942b28540d7800f026d4ca63da870b0b41497e18e925e98f7220c44086ff0f562182637cc7b098e31ba993c02901bd4c863fa9320a64b1dfc40f83f70d594c8e0b987f30d0d4c863f88c52a63f0d744fd531d8ee2220a92fc2ad24bd4c6e3f68864a6331ad43435317900e27fa98ac2b7035d4c4e156831d05c54c460f78240a61f07bc139530d90021f7a985c1ef0e652f2e3a18bcaa613143c2d153078f0a0e2c448530587961a2261cc18905d130ce61984c718714c0e157923321f54c061a187dea4cf200493352ff90c2446c44052fda4660d3a97dc443255f1dfc95752f98ea64bde4009098a5eb011400c52f38aee14c2978c1890d212f2e3a28bcaa5df1ad435752ed8fde2192473c8e701b14bae49a8a16a5d3231c46f52e780664b9601785968b1b14342c652e38e620902970c0a709014b7e2218620a5bb00ac96dc02f029546660998131068e466296cc02d07a94b5e0168150a5ab00a428452d3855e0b92968c33f02714b3e11a8732a59b06243aa8696a59700a42cb52c98ea60f5a926c7ed249a443c4ea52c786d621d2962c35703c20cd2961c7870e654b062868530a57f422c32052bd83e60d2295dc2af0fbd4ae620a81c52397472c26e506d900a1f8c83652b78e7a1fac43052b583e643ea959c17d04794a8e28792a2a3c3111c8f052b1898a4abe1fb84b8a55b0eec1e952ab8e8a0d9443152a38fda173c836ca1320da168451492a2a55315e4320495d92ba2622953c9c1137e22ec82c88610dfe21f2952d0590b424a8e385887ca54347ac342529f8d6a0f74356529d9362168a94dc6b5253315cc4175297a236218a94ac16503154a4e4cc8a20a5230edc1fc528f8bae49342639223a4462882940c86323460cca936c7e3101249b42bb905f07ba26b494086aca51b1df440c841f085a1ab2945c6b30d5a073437e528986a60d2287cc0cb21f14a1e1ee84b8a50b25ac0134a0b94164a0e41789bd937a281a940c9b50d6a20ba93fc8bb13390f463a983d12131496e3a8925aa3630f2c8d8527d809a01fa93dc8bb141149e608f8596a4ef076437b52758fca1ae4418527383b21bea938c5cb0aea469650991a4a4df231448f8198a4db14442bb905f0a8a267c4d6526b83f20d22043c04d010d49a635c91178e7e445a8d8c5cd23622752933c18905c549968878868a4c71d144344a13935622ec5095055879615d428687f120a9498645a88dca4bf))) (q (ReplayFast.packedGroup 6 0x137400d8e9a931b384471d8e451b0a06fc20980910db613744af898c925b19ec33a81d5176602a433b84431b9212fc630888f05e6115424488ab125a27d401a80f7166a384471d8e45037e104c74d4b358f8a075433b84431b9212fc630888f11561f6c49680a90f9a1f4c91b8c3d08f200d407b867b0cea2ecc22a8489166a366474e8eb31c5202442078c278366472a59ac44303aa02a425f888f0cee3184455892d006a105c0dc8b34925b110c1f6892d21c12cd60ea8443097e223c33d8675176619dc63088ab0f9a1f6c3e987c508aa122401880f7022e046c18d9237187a11e44398c271d363a4470f8e770d020b2459a4e9ba396024404d8d809d2b075433a867b08aa3aa471e8eb9037210546c9809109ba262448d8e3f1766388472bc157033938fe33a86791c47120420d83d69b931f343e98677088612cc051937293bb0bcc0ea872b0fb6110c22a8489097a12e4051826117a6223c03f838f24fa080c01b804505ea0d3c241836d044e191c85d88ab104a485420189dd1ae63aa471e8eb91ba2382404b81b901f647da4eece3f1cae06e436d89dd12da245c0ce800902ae0f9c70e416389ce1d3422184550ef21e2c34c8163097a12e44478dc90cea1f6c39587d90f9a24bc3d481d505e6028c1308bd300fe0e3c93e8203006e01141a7848306da191c85d88ab242a100c6e78e3f1cae1a6c7028e9f1c4635ba72bce3b1ac6388c6fb4e3f9c1e3acc6bc8e238c7a47726e7cea11c7a1a6c75c492f911e211c0ec86f905ea109c2b6847d0c8e24ba6e4c4e708861de40b184bd0972223c34c874d05a21ea442381d905ea157e2af885710ba1cbc3ea87d710b622ac1c7864705e601ec03e847d084e43b437c868d079e05a400c8bc5827203522afc1d9108e223c399804f04d201fc1c7802d0052027c17b82ed067a0d1c37c83270906200432392fd0fbe16a431142d1814609848f4923c82c71a64273874d08861de43c581630a7242dc23e82d10abe209444f88a51132211c34787a9178a475c3994d258122326648988c497af216c8f48623097d2f1622186990a7242dc24080a905e6075423e85c508aa12241be86790cf60ff45d9803108062f14259815105ea2f5c6928c99149a18f43f68b8b225a2e4a692ce911c3e3acc3408575171532667018e0f1ebe37d46dd8d810d0203fc0488c87918a257c36e4bd79b263aa471e8eb91ba2382404881b901f6472a5e2c6990a72110c85b8481015212fc595c0451671157e3a684e708861a640b18539216e12043bc8b2b097e01142af82d108aa12243c5806917ae303c1d78bc48cfb373429e8eae875f14e485b81d908421be417a83fd0cfa19d41d7873310b222ac3148c57082613644c48965079a3a6c29e8dc898af3ac429e8dce981f1d342738443216e12042af84550ef2303c13c87a903b2108417990cb0df20ff407b867d0cea0ebc3998eab1d2a38fc04e840d079a06d49424c0f84061d342738443216e120422a877909121e2c607873310b23aac74a8e57115610343d182f3045218a475d8e3f1c4613640dc868102ae05dc489898c981f1d342738443216e12042af84550ef212243c586790cf619d47548e931caa0ff420687a303aa0bcc5d9803126ea3ae41938e3d1c4222ac15f81b902ae05d4314891512ee13625ebc74d0d3214e485b8481008a215c399867907fa10845e2c7a91673098403f4b2b8e9a139c221869902c614e485b847d111e3184497c8ab125b177c311455f88861d342738779005a00ac04f80a9097e1ea41e8d3630df10b463a684e708861a640b18539216e120423e87790e56012416884bf111e318419083d1063a22ac2af8069005a4d822afc72b0e9a087c3d4842126c10f463a684e708861a640b18539216e12043bc892d07a2157c42382590f5124b6015802901520c9c3b6c8470f51157e3a684e708861a640b18539216e12043bc83d1108e1ea40ea8c5687a31d3427384430d32058c29c90b708fa1de416884bf111e3184190872b11564d8459c84210f510c86435884311550b463a684e708861a640b18539216e1204395872f0ef2027c134923c82c71a64221874d09ce1de419083d10f521ad40ec84210df219d49b184bf0abe216444a8889113a1ccc0278269125e20040b190b7246e0b4434b416385ea013c134892f10020f74221830f0ad63054285892d02c6201c34b83c500fe027c24185c50eda1f8c4188a0f1412276c45d869d0dfe21823b6c8070fce20c45078a0913b6264c34e85310eda15f4607492d809e09a40ee885906fa0c3c3e387dd245e48cc0f8892c962f1d143f68862925b01c44968b1717ae0d645e24b1786ca0d5c64c492d962e2cac3b6827b04aa24b41d2492f864e00a403f455f89ce1de43a683d10f52110c34c83210842076437c9363097e19d417b82ed125e215c3fe855f0e6648cc134838e925f1a640ec84210df20bd417b837d07ba1ad46a9844326c612fc33a830f125e321c39982691a49321e34c885d0faa15ac85b8d23190e11f43f1880706b21714418927b10c934965ec838e92ab255447b4c15a45e15aa5ecc04f0e5e0bb417b807f0052027c1938481100248cc85b492f86fa0f746a980711a4a15ac3ea873303ba013c134922f182a07c4497827b17b1354e4059163227e27da497c76d04aa24bc49889d9145a) (q (ReplayFast.packedGroup 6 0x4ecc51653c58c16159a9e1c2af213e0b8c08b80dea78306243aa823ca77f27244f84c27984e28aa9dec6c927771a1c9db8830a7731b2434253b793922822950d2a1141d4ed608e923ea76726ec3c953b18f9e21329d7c817063a43da9d6d05910f94eae3f7835d10c54ea6898887ca74f04642c752f18eaa4bc2981c85d26054e968988790a74717549d0c7ed10c14e7e27f8509014a130a60ac013001a03bc60a539d849e06629cdc2c702e94e6606780cd0fbd4e5e022809f00d201ac62b807f272b110c3c3936ca7271e0413744878142052223fd38b116d11ee243871d08fd11b623d846d0e65242604d890909b54e4615d81fd069d4e3e08a80dea71b244c4b4419b8d36066a490c09b1312136c2448c5687d71a6c0cd83eb12c6248286dc3d707a61d4c86d538b922e06649c4c24700fd4e1e38f873109051e6e21585090f3e1e6c39951d7909610b437c86971096475c3a486f8a70b200434b44c192c623da25dc4bb09814e0e330814c92671df4448428b918a24cc145536182ae4d840cd8917121622dc3658176a70300bc2ca537f816214229bec4750a114dee0558506a6f300cc017858ea67700bc99d537581d2001c0cc5373837247da90dc78324354dc638b872509054db63ad930a98c3166c63053638d6e346a9b0c6c10d6e474a9a7c91703314a1646788db00e54856019802b0a0d47a635b83cca3af212c37d51cb8186037a89ac0a7243d0ebe39b83aea25b102c463508f8162141c019829ea09f1cdc3f7836310c5079e20a878f04a2095c0f181e7012242427afc2ad05ed3bb64108781035a1aba75dc71d0e6208f2758c7590ffe21d2755c46b08ee1cca185c1bd01fa2322181c30b0fa20c0a74dc53f01d52e36331850896272c945c6827d16253a560688047068604f273ec0d10fbd235e15687de82cb05940c740258046007c0128175122623ac46b8e7981b2000402d42fb818a037a178c2fb05e21f7a4dcc8e11371392e023806a9c67014c09b4e2d922623aa711c03900ea01746fcd1db11b937263aa873304461a426e2c0d9269e03aa15cc2b90031137e26f88de9a4f02f409580eb11e223f268bc91f033d318601d805b025623e44674c57808a027c040487fa0b2429c43f4c0f92b2255c4a6905910fd2f5e3ed87cd061124b642a87cb0e2a2544516887e8f971ecc3dd872fa2521a9683c833089b3073c0c743afa26a218219ec1d103190bde40b830485db1fb42ea8864852702b485d41a181f6263405e88df11e203aa0b1c4130c7a026c8f241558ef21e2c273874d0886058c14984b9097e0bb43d4884708420bdc42b885d10b222ac19e83f30dbe05540d083d70902011403441a180f60e3a0aac1d905e61cbc0aa831b0d4a432c04f824082ab217442c86290e5e215c17a845509120c9c1ba811b047a0ebc0c78155071e1f2c3ea856b0912091c0d08bd71d55068626c892d131238b448d81a097af315c51f492d89b2262448d81a1074237e2352c1d906360b54865809f047d0ebe6e28e7d1cf238cc72580ff082602740da91ca867b139c3bc874d05da1ea442382f710ae0bd414987cb0faa15ac39784430972108425f816308aa12243c590b707fa1204008809f00d2303c1d78aca85ef139c3bc874d05ea110c14984b9097e24b4399804f17ae0bdc19e848308fa027c85b86a5182930f62ea85cf1a4d2f66289856a867b17143bc84e70e9a110c14984b9097e0bb43d4884703b21084496873317ae1be45ec826903ba1ad40b1838f06fa0c3c44a8b9f17422d1c1ac87e3067a2192613c9b510612f66134844317b12f5e3bc84e708860a4c25f874d125a1ccc134804f09720bb43d4842107e61b7c9b6809f00fd2f3e2ff906c8d4b07c40344563901215e42f885448abf1f944028831141e281c8f590590d0a0f4637f9128867b287450b89b5214e20c4190c7b706610bb63bc84e708860a4c25f874d125a0b42149c92d0e9a139c3bc833d0f520b4427387790e9a0cf43d4888f125a110c25e8321114a210c41d855f05da21745eb838f07da0a4c90a42ed83aa110c399825907a20bb42b192368643139c3bc874d067a1ea449683210abf0bdc17991f486430754447844318c222ac42b873304b20f449b1832087a300b420d8299043e1202190c443111e318445583d106424d821e8c443209e11f41f883d6867b110c3a684e70ef2211c0ec855f097a10841e884e708861de42af84bd0842211c3d1892d07ee0fcc35286a90dbe0cf259ac0bd01d127d6047808d1ee9277608b82d7064d263601f8074925f026c0488eec89bf23c4074433d89ce110c3bc888f0e9a137c1c7885d0e660cf41a383d708fa191c455908f0c45137e27384430ef2223c3a6827103f607dc39780190572137c3ef851b07ae188c323847c89bf139c3a684431a2e22ac3238bce89b3136400f84de8abf1de4259855f05e62084359455f83b2211c17a888f125a139c3a684430ef2157a496c4430e9a139c3bc86770cea1f643e6892d108e076437c8421125e12e2496c16309ce1d343bc878b0f5219d433c844313ba24b4711497188263aca496c489088619dc17989dd1b9212fc6308e9503aa19d433d845501522ecc4968825131a42ec4b88d991c1e3acc71480910212104c6134971882e06e436d897112be26244fa8e071b22042404688c493eb) (ReplayFast.packedGroup 6 0x2be435c8af0a96319d433b94af8d7e1b2457754ad9d7e18ec75954ab8f9a1f6c33b867b035e0e3418354a78cea19dc37987a3085a1be401781d9039a1654a538ead0c5e3abca54c55917ad529e31d947ca1cb209433a86770406382c703862d1c1a529ca4990e529521bcc3d194a10df237ec6fa802f036207640e6809d0b2a37f46fb855902ae36ec07e88c50626244c0ba54a9a94e209433a86791c1e52a46fe83d71c0e382c394847d1c06116c1898c2ea9531f3439087db023e0c9c2ca81cb03aa156418687a91863223c4574c2f8cea19dc61886b9185d529e7038e0b104a1ca433a867b006200cc2168425064e063c707847d1c0637f46fa868108b60c4c61754a590e65226a518e0b29123822a51d4a30c7a18ec75a54a39d5a18e475454738f9a1f6ca3954a18cea19ec0e9818ea49f1cfc1e5924ea93f13441e58e90a93b380c2958e08a93712a462b54998be214442d154978cea19e41eb5495805602ac0588a1aa92719dc33c855507f95246125828a82df21cc0b7548f88de108c1ea548d839a0c120b7c16f2917227c52554898c6e381a0b7c16f149551d67148db9058e39ba990c6750cee2bcc580905b8d6e2bea0b7c75902de0dbc166905b1c1651d475f884526423ad4215863d1d5951d670586750cf21ad4a3d947510923ad431e8ead290e36d42958e9708460f5aa43c11701c951d63e687c5109a51f4735935b044e36d4a29c2c71c494c8633a8677108e477ca3e505b8eb20dbc1b68893059a293c33a867720b618e431d8a49248a4c8442388451cd23aa41d1842b23be3952990c7290cea19e475c8eb3109210a4a4283d728a5491633a8677148e1adc522505b90a219b433a867720b62124422935b1bfa383c6cf94751bf60e5ca438b9d1016458c51593210a4a51ec9228a98a90f4d6c6cf86750cf21e3c703842907ae14bc7015475844e5184a3d505b86a638243158e090f9a19dc3e294751c1e2134187948715322e741c0876920b5521e33a86770ec6416c1c08a970d6e2a5282dd05b110551ee33a867715062a0435b8a7ea8eb516407285291b3d514e116848526fd424621180ab08e21422291ca29129a0cca1d9c0e101860c220b7c36d06de2e3ca298873113e05ba166d45f076505be16683530cea19dca3a816f0a4609e45728ae315262b9c405876907021cd49d9912887671f343e2945528f6054c188d459109905be428866d0cea19dc5728ae314fa2a4c573880b0ed20a943f983810e6a44a45168a2b145228c48f589bb13fe253445f86850d0e1e443c983b3267a0cc41d3840d037605bc04e80c103d60c4484845238cea0504a3e8ae310a219b433b8ae514fa2a4c57387f110161da415283810e6a44a45168a2b23d627fc2918684a90b39bc1d18e5ca90719d433c9481884a0f5aa3fce150d02398aa3ece0b1cd60e8c72c547ba8aa487aa3ccae50d6e2b9a166c353061e211c42494751d722a4c1c082cca8eb51dca3a8ae6a8ef19d457154758cee1adc57242cd8cea19dc5728ae314fa2b9c8b182a50fe61cd45168a2b23d62504342852b05994df6055937ca8e3047c01a81d528e151ce0798308a8e3074411f546f81561402a36c7cd0fb619dc33d802f023e51ae0d78308a8d3189c39087290fb21f6c25e9239071e035403e913ca8cf2dcc3018b62a8cb07440c754638fe61a041654d0190ee336c68054619bfa37d41638d9e9bab3a9475b853f1ba9517ea2a90baa8bb0314a2dc0472279516633a867728af00c401786f6a8ab00ac05680a71435514e5c98893171d5146022806aa89f02c4283544d8ffa21d2a25c763100a44a2978c80125e151262098631091a0f944ae84daa88f1c5c38f8272a88b0baca1d94438eaa4262a20c3b707ad50fe22684bea87b240c47280d8a87705840c55439815201a2358c1c903ae1ac22b1c5110ac550de15a8821060d50d608a80e0a8671a5c0e99098a86313442658bf0a85f1d6c12153b98fca4ee2421c0a90162120241dc83b10861f7a970c0af25c150b60538482a857111c2ed85bea29f1f748a754298e6207f40ff8702a84f02b490f54258886139c95753ada75a281aa11c4470b7546962e5857d234950865038832a83f0e7c419541d902e0c1aa0dd29710f916a63ee85a90b6e414c1a8541990c2443c8dd50a3a14649029fcc81927f1505e40485cb0af25056430927b105d504e1c48350a8232074846540f8d3a20bc1ee85730acd4d860df9360a81b1864448540ba7ca1e42a04cf751f1e0e5c7bf4a0b8eca19c435f8a0aa80f1e0c8265405943e26ec3c8514f8b86114c8a754038a26159aa00c17d27854ffe1fb881f0acd4ff640b908ca7f71b2441753f9871224ca86ec67721b949fe93f8548a11b217484653f78c1604ba9fac1af06094fce22684b8a7771d04189817327754fc635b876122854fbe30591e0a7db4edc41753eb905e26f434e53e9a2521c341984521928226d44ff82cd0a4220ca9f3c83127cb26d44f953e3850a084a8ffc31323fd450e39d9142a7c320b429853dfa0ee44a29eed1eb135d4f6e3b1838112594f66370884ca7af0f1423153d58b9646ec9e9c9b11442219a9e8c61b09fd47ce8f983a4a79f216440e88d6a79b0a141d253cb8ec61ce42688790a793078419853c78d6a09e43c953a58ec6201436493a5225146162729184a767)))) (q (q (ReplayFast.packedGroup 6 0x39740da8e44a9d7070c0dc8e2aa9d34c84a73ce5d29cb0e847415493883e524aa71c3a11b4953869908eb284ff1f3439087290fb21f6c25f809f008a44f403585e10bbe09faa67d3671c1238343188e06a6cf4d9c75486331d5d4d9e31e86351d6d442e6d9863d1b6109fe457856f11220bd45e2416f8e421ca439586750cee19e43ac836f02de18a413f910b26ce047c43988491146193433194c3274a535419381b103aa072ca389487299e0fec25f83d7008a11f403554cfa9b21ca439084b929b6533c9908e0f1d6639740808099080e537e4648907028d537647980eaa9b719dc6dc8db11b4a368c3c78daf19ef123434d8cf6a9b34c8476054d78f4a49daa6ac02b00520c9aa64c24b1b314d9e13f816f06de1f343ec86770cf221cc45088a3298652bc9b393a507fa0fec30894c90ad54e960188033064d4d9e1b7827f10e605bc45088a3298652bc44b87cd0fb24e942f793670ada532607394c8a9a74c847075367a98652bc18786750cee5324a67853f159e2b2c5648ad3100e4d9c8ca54d19d5a1e3c72c54cfa6423a9aa64d4c326423afc6eb90ad29914e961b7827f221621cc0b788a11146530ca57889706da1f343ec866b0ace13149d24d198cea19dc6888d1b0d9234629d2c67526423b04753853b159e2b245478ad3159a0e0439a93a4a64319d433b9320a95f19d433b93211d71442e13f836f0eb2046ca2a814884ff05bc13f8667295e09fc0b7836f10e62284451910aa99b166c6e9510b8cee19d437994cd22163ae2a66d4b30cee19d4379910b29973afca64c5291b7152ce08a80e4a95f09fc0b786750cee1d6443988a11146195433486671cd61bcc7348e6f295e149c73154af9cce39a473687cd0e421ca43ec86750cf20f641eb90e10906399425c8567045a123429d8e470f1e3352a24c53b289109fe0b788a304fe05bc33a867711421bcc7379321a64252bca5954bb98b6315462fc6b718bd09fe1b7827f02de2284451910aa50b0314071510ba9764c82544c68118a909fe13f8e0f020e05bc314836f0eb2228c44b8a8922164a141169484a50b1cac101823f1af2024ca2f8df301ba031499d913d048e00dc026805b250a3662a2fc0930076016c468c8d1028d442e33a8c0f8cf60bac0c7802f22162f5a544ce0f0cea19ec5359475031e073ca424a6b8cea19dc5418a8114fe2a241d183990ec2458c1d9c735276509fe0b786750cee228445186f282df19d433b816f104a303ca65814d1c1e09fc37c842d084e382470188730a4e382a13fcc0f29960dbca2f814d1c1e1f343ed802f039a0ecc607836f02de29aca2f94cb029a383ca508df5039a37dc0ab81d71bf637f40de88250cee19d437994c90406367ca3081032736242c4868397122e1e8444a81991c0e313c13f8d53080e230aa65d45f181e29ac0b7836f0eb2532c6fe9455243e054c734811510e6369c2948e6aa99719d433b94c90d720c4c62354c986263122a2fcc0f14d605bc412836f0eb2517ca6194771c1d53162119496a98719d433b81d90df200c419354658cea19eca324c0f82de29aca3b8c0ea5cb2b9435c8ae2981f303c9728a6b02de0dbc3ac94c3298a39bca63c31314f9531641281d513ba0c9c6dc8031023e3ae4a4b852b1d39530e39586750cf608fca329484981f4b94535816f06da0dbc11694771cba0e6c7468c0f112a0e34573828114d134fea618d390d9234faa61c6b90d7e34eaa3bd4c30d7251daa61c67715c924f6853893ca5cb05bc41286770cea1bcc44a816f0d6a29ac1b6836f181f19d433b8ae515c629f45768a93100e1f941c08313184e458a57bc00d00d529ae0b788250cea19dc5358af70852303c97286f8a98312941fd54bf95021ae453f54bd8d02380aa5dc31328f552e635c8a44a95b0e8c72d54a58cea43961758bd6985f03ec0754c0f90e60dbc33a867b14d62bdc214816f104a165c017818f053a14e408f811326b619e41eb8c0f0eb243946178e631b4e14bc73550e59b723a742978ebe985f19e433a83d70e5230bc242822d21ca529ca52947ca94f0e8c72754a58a5e52561d18da4a1cb380c6cf852f1c1530be33c867507ae525439585090a021e9c244823f00d6011c0228c2f1c0637d4a30868114fd30be3ec87290b8243941898c2f0b9a29ea872ce591bde374c6ca809903412bde6078a6b02de20941b78af7006200cc2158423064e039443994a5295a20b4a534af794d605bc41286750cee19e41eb857d1d2652d42be836f0cea19ec75c8af721ca063c3d38eb91c421a0439586750eb208fc4398eb50b8e14bc56b8db328ba4642872c36f005e03946d9887321c952b643994aca96f19d433b94b58f421bcaa58c11115fd52b675f86391c1d529e6fe86391cd5303e3ac836f14d652540b786750cf2487c0a98031022a21cc1eb857d29492bfe3e687d90cee19e42b6856b09420fea535c16f104a0dbc33a86770eb229aca2f9455243e054c018802f022a1be443986750cf20f5c57f8c0f294b3a4c6d990e58a5e3ad2607c82d1cd618dc7334aff9d7e3acc31b8eb894d752940b7882506da0dbc1a987210cea19dc3ac887321ca529ca568af7112a1ea4148827914d62bfc5408a9714da0e043b8831303ca303c1d24af7a96252ca535c6b9100e29fc57b8a9514d61da41c0912920f227eaa59c6750cee) (q (ReplayFast.packedGroup 6 0x4dae08b811f29392cd60cb87590f8a05bc3958875296209fc44a88a30f9a1c843ed86770cf6080c9b595010f5207541148297052245645548143028a2cd415f8327023e0444a67830d2a220d3c1c755119c9616b40aa8624966b545c3e287db2a220e5459a94bf05d20c6c17d54bf8cea19dca5f8a84aa2f19d433c9502966b5454a898b34aa2b06fc0dc8e10966b2cd471b8e110d02326664c817a966b22dc46288ed122630946ed8e1905ea2cd46de5513882a104474855119c2e39dc71881bf082a47460ab91d0aa031cac3d38475047a519416d82bf015601ac0228e4b1552050c0a295011b5239246f18d8b038602e406c88e311d2236ca8888c8aa0302ac72583a11b4a377c0808aa9015601ac02280b901b2238c47488e511b605141d095011b0e54464c68403091251ba9b5c7590e5605bc3e28875296209fc9b587a729cd4dae0b78e83032e1d643e2872b10ea52c413f889511461c8433b867b04061ea40ea822922b238a472281b302ae4daaa87c11705f54dae759809b061e19d433b8a6528e218d408f8ec1064e524c15f8ea702ea101c4868143118529965748ae515c62bb41ca936a832f1d643e2816f0e5621d4a58827f0406090c12081d128ca0b6c3d38291057e29940cb537388ba47da532c67b0eb205bc395824303a219dc3e28875296209fc1208291035e51943d382db112a228c18786750cf2080c1e2950b08aa0f5c20184252a1a2994554910b02025424a87863d1ae24dcc71d550f9c7a4dcc6b9550d9c1e357c6cf8e071bee382404b806303720414685550b8cea19e41ec55098126026c6b855018cea19dca808af315de1b1c4645501aa022bec35e88c8aa031b444614aa9a8ee2ba2532c6751d0651c45748ae315da0e542af41978cf619dc0d78729090253dca808db91af23a747598e450202024c22e840d23ee2aa40cb8a64aa0354046d88e911ae238ec080841101265422a80c09b082a54046d68d6d1c6e0404a84c1b92a0f231c46188d31cf3239473c55018cea2914a8083cb1559540633b86b907962aa2a7bc6750cee383c6af8e071c06117455694e195521ae455354b1823619840a980ad014e090213fc7590f8a05bc43a87cd0e561f6c33a867904fe538411e824303aa02a414f9501022e540ca5885e108ea22bc06f838d018a030c186825f2a0e4c84a7b8e82aa0f1c8439484bd0fb61cac1a486751bfe383c7028df51c0637646c08e011c0e1a04195848f18ed52c63ac87c502de21d439594e1048609fc11e81d52a02045c05494b0aa0b003406f550388f20f62a80c7db0cea19e43e282e9274a0c9c08f811129fe11e41ea54ff8f9a1f642b6867529fe36bc6dc8d9b1b5a36cc6d0853f0d02346468a86bf1a2553fe9908e9d29eb14ac75c54e184fe1d643e2816f10ea1c8439481d129c21974a7a8475015613fc03580450986179430d88aea9fb023446388df00e953d6395824129a602c4457829f26423a0c1ca838d1d195386a3282db057e07440b7820329ea08a4a6994e101364c846dc8e831af204041ca8e8d05ea375c05b80d911d2235402d80391b3253ee05194f984c20a7aa7bc6770cf6455c1ca8e8ca9eb519416d81d104fe1d643e2816f10ea1f6439587db048253cc17982f929e20d2404f8045178b01ac89e85df178953ce33b94e91c1e381c7028df71bf61a6c3c78b9c99ef1c8439484b90cee383c7038e051bee38346fd878f19ed53c639086770cf606bc179930ea9b74c846f954af8e421ca425c94db1b6d5276a4e8d9e84ff1d643e2816f10ea1cac71f827f295e08f4a76c2db28c952be3ac816f0f8a21d471f827f022e1cac0ea832705b6090ca2e80a9006a0a7ca5785e129632bdc06f54af8836107c3ed872b069e19d4457838d295e37fc7078e011c0637646fa868106562d12a57d4f3148551c6759863d1d7138fe39586770cf2197420e83fd26fa090c12081d1016251c4a58803484ff1d640b787210e5619dc33d867904fe0fec0198e3f048252bc0d782f318ae4c3aa57c75902de38fc33b867904fe0fec20f840308021f1443a87cd0fb252bc17a856b0c8e30c2a57d4eb0f9a1f6c1868565299e52bc6ff8e0129b30e4c6fd54afa9c2026ca5793211b7152be08094dea8bf24140a35239808a020a71fc7d90cee19e413f83fb083e1f14019802d08021d640b788750f9a1c84394872b0fb6080c42b829f274a0ba41148e3f28be536491c8081009a52ba91cc277070e0bd42b592392469517e12f82f9246a15ac2d686470bc909fe3ac87c502de21d439087290e561f6c33a86770cf619e4101827f21ce06bc179834929a653b412f84bf0c8e524c45794f30c3a48e41fe945f274a2ecc17454ed8eb21cac0b790e70cf619dc17981af0f8a21d43e6872104824c3c02284b300f6224403585e1115d09fe3ac87c502de21d439087290e561f6c101827f03aa5364a7686470bc2177432c84bf01460a7c03e826100d60d2409c94afa9a6517ea578109264235e4a2f8df2a9db09e418786750cee4c845748ae515c62b9c403876124ea1cd49f28792a9b3534ca7094f30c6a524ca6c427f8eb21f140b788750e56080c120827f0966524ca7894eca9e7538431e94aea9e3538420a84131d7153b6a7594ed29d238246cf8e071bf637dc6c08105013a53be3c79490a9db53a470754eba9d6) (ReplayFast.packedGroup 6 0xd3c33c867522c20f5c54494910fb61f1417186751cbe39bca3f94bf06aa2a52554cc9922c22a2436e81970eb21f140b7872b0fb6090c12084d905ca5244a5d88a326c62aa2a5dc75902de1cac1208c991512065c99094911cdd32660b7872b0eb23264a5d8243039e0902a5dc75902de3264017802b0cf219d43e2887522c20f5c54486dd0e42011c725945d227a178423a80cb0b2e52ec0e787a929d152ee39587cd0fb219dc33c823d052a22bca7f83fd07f618742b54c998cea1d643e2816f032e1cac3ed867b28aa326401480a929a532663ac816f032e515433c86750f8a21d48b083d715121b7401a94f10452392ca2e8475193252eca8994f7873e39baa78c75902de065ca2a86750f8a2a2436e872b0fb619ec121818f05ca0464a788e6f155253ce4519320a9e30e7c7418e7b264220b445187a715da2ba28b0ca890dba065c3ac87c502de21d439587db0cea19ec01680310066100c8b094551932534e121818f05f60b92554ce6f1cd24c8455487a70c7a399a64cc7db0f8a08a4a2e82e3297632641cf8e6f1c2a0b24a5f54bb8fb61f141718e831cbe33dca5f4c99840608a4725945d1b4211e423a8db91b4e36c46d681bd05861a04083809b1931515639587db0cea19ec3e28241047a5174a2a51618fb61cac0b7834f15121b740cb91612922397c7379321112a0a441ca838f1cc152463ed872b02de0d3c54486dd29224c8444a829107320e7c1c78e70a9230e7c7415469812643f28b0c16f0dba065c5024a898dba065c0b786750cee1bcc3d18a05940a397c1d08e46940b0e7c1d18e488dbb19d433b8a050dba45840cb87590f8a05bc54488750cb21b7439587db140a4d8c17284d9048602a490f9461297e383a26cc6750cf613629b1c1190b2d281633c86750eb21f140b78875151252040cb872b0fb619ec0168031006628149b18241047a01ac0c7800d271b037c1725363885210b401986590cea19ec8b88e0f26c62ecca7b53639bfe37f43ed87c505c637d416194be940b2a24214841f085a100c01986790cea1d643e2816f10ea520432c81970e521f6c33d845509024d8c172818f22e2380c70294611bea0ec47078203140a1a040bd938d07994d8e33c86750eb21f140b788751512520439484290902196414e841f085a00cc0cb87210fb619ec9ad91cb05c62ecc3d487cd0fb215c43ed8c31060d350604e808f1b212a260cb87590f8a05bc43a87cd0fb219d433b867b0cf2080c544936307ae00b401880330806108c213841b28d2455c1ec84550bc211e40a98dfd1c12383c6fb8e052a1a20b434d91cb1a8215b42ba8d1aa8d319e433a8a8907b219e433a87590f8a05bc43a8a8907ae00cc0cb87cd0e561f6c33d84790486063c96dd2db05c95156172818ea6c71cac33a86792a06090296dd1cb060d347e33a86771a3e4d8c68a51cb821a472a62fcbc5022a44141204a89832e1d643e2816f10ea1b7454493831c12380c3ed87c518be0b9496d866128a302b49b5c11502a54b6e33b86750de6534a62fc6750cf6317c9c18dfd1bfe0b141618d9f1bea29940c74c5f98be19849b5945525b54dae62f8661115e52cc39586750cf6063c12180a902a6043ca55936a98bf19dc33a86f31bfa317c707536b8cee19d4379945118be383c330936a98bf19d433b882d2975316e62f8c5aa8a314ac6d34a898dba065c0b786770cf6228c3d182950f4e0a5c14881af15124dae0a98fad821e2f5a67bccf71b520b0c6d04cf7858a0b1c70b4a898cf619d46fe8e091c06383c7038fad021607144168a891766063c6af82bf012e23244a38318951337fc6fe87db0cea1f146fa82e305862a2236ec1970eb21f140b788750e56090436e827f178b198408a80a702a52996017818301c91b763ac872b02de08f412081970f8a21d439087290fb619d433b867b0cf20b940c782eb294200cc015802f14ca2cd45e283fb0dba191c2f09451097d2f165e286470cc233da5e2c15329e52cd632e937c94cb228c36ec15304ff37f46ff839d1bf5065e3ac87c502de21d439586750cee080ca588197217e076437986f90f161e8c0168403085a4e94120823d05b61b7413f8e071bf638246cf8df7013a04140da828b048e092c9b78d8084ff1b740cb86770cea076437c8427085a1f143ac816f0de64e9439587a3047a0b6c1208421080600b444a88a30f1642fc43a94b1061e1f343ed820314ca0c3413f94cf22162cd42ef8065227a03cc3114b35820201ac0228b351d5214ac7484a658fb20c3c3e6872b0fb60bd42b68a652a220d3ca344b35813618f471e8e551b2606d4a484aed9cee18f473d4a658e421ca433a8677299e12e45328aed28ce3a0236ec7d9032e19dc33a81d90df21f143ac816f0de64e9439587a3047a0b6c120802d10ea1f6c17c94f105e601141a48bc484ff19d433b8a651c920e6c73841978eb21cac0b787c510ea52c439086750cee19ec13f81970dba45648738bb329e21ea40528045122b11d403546dd8eb21cac0b787c510ea52c459a819704fe1c846fb86dd0f4e11d40558dfb00d601146c08271049628d236ec7590e5605bc3e2887529622cd470781b9032e09fc451878b0e42080c3d48e0703aa08a414b84151bea545c0ab8e030d0205dc4858915122e263c0ce86dd0d36381433a936b006a107c704857d15c5))) (q (ReplayFast.packedGroup 6 0x51ce48f819ca68b03fc20b9344a6cb03ec05e8ce501d115862b080cf01e9474e2589228a1cf046406f50ab805a42aa858c1af001e01fa5dbc1b302ae05e236ec1d903a21a4216ec0b121610b6e01f8072832f0b74a43416f949e28e41c28a3480c31d6433d86770fb61cac3e6816f26ca003436e8bb7032e030c53582db00c209045448308a16739841cc8e7080c3065c3ac816f26ca003436e8bb70e5629ac16d94a900c129ae11e90b30485065e3ac816f26ca003436e8bb7032e1f143ed8a6b10920b925dbc72b0cea19ec655806b005602a40c7823c94d71d640b7819714d64d9436e800d0eb21f140b78197113e1f3439586750cee01ac016802b01521bdca4f823c94d7497c65546dda6ca01843ac87c502de065c449889f114221d4a5886dd14d6211c42483b3176d38fe29f8dd698430e6c1ca8e48976f1cac3ed87c504860ba423c847529c619d433b94e928f2442c6108aec94d7032c39587cd0fb619dc33d87c505ca32ac23c847514d608f45448bb7108a331c3ed87c505ca38fc53e4bb7998e1f6c3e282e50406474ca3d94f69513439c8ab830694d71f6c3e282e529491b7605a800d0f9a1f6439587db0cea19ec3e280d514d6090411e847915120ecc36e818f294200cc017884d28e6163a535c4550e56080c5358847109204440ea9161176e11d423780b1048632ac01a8a89057e100ca7394f51b4635640dc809323ed53d68b080d911d22354a7a950d8126018aa7acd6d0a5635ca5dbca6b1092211c3ed86750cee1f141018bb7057e0ba411494f522c2534c88580d911d22354a348c4f9ae218f46b94bb79092211c3ed872b069e32ac17a847900ce2edc627947b28e129ae3ed87c505ca32ac23c806708ea2edca3d8a7d14d639bc4228e3ea9631d643e2816f10ea01840cb889f0e561ca43ed86750cf25434a89884929024d6c08c82e3030652c423a84290482210c01a54b18fb61f149ad82e30e5252c2730c39f072a3982a89c7cd0f8a2134a88c31d290d3a26744863d1d0d543639487db0cea19dc3e2884728b2039417181830dee10ac21394b1890252a61148a04a6cb1d643e2816f032e227c3e69365296252a406f94592a1952a63ac816f032e4d9492f94a9195553d6a3c94e79be6539c6dc54b18e56090ca54c06522794d9633a867907b24d92a4fc3b310994d96030875902de065c449889f114252c49b2872b0fb619d433b87c5108e516406f82e5294208f466391df085629d45418a7d293e29fa9b2c7cd0e521f6433a867b0f8a4d94a8694f5057e5194655818f05d62134a2d8033005e170ca54858eaa1b038c06f82db02322132a7ad4f524be51eaa7fc04d227953d63ed87c51d3a36e4a738df328b632ac172884929e9539e08082030172036447488d528d2539c1148d78a6cb53fc9b2831d146d53fe15f80e329d249169228a48a9d32ed474153658fb61f141719364a9c751eca388a7ca8f351e457141a1811a0682a69cded0c7a37aa655c72b195552c63ac87c502de065c45085e510e94d96a3d8a6b1cdd313e60f8c4f070236aa71fcaed073e34967338cf78c7a39a25dbc2290fb21f6c6638847176e0be4a5f4cc799ee385472f82c91b4d2ede663822919ee080c8fc8bb71b7236b46d18da71b421a040ab81d5109205dc14f91611216243412389171186066c04d8daf1c7e36c25dbcd25166a10a45db82c926c9349667b91d3059238544248c2098bf02346c846dd8fb61f1415f82e5061e211c42486dd29d6458466394e318be393c6f38099017248ea663c403166a52ea62fd4e3074214ac72a42cd828a48ea030c7590f8a05bc0cb889f114221d439587db00c20b34a588c5f05c932be82c88809957090c26c824080c31d643e2816f0e5621d433a867900c2090c65595031c0532ae0308df5040605bc3ac872b032e227c11e8243015232ac7078caf063a37fca3d82c9290e367a657ce0f1bea1a046ff87db0cea1f146fe82e3058629fa655cdf51bfe19d433b867b108e477c42281d71bfa100c2158e09053e0b0c0de8e0702160e44700915704c237dc6c08d251849018603082291bf605bc6ff819707660e746fe4ca78f1e381a1d9c31d28c901860b78759032e1cac12084d9039e53fc18e87590e5605bc12082791abe37fc3e281971126227c3e687290fb21f6c33a867704060b946fe80611c12213435a91df0842109c2158e051c06381c24083b108ba025ca24950101ce14fc2b68ca9195e329c655876107664652030c89f114219d433c8845290204647078e0301be10440e280c51bb200eca7488d329a601847038455198d53a646394e907223802a7fc7db0f8a53fc1728dfd01fa54068e58dbaa9ff0b6c42494f19b3e041470454e98112022c14f82611b01534e22e809700c5332607c80b701d1331e214937e98a719dc62983cb1992315635b8cc698a71b2435c83cb1989314633a867718a2315435f8c52a97f035489e54bbaa263a742068eb2a3f354548fc8e28a9230b2461251d39d06385c6d48e731c6239dca8a951302021a040ab809b23a551fe3d186f2a2c304240808db295131f643ed86750f8a0bac89e82e505f2035236ece831c92397c6f18da91ce6070c04c9465020202e420882bf2475065e0b781970dba2a245024c99813e4dba554c82d172d2a263ed816f032e2aa4114872b1932) (q (ReplayFast.packedGroup 6 0x466642e9198a0cf214483355958e5a5882aa8c41b2b29515607e9550a7ab1c64a2a53bb8be64f52505c80f14151fce3f993ba9b9319d46e441638212058a919c85d246558661aa9618abef105cafb55f1881257c2960c7ed2581572e39b95caab8f1cdcae3521386ae484aa98c85d2a61339605e8ce4aae306e4ab84607807e181aab2c0bd2ac9589607d8146a3af07648eb47cb8e121f2a938c5f124e146c63f891b094371c6450d56058812581210cc103043156c623a95b0aa330244a8c405f812a017aa8dc0912a35544e2089512a61b19d49864e9b81fe3a6aad4c4512b5152460d99490a1670c3c8594e238116388a0cdc1b903354e6e0de939a9427173c5095275900e49d21dac6730769583e054960ea48712a492155e188565782a9cc10d2a715476325951caa4f1994a934c25836630929dcc735277132ae38c8caaa8db044ca364f5f863a3d7a9a9c82126a52ece0e78bb293eb02444fa492f813a24ba5e5c737179528064058a0099df03e467749f7901627da8abc1c922ad273e1dd89ce939b07544e654e7808a539ab11c11505f5510620d9440a473027c91c4933903224ca966c80125994a4620d9290a20f106c88350678ce2419c8b156219cfa015409f561f86aa0a04b0c520386c60a04901904eac3b0e2483f55df8566577a8ffc7e923fd586e40489feac330dfc8f994b0a6230a44988561792a6288c4325615a14e0cc2b09c2e723960c22397c6ff0e0e1cbab08c42d0b2d470e0ea91c2ac1f073c11482a08dfb10ac3d281d70df9065e08b8196ab130f4cac483d6ac1b104c04e88b6ac1702ac03756098eae21d20cbc1972a5d581e3c3927cac0b14ec24683e4ac0700cc016829eac0303fc46352f783164bdc0c6417783721a040ab8176abff1fe434846a7839a1a9c41b86f8abfb02942549256abf71c7425f55f98f0e12f2afbc1c52beb042c46355f38e9e1ea2af8c53b0c62160aaf7c0a92b4957b6051927ca0d7022c01c84910c6a546c83584daabd7476cac555e9815611d472555e787720f4aaf2c0ab00692b7eacd8ad50baa2b7a16ec1d705b9578e02a80530e6557863d290eeabbf0ac400c55dd8952029428055db8ef2110c3a68732abb31c0c0988018abaf1d0c21b85d108c54aee42e92baabab0d8c189920f24f649d2ae9c2b1056645a2ae8c0a324794b062ec92c0ab9f10cc23155cd8afa175441987b50a61572e14292ab2b9344cc3ca55c785021e4aae2c6790cee1f643e685672b8710741fd55c196fe2dbc2fe8b8889bf04540a44275931a02f426f426d84ea1c9c13655bf8ece0952adec7830f0a1df45ff55bb8dc23bb2adccb632b6f184c30a8b5ea89b1d44a2655b59462220aad9c5bf0b82144c31355b190b611dc02391910091567eacf847c8ac3043c2b080f50a3616ea964d2c9090556be50f91eb0d111586087856126561702ad6c5130c3216eaad5c11501be0bec06485c0ab53004400a8519026a1702ad3c0a72b4b011c034559b8b8e566aad1c80f0aee282aad0c1f500ad40fe2ec8aa49e133c24821848f207d567e3ad806908f5567682c913aab37173c5755599919226942c1559787a655341dc84b8ab2b4a441db90daab27342caa44d179a2e25d2ac8c59b15890fae040807f0912091c1f55551863255444a2558f87f254841fe4e7d81a639f2ac5c0392b1556363348152aae3093cab8558b81160172ac4c7530d21088e1118732ab0f00240bb558582ae0662ac1ceab00d5560608c84290069234604988d0aaff107c01a5519807e5462ab2c09b01f65592abed12d28bd234601d88d100b955ee4818146aaf3194c0a555778c52052aabac649029955ce135927c922b02ac48a55718d36067aab7c84110724e62ab6c41f023a1554327858eaad700ec04b8d0b2a95554eaa980d88f3f1e7c37e55698cb604742cb4245904a0c6211dc23b0e3e0912ab3c53901d55596aa888b6aac713041f4556189120202aafc3e912c623dc075555d801a01a2a1ed43d028d556e2d685e6aab3109c1eb555788420ff2a21c18b2886063aaaac47900d5554e471955191da03a2aa7c0a700d54c36156930caa9b0edc20d83d2937310942c7460781221244316859b00ea26e4303554b812e117402e554980760172aa3c81b0c3a538a672c0fb19ca03aaaa2c1d90069550e01c9541811601d2a9fc41f07f154f6022809f00d554ee1d8854307c954e606180f4aa6f074c8655535808e430aa99c0c521cd54c63fd82af21e143d687a80deaa5f43fc06f552d880e123426d4e79a3b639e2a95c46100b954a6014802d0b2d549e21480af0a0143d687a90fea19b10ac32e90ccaa4b1bd40f7933aaa47076437c55218efe1aba86bc2d721ad436616b90d8809301240258732aa3f1564a7a551d8852044c2ac858eaa37124403a543b838e50eaa8cc48f00e9545654a8a7f06ba2bd2a89c3b10d360f9aa7bc22f053553d6089932aa9d328f45208601149d539e04f8068893f127c2558732971b10a45c654e38f0622429b7c4bb088612e49b8878726dd52c61aa837f13f552a63f18862a4270e040f0887e9d630dbc7584cb587760f62658d213196a175465852138b9e32d225ad2130b9e17645514265895e12d4399425b84b60994399421981720b1c06c405f8416017a108c2110e0e0862a52c6490295527e089855901e9) (ReplayFast.packedGroup 6 0x1cdc2e78861142e45d450f89bb0a1e5a742d385a3087a17bc40e96c717e20e245454bf192665b245f89709193d5a8e15a96a2ae131afcae357078712207449996c9178e327c35f9142a09b20743f687370b9e218450b9175143e26ec4ea85ef161a5c1c82689332d921d7cae5914309921afc63c5707903a287c4dd837d111a2c6cae392ef0d7e2d1ab82c8cd25dd5c0e5d48bc3177a0a043b393250f2a13245dd53cd86ca4f32b80c38920fd3206309893298370c4c39b95c705021d9c90186bf0f2a0df426489332d9231e2466c37d12651b765ed8c1b18460a043b393250f2a132460c425790021d5436e41e382465ab415f87ed0e6e173c4308a1722ea28744ca8a1f137624c4287884f2c7e571c14087670d6a1afc3ca92f1192e31ac3be88190d5e275426984c9032a17bc63b8933264a0df4640825104ae20242bb87110082078c03a89350a66237c05d88ccadff105497456d78ce25b5ab7ec5ef13a95bee87f80e2ac770adcb1d56f983f607dc00c56f78992573ab7ace7d02695a563f887392d2a445ab79c45308a2577c00c817d05c54c4e3fd9312ade30e647bc56ef86fe079419a56ed927218223dfc53113321efab75c16b23fd5ba628987deadcf182ca0156d98fce5b624a1c1e106aa084c4a191feaca7594c8a156838fce5a0a979c50d25e55b963c3844d0e655b8e1e593b8adc30f5c23d56df835a0c12b6ec821035a0c22b6dc3c501ae14d2b6cc80921114ef604d8ce4a0df1a4434b81d72a9a053c83749d18e7605cc36493bd0d0e1edc4e853bfa77e1e4236ec2ad259a4bc4b5e92670dba208483751f386ae47cc9e44fe386fe3f8a977c767126226ec4f092ef22855b5e40789feadab24c44dd82510f264bbe0ca92eea91b0ab4400818929195b4e0ca830f060922e648988b8ada31ad49785631856258c2b67c77d10321abab66c5770a6514863f38520ad9710941e9569d8b9a5a72b64c61529c558c60f89630ad7f1c743988242ad53110cb5456938cea1d5496696932d7d5b1e3c2838d20995b1625f84310e29116622c8794ad87004400a8134ad7b4b34978930d07765af2b60c1390eb6176c22391e109ee034c0fa8134ad7f4b3497896bd884e0f4ab5dc44309055ae63b39142827f39f409f4b1996920d5c58c4c39900230e2b5bc76705025ad61e59696a1a71d3486953dd8b9a4f7212ac7732382124412a56b3805e00a414c56b183aa0a62b50d6a1149d5abe5d2828116595ab60f982af06d20d3a95ac369256945f63b2917cad571afc3c956a989ca12fab53d429229e0d3a6a8c7830add35266a88d490d723532b52c6c91a9d5a8e1c483510e4e15bab50c89714995a7e4dd8794a7bb1fc41e593dd2d3b143cb4e53bd8e6a4ef2b4ec4370b4d5a6e024806aad3329ac0238242ad2f1cd436493b92d2b4efc3c953dda7ba1a22b49c3b90e655a46054806ead1f1c5c392847ca13f427c1a7568d87720f62b45d33905355a263b38792879f0f3c28e4591870e16429ebd3d72131592eb25965f07a545260089148ac271cec0ef89e1042606540b59612ad0f009c4bb84daad0b00c40a45683901215dc419568184261ad40b58690acff0464070567d87ea0062b3dc1cb035d59e639285c2acef02acad25675839e593ab39c6550b754fc639a86b727e24efc9915671815a05229c9c1ad272559be0eb82a0a66320849984fdb9fb60e5c1cc8f7689ef13dc2dd566d80aa011c241566b9cfa04da1e0c3c10fbd3f6e7ed839b1f0159a628785a6accf0904a9e930ea867472c87b4d35aa9a426421094329a4702c415043c18782147267fcd3519fe17f469156658fba0d0c2e0517f90ba0d443ef8e7d026645fab31c26f232609dab30c2bb2c4e0d42a19d4330df64262b2fd64b0066109cb2f515ba2b606bab2fc18b0d2141fe83f87272099597640387610d7e1a7c4de8830acb71ad48a156598e760852b2bc2b5100252340c382d5142a0c12b2ac755044e1a4434b842721dd52363488697084e41bc939948caca74f94417565184ee593e05182a0ab471f9cad1564da852453c1a8564b8d2e50cc0c55649856a4ce428981330a3246dc0d38018ac8f1d343bc8443243a12e4a7394410901427eb13909eac13011c036538d8bc2582284fc2af271a031484f833d05c94e3615793c3031a00bc0e8938ca56707c49595645835a0fe41868305002a46d2b21c1ad10423bb418286b5061e20c29e3c78104de4f1c357564185024ecab1fc6c92b8d58f6223874d233158ee0fb81a702d14a069078a17214e41643f5873d25020cd43db870d225158e639e87eb0d0d255e22385be85671f7415991530b850f4640287e312b2255c45d905907a2218aae3c7672b8d58de28c84510b7558d63ad8484ac67111c897563182fa05a227bc7d90e6513c627b84f0984f4ecc402839d184d4e46b139390984f1b24613944aa7671d8c39a944b0d924ecab17c36104f648960ef9224a3431e0477681ad0d6a4682b0aca170e1a5852b16c1f320fd58ae0f7874f0e650fe60a78eed08420fe28c6c28123194fbe28993eeac530ad41a75627801e004c09b495b8ee20a044ad8882a7cf4f9c3c95297801e07c4535508186ce077c13e9081244a24ae4958a2289fb4a5c89444fb89f613f2b10d3ab23464c7a9e4c2a506b64f22005c00b11fe04aa97ec85d25f9))))) (q (q (q (ReplayFast.packedGroup 6 0x133cb1c8c7102b6249448545818fda14c429983c501ae4b34170816b2c72133eb638bea80131fb428787370b9e218450b8a1f13b626ec50e89b525120c5c18a8313132a11544cf884f0d921b4c41688290a6214cc05c8581265e1df440c86b50d5a0f7436986c908aa1cdc42784cf0f2a1c243b289351822152c07488f511de248c49d80090799133e997877d10321ad435683dd099e3044aa9854a8b03009c462896b0b020f320f6c677062e0c5418987ed0a1e1cdc2e78861142e287c4dd8a1d136a080c22a9175132a0a240f696d90a6a47042d084310e164db43c88be525622f8a29ac7ed0e6e173c4308a1d136a5b642878995143e26ec29a857f0a6214cc20687910eca19cc4db86088ce702e447345358b3e1fb439b85cf10c228744da96d90a1e265450f91eb142e213c45b8027119223144b588e912262a5c41596ed0eca31c40af8673079a1e3429a415f926a230405f815f124931c6427866f2c7224d40ad8174952f1fb439b85cf10c228744ca850f0a661e3605c80d883db1fb42e7850f0e6e213c36486d3105a1e3445b80270a6225ac1e68673000a002422081ed1181259618b831506261fb428787370b9e218450b8a1f13b626ec50e89b5251226548ba899f1262213cb1f95c705021d9c35a86d3105a20a43ca85330172125c3be88190d5a0f740f385ef0c2a184c8e0854518e1079e40c86b50efa1abc0ca87671266259c1be809103ce23142c0c6730012248c49a4497992e4bc461143abad421fb428787370b9e218450b8a1f13b626ec50e89b50c520aac944845522ea5a0c54b83ab106220d43d9857f0b02125c8e085a10e160ebc3c8828705125a1a24bc2032d421fb42e7873710c2288c45f8a1f1376285c427859f092e1d941d7879111820a1c020960d11f207b40038128892f17bc39b849712ca1e6224bc629050e0a24b7688b687571fb439b85cf10c228744da96830a1e285c50f89db13764a248ba83ab2382304430a861318e10eae36a86d30d6a1fb439b85cf10c228744da96830a1e285c50f89db13764a244ca8a23117e260431485ef0b3e304499787650efa206449986ad06fa0f7424b8795074a0eac2678363282614cca1ec58129bd504e05c81012879125e3b286d50da60a243c7849705b600fc46f88dd118e23ec2c08533017204a2997d6c717d9304635a96c718212a5eb5087ed0e6e173c4308a1d136a5a0c2878a17143e276c4dd862905564a2451188bf22ea24c4ae382810ece1ad43698795152e17bc9974a978b9e4704546ca8d152e4c94547532f92ca2fc62488b4712cf1df440c89330d5e0df4997496588aa18a449c809b075625861be8933152d0aae22a87ed0e6e173c4308a1722ea28744ca8a1f1376143c2d385a30e2610c4385870f088210f45f88315062e0aac414882b075e1e442988289081a5a1a155c5cf0a1e11543f6873710c2285c8ba85a70e261c2c3878441087a05742d19449086228744da899f132a287c4dd82ab2db20ebc3c8882f051215fc49c42ab8bde115428786c90da620b44b285310a660f344b0896d11da0f9c664854a82bb0c4c3f6873710c228744ca8a1f137624c450b884f2c7e571c14086d3105a20a43ca85310a6624d41e680bb1276259c155898702ba136c048825297e31fb422a94490bde1cdc4308a1d136a287c4dd9683104e25941d78791106a0a1c144857f0b025a1a4b2c6b50d922fc2413c7ed0e6e218450e89b52d0651244ca8a1f137624c450b884f2c7e571c14086d30daa1e543049413136e24d44b28827079a14c2a09c9390c1202444db8253123605740ce4f67a8263d9ab8bc281074a5c561a9961ca513213c33887610d7e201c34f97112b8e24d40ae8313062a02fc0cc891d05553d9e0f1875b04061154b5087ed0e6e173c4308a1722ea28744ca8a1f1376143c31485a70b4610c4385870f088210f42f7928906260c54a2497132c7e571c14086d3105a1e5429884c5078a0f3423e848112d224ec32c86611226261c0bd84db01363ddcb078f66a8931cdc4308a1d136a287c4dd89db0d7e201c34e83af0f2220bc1449448a51317bc22a87ed0e6e218451188bf143a26d44ca8a1f1376285c42796832e224a24b89963f2b8e1b4c4138531079a5bb44b05713ab7a15ba944d7112d0617bc0f98455106620c449a857f0d6a1b241518bf105021e54944809b12714a261d583ad06fa4a22b88c6bf100e20c2b87cbbd17864c945dd570797522fb446693cca09b17bc30a8613238231c249cc4db0c1224e44c24bf1ab7a21645f88c1126da19dc33a8c9698232f8c5f2932517d92fc6ade8bf1225e1f349834bf1ab7a44bc88f86771821078eb5087ed0e6e173c4308a1722ea166442f85eb03c65c1c826970f2e162fc2b87c5ef0c2a47045a5504d83c65c1c3f687370b9e218450b917513aa17bcb8796c720995c3e3f687370b9e218450b917513aa5c362f7970b82465a8ab83c59910be17ac3f687370b9e218450b9175143e26ec287969d0b4e168c385843d0bde217cb838bf1ad8e2ee41bb829b06ca2cbe1428fe883c72fc40f19413151620743f687370b9e218450b9175143e26ec4ea85ef2d8e2cbc60d8a34a827048c0f982b52825078e09187ed0e6e173c4308a1722ea287c8f581e32d5a2cec42c96e313aa17bc40e96c72e135af45f54bf18fda) (q (ReplayFast.packedGroup 6 0x287c50e89db137626d4414860f119a0e2495a8933166d23363f687610d7e201c34e95c7105e5b641ee857307124ad441596c717b920ae40d940290531cdc0f98673143e26ec4ed831307560e2495a87991856191c32a86150bb230d4267917c8f334ad44998c42875707cc39b87610d7e201c34f95c70f26065413c83ab0f0a0e2c13743ab97be0aae1c492b483c70024b5087ed0556078c1d587990c1e4fbc4148a1d136a5a0cb888bbd190623342d348298fda4aac52947998fda2efc95585a7143a0df44da96832e2231fc6408c8c8757078c42c87ed1522183c9f7942b075628744da96832e22320c3be96c08757183c8f0851b0f8e50ac2ed87ed0f1a0eac9f2968287571cdc8279637088e1d6c42c83ab0f324cbc3be91af09ed1e6639b904f0eb6216414087672c7e571c3ca86b5098a125c241877d1b922a523c6d3ef151d0eae3ad87610d7e59743c88195098a59b453996310031078e3f681e30c26183c3c683ab25562c423c6c60f0c26223c39b87ed2c5a0d4c43183ab943a26d43cc41e38e6e1fb40f183ab06fa24cc3848a1d136a5a0cb88878d27de2dda3c6c37d12662e12384c78d29510eae39b87ed0f1a218c50e8a23136a22fcb4197110755078e39b87ed03c60df449987090bb64fbc29a835310c628744da96832e222dda384c37d12661fb44138a1d136a5c445c241e383e61d6c39b88590fda078c2ed844727de14d427b83530efa1e144318a1d144626d445f96832e225c5c60241e38fda209c50e8a23136a22fcb4197110e124fe40f1482783e61cdc33945a7a556271c9e641e39812078c681453583e61d6c42c844723c213dc3ee888d06910aae00496a1055614d4323864d0ca21854309860f18fe319c63985770bb2132482045358e6e21643f685350c12287c50e8a2323d626ec4da88bf2d065c442d393cd06fa24cc6468c6d265e320c40e96e31836144c64b930d1845169e39b8bb903ce5b1cae386b52e0514d63f685a72e22258429a86ddad8e2c6a29ac5a72d0621643f682810ece480c29a8c65182e206cb5e8c6b0d925a5c41a8527075d14d690187670502091c3f685a72e225a0c39b85d92d6a21841d78a1f0d6a26ec36e92f115290aae39b82ab0c26183c3cc8a09117614d40f986728f335a0c5b842ab8e6e1fb4155815f143e287451189bb136a22fcb41971107560df44998b5506fa24cc39b88272d8e15bc5d7875f2b7a1324ae543ab8f1a0e9414083aa8f1b0d4cb80415f8fda21842ec815e85571cdc3f681f30ce6287451189b5117e5c443c687990e120df4155479987125b1c4998bf68f1b1fb439b81f30ce628744da9711143e26ec3cc837d12661e34413c37d12660a043b3879509922074b648b668f331cdc0f986730fda28744da8a23117e5c4438493f90f1b5b1c593470983e65c5a339d715295118263f68861255617645dc45a78e6e1fb450488bb0b4721842c0c5d9151514d63f68861255617645e443aba79a2c2c1c593071266206c5e842ab92662d520f1c81b260d057e9558a5482bb34240a3415b81f62422004d6a10e6e1fb431485cf0a1e218450f8a17125226ec8ba81e308aa00240ad82ab062a0c5c0ae815f0bde18548e085a107562eea0afc317062a0c4c3f685cf0a1e1cdc4308a1d144622fc50b9175136a287c4dd89db1252213c0f38365050a0eac2d39289265e24cc1be83a911a2596438687112b96450c04d86d31052057c45b43ab850a0d94389870b087a5964ae59143012e1b4cb4341e7ad8e2ea20aec317062a0c4c3f685cf0a1e1cdc4308a1d132a115450b9175143e26ec498884f2c7e571c140876702ba1ad436986bf105a20a43ca905f0b4e14c429985ef078a02e40f38c9725f2308a155c15b00125a843f687370b9e218451188bf142e45d450e89b52d065c4482682ab2d8e5c1a155d6a10b9e1fb439b8861142e45d40ad8a1d136a5a0c826800903c6091c14d96a10fda1cdc2e78861143e26ecae386b508aa0a0450e89b52e225a0c50b917510be0aac8e0970f06ca0ddc7f542ab8ece1cdc50f89bb05021e54ae386d30d6a24c4494862917e20a04b87893906ca077c04b965882b7078c22a96a10fda1cdc2e78861142e45d4287862902b60aac1d5970b0bde223c32386550c9a168438584cf075e20b481883991f51133e1cb83a31f250eae3f687370b9e218450b91750a1e169c2d1870b088210f42f794492e250aae3f685cf0a1e1cdc4308455142e45d40ae905f2e1a169a0f6c753213105763b3850f0b9e1c4c3878441087a05720add6a10fda1cdc2e78861142e45d450e89b50a1e5a0cb88815b03da048cb5185ef0c2a184c8e0933917f107b62d385a3087a17bcb89415bad421fb439b85cf10c228744da9683142e45d4314815b0bde18548e095b882b718a4b5084552e161d9c3f687370b9e218450b91750a1e169c2d187130e1e110421e88268013078cb5087ed0e6e173c4308a1722ea28744da8a1f1376276c28786291ece0aac94483ab0626259400485ef111e221c30a8613238231e45f18c19055a5912004c6290556259418b831506260c3c3f6850f0e6e173c4308a17143e276c4dd8a1d136a4a241018455144622fc8ba899523d62164427932f0efa24cc1be81ed00121e4c3cc870b0e12417c29a809b07520d4c5398581105624d415180bf24ce) (ReplayFast.packedGroup 6 0x5b1a4e5cc8919263244b7189cb22ea27542f796c72d6e2fa25edc6b527ad2f663f38995136a20d441986b50f6a475484c4bd58a1e46c25e8d3a524f12f365e685d30b9a32225e6cc690b8e319a5e4c50d2d992f0eb3181a722a12f060fc877b0522216c1c3933904de04cc09881a7227a4544b154bbf888e120a5dec82f0a4e1a125ddd11707964f825dcc82106092ebe36f8eec975b19c498b47318e6214c25d5c189270a5b6c61c4b3788861de43a684b9243a510459b84809753208c9194b3780ca019c03f4b118222462254bc04900d90026004889d149d15fe2bf943c952b070ca6f4a8f8e521f7a545c4172b31294e272866a93c307cc1bd42b385620aca4e3c77f0d5926deaef87de92d71c443dd833092cf1ad448e4961889a16fa49cc587102a2f6249ac5fd241524968e593ae835306a49e3491d902e1fec18e884c869b0d441a682af06f5239e0f18fdc879b1a041e648cd83f20d441a682bb057a454cb32482b8b9e4c22414c5cf2cd1209e3e393b08fa3105446347998b624ff2398c6b5078a4262387c8130d591c2608394de8dbb1f243e8884c8013002452746d38ea657fa004c00914911abe21987148c130b541ba415f8ee61c52004c00902bd1586246869c84ab263408396fe80135a843f6800906b21cdc4318a1d136a287c4dd825506fa0dfc2b086af0c1e182452046afad8e24cc53645a382d6084a2b0c7610b450956b5087ed00120d6439b8863142e45d412a888f0c8e193430785611481147e417851f27710956b638255146919ce35a8eec8c1317bc50b9175143a1fb442785cf0a1e4c248e085a1065a56dc387961a8b471afcb8883970f2515862f785cf238240c42bb95b684ab1fb41ac873710c6285c8538a1f137624c412a835903ca0a043b396ef26ee571c1288331007e1b5435f82a7055204ac0ce891d11fd14d6398823e892f06641e7c91d11e50eae3b096aa84ab1fb42e783590e6e218c50b9175214e288c45f8a1f137624c41d5876503ca0a0412a879487570d6414087672dde4ddcae383a9074a02344c686d30daa0c5c97440098012292218acaab27de2b320f3c5cf15b50026004815e83c75bc47f7415f9136292a004d6a10e6e1fb400481e3061e0c4c0af831503ce287ca5492ab06a62a44529860f23c21f3c3ee87c7079e4b6c53941e78e6e24a44ed89bb0756183c9f791e128561f1c3ee87cf0fb214d4b6381e7126622441828717032a125c5f68bc3050258fcae3836503be5a0464b41e7ad8e111c4dd89db10b21fb4446856103ce2f949558a1d136a5b6441586b50d922fb45f586af0d5a1d4c84c90e32aa115861be89bb126224a4b1f95c70d6a158435792ef21c644945e04561ab8e1afc1408bc318460d94b0945358c1e47843e787dd11361d6cb6383cf12660c140ca849717da308cb1f948d192d0f3e307942b10b22234b6043ab9376216460e82ad103a14d45f3963f2b8e0eac64586b50ac219d43a98801261a4264447861322120f3a29ac81d2d8e0e3430a861318e631fcb2295a319190eaeb1f95c72da2322a18ac15f06260c3c39b87ed062a0eac50f94a925561c241c8839f111e195432686130c1e3e442bb8bcc87570c3c189815f062a217c1d5860f27de47843e387dd0f9e146c983838920fe0c1c182893306f603d48e5802f05ce134e0b081ae875726ec4ed830f06260c5444d83ab0bde223c32a864d110e18543098939056a0c1c18280e7032a125c2699645175a0a6c60182850aee24d2269c7ed17aa340c955850d101215dc93f44978ec21afc403869e875726ec4148923137620a4123963f071224cc6218d2d103a5a8c83f87532cad0c5618a8a1f104d0c560f9875b0e6e21643f689db13760c5430785db088e14d427b835306d21df44318a1d136a233459b43159376276c0f9875b10b20eac1c492b50f32310c44582b50cee50dc3998351019659848a6415f862e0c54189873702be125c3048a1f0b46183c36e860f13761cdc14087672c7e571c3ca86d30d7e207426989332d9231b42648c7889a720744dd873705021d9c3ca893112520df444684d325de2c32269c2810e6e31b42698bc28b471cdc0af830f0626125c3048a1d136a287c4dd8c1d055a20742b0888f0caa193430a8613060a24e44b08925035a32322b0c81d177e26ec41496c7191a2f9c3be9704892f1cdc3f685610c1e125c50f85a2892f21648f58497103a5b1c5f08bdb2dc65c2224bc9bb12621cdc14087672c7e571c3ca86b50d7e131424b877d12ce01c4a1f867309922cea339cc1925e231da2b0c73710b21fb46338c1d0bb2207443096bd143e322c8f596e282bf1cdc339815f143e239c307856112cb5b1c51a482b8ec21afc403869d228620bcb6c83dd0ae620acb638baa8ac3239c30789bb061e0e2440e82b5060e15bcb51872512ca463ca7a85611271259632c86611271134e269836503be27844618213121a2eda473c9bb061e1cdc473888f0caa1934443888b0c2a184c49c82b5060e25840fc9339265600a437a925704e525865d68bf317f60a148be4939861e091c14095c7053620b449acfdb1fd924963b086bf22865b645e648e793761cdc41488e712470e2449996c71811239e4dd82810ece1e541c489331966132440e96c919bd20a63b086bf2b8e450cb638bac8ce70c4c39b81f30ce6))) (q (ReplayFast.packedGroup 6 0x4352534c77514d122e645c8bb6aaa7258c1f346af8e861abaaa8c44d0c1a170aaa7c8550ee2079438a53fb8fca4fea64ec4cb09a23272614c4d118514f1e42b93c6a9eb113c25f530f8f0e4c3aa63c5790c7d52360f7877b052209baa24c5f524a141c62fd9070a87b0fdc2b8541f8bf6132c31f4c018ee23002a06c1ef04e108aea9e82708437086c115873298031dbc60047bf8cde0f2c3df53f98bb22aaa9f4c7630ede2da29f0cb1f264a2c9a9ebd1cb0ad54f3639784fca78f1e1c5fb4d399a720f2c65c53c3a2364ada615c7e718554f0619891a310d14bbe3f383cb25dd4ee63ba917a8d6759f43594bc98fce2f229d8c73710c14e160ea90eca65f0abc17480c527854bae33792eb256d4c5e1f883c2a61b004c09a53058a26170c982812e835307dc0d4530baa7a08fa982c4470bd94be60f793c0a5df1b249f693b8a4d31f9c934469d8d7e1a72965c80513d54af63ff836b26054ac6af1813ca53f139cb2349c79042271a94dc0472a9d31e63ab8c7893ff144c9ae451fabc604d2160c6c90e6a20143f38a2d1456147c8f589b50d0e0b04418451f8d9219bc40288510fce28b451591eb136a147c4ff528980e209da93fcc970e4a56b293cc35f13da498a0afc43d02bd48ce3938240a4231f7415c84510b85480e50e89950a6547fe2c8939506f547d635c8a00a3ab4c9494d93fea3631d3c12046a18ed21a828c7c5ff16e5462e22395aca2f720242bb850d133e26d42a2929f2db130b61af8b1693f70d744fd495592aa30b28a9c5d92495452e30c96c685730adc15c51259d7656b2871d68d196a170a84fc35915d514de39f8536986f144c42d887310da4c0409749559896132461b460592aa181283fc81b0fbd41be42d881b0c3256b4097872908a65bd282fd213124d413655283cb15c527b68d189ec8f970c4c40287caa07f265450e924aa0630b4c3ef49a7934e22427f6c5130c32170a7eec80519213f6e81f8a4c9f27472c2b64f91a0f24b127b3c76f086624b2681c7ff11ad337e3c28c96995f186ca714c97903650324d3c777116114de18783cb0fce269c4ca9305222e05ac41682e101ae14da648c38318d532066408a5a991b452c4ea4bab8eaa2eaa645d44b24225b8a644c6df2649320e05390ba983f07bc3a782912ccd2f365e68c1e975b2eb45754c8186ca2baa63fc601238131e62ef887498ef1de427387a898e70f740a74c71995e281a4fec855129a27f2636c5ff254531ae3b8912898cf20848fa4c65838e06ba621c6750ffa423261ac7630e6e13f2615c6c92772149c4174c2395d64adc571494f90b61dec86a47cb86c22832388c78b115d14861c0880510a20c4c15283550e2214844a78a2b27d11c4638887ca93f7585c4fd4c1d97262e043008b6298371dec8bd4c198e8a0d9427e4c178ef658aa533c56b0faa1f6428b851514cd3046099813122792f6eaf196f487f35b1c30d83f897b321643c290d497a30dfc7f64bcd86aa29f25d6c36314f92cde2738b3693c327841a84345868a1cca4fec96b13f929a636f87a88b5315bc1c485a894cf5be439949f98e9a139cb5d49cb89ce110c24049a981ce26a24d7c3cb192126a618790f692f7132c3b2969e92cb02dc07c9552927f0024521413fabc604fa236c46d0481248e004882511622f344d7896515b6248c194857d0bca21644128aa314f6174c26889d30e720c4cb0f835515ae299c5e887fd0ea21e141b88bd917ee25ec2188bdb08c628241e2893f2dd61a5a491c5e50afa1f9c5488aa314f6174c26889d30e720c4c56b87fd0ea251345ec836d138627cc52c863f17ca2fb42f7892292cb29244e58a3b0afa171c3f384d1086e1ce44d489f90bde25924e5ca3b180a171c2be84d1135217bc2f887390fce28dc18996c7146a2f944f989f1136a26acb8888352d3a1ad409196a3151926be41288b113962e045528ae70b9a0ca42f28825135e30441b88a5b050a3fa48c594c7201126be3ac850f10aa1f9c4128a7d0626587c1aa82a514d25b1c1c681ef0bde27544d789ad23d625045d696e323fe2b94571816b27261ff483749cb95ce2a9456a88251162179460b8c1913960dc4a264c19904a22c415a881d07121f9c52d8a7d13a20c4c57186750ffa1d448468c190aee2b1c91985152cc2592a60cc5cd0fce2fb45ec8ae5135a5bf44994c179686302615a838917c30db495e4bcd949200245218a41179a179451d857d0b8e20944588eb10fce1ce42688437135227e42f796c705362f845854bcd904a22c42f28c091522209445885e518122f342be8eb1167613444d485ef2d8e0a6c5868be1850a3ffc5f08ff898130daca268c0898230d5c52d4c099d621ffc1b582af10ea1c7c84f4bd1a0562f448044c05899617cc8518bde93a30c4c4e84bfb8d922fea601c38b24d52fee39a8bf297bf171c5ef46ad8efa1ab25fbc75900c24c2a5f9c2812d112fc621283da93f32f949f289f897db1d8435f88072ca52fae3fe87510d2d2f961408be493a7174c2be87e72dc61b244e991eb0f6a283c41749f990aa0dfc0f282810ece1e544f889f9129a27a445e87b312d6507c3224be98626587a5f3c8e301b126a64d489d497cb1d9c3ca4be38bde16824e8c36113a12f6e3f38bd9106a25ec5ed49d38fce0f2c4e996e297c32e3421492ca97bf17cc8e04bdd8bde) (q (ReplayFast.packedGroup 6 0x2c9c5a387c326725c5c5aa42d9a5160d1c52085f5148617fc30085ef2e1a1ffc3e487c116da2df42c28ba10d72275c1be838107062d24596859105b243dc182819503460fb24ebc8050fc21f1c3e09298939315dc94943edae1a4a2c8fa89d7139249a445d83470bea290c2ff86010bde1ffc3f087c70f824a0c2b9973116da2d6c5be87872d5203c42b3807b07da00d22c2c7c70b0a13b49a94bbb8b9e143c95b8a1d132a288c45f8a1f12fa47ac39e83cb10d2575c5dd85310da259a2960c359070213f2949c3cb22a64a4c96052ff8d724faa941c6b92505309e3f087c7264a4ffc35a8573249d27ce39e88050ec61b2497f92b7241e27cc1c98c26a5ff1d8c4028a1f143a285c4dd89b520b21e4c4188397289547668ec9152a54b20142e793c322514a666a9916307ba28ac2b389b5253141de3bc84b88f8720043e287c3272a4a7a615cc2b0c86026404982149857027404b8214977b45d4952450597be1414b4b4b1b900a0d64b9d4acd8afa290a1a3c7ff068e2932550cc2b259515269f78a3a868f0d1c945970d0e7a20143f086b9232a15245168a2b06fa47ac4da8bbd25fd1e361f884b8868f0d1c5234549a32a27645154347868e4a2c40292a314810d1e9e283472dbe28e21a3d28b2e1a5cf452187ff0fc215243c68acd146a1cf440287712c820e0ca0d8c1925fe0d4c2e285d927f22a8452a877527ee4ad43a78346959b4a2cb86873d100a1f843e0857720ee28d41c18c9125fe28ac9dc93f88f1b1524945973d14862014b8687e10f8e4fbcb87878d159a28ac6488a34959b5c34945857720ee1f048bd877514911e364028a350ee259041c18c19159a295c3ba963d256915269e28b1b10ee0e3c945970d0e7a4f14b9e8a43100a1f841c18c9125fe28ac2ec85490f1a2cea9e2d28b100a5c34b9f973b2e8149d63e387c1278927664da89d925165c343e487c123ea5b4c93a57418ffe2932b9fc7ff06b229322a4d28b0aee14342a4573ba41e285c82c973aa0ef2014965907727f5301e7768c06a7c34f84590573d8c5221dcb84573b87022202b9cc38326395cde1c08320ae6b20345675733a236220a9d1c73d27454d5e2ba9356840f1c4c10357318b9e4ada9a9c3f7287a4abc9a980f322d10c8644188810e1a0c82b97c3892a8d49c609196c8a49b4adc50e8995143e25f428783cb249a575c3188530933b15d42f881e50a1e1cf41bf8359256e284c93893c1143a26740a187b7132a16349a88532ae5b482c2e79264966f2cdc94f57298a1a5ca2b95c0b9055244029a8ccc9016e4d42b94c5750a615c9e1c09280a2731cd42ec83cb2272454a945c7fb149531b64068c6c8b0b1dfc40087fb0f8e1f0430893ff07ee161494557258ec6220aa0cc50f0b9e5062b91c4cb2746286484d5139a2725bda434c5d9222e476443446738ce6445a0afc84f0cde173c0af8a1f256d15862b08790ae43143c2e385f328315c7e94f85eaae3b002445851a386b25bbc8d194a8a3ab1f843e391d4ae3711342e156df870e164416c96deae2f048cb8b526d8fc21f04936917b0e0a287443057198e6e4e8a8ccc4470b85454624085ec868f0d1c8cc969902fa4542b8bd69d2e2b443c8a956df8f921f04b6f49ed93da30b293dd27b22a55c4e3a68c1aae1f176c849570d90022912b85c60d17055c263fd87ff11554a0e403928314015ace2ac829ca82b201c39b86bf282926a6b5991048a931f843e0899f136a15244d48832ad2f1dbc300887c985728b451591eb136a30aa4f9c7350d921e4cb4b89f30a4e26d49fd5707943e26ecae3570590ee00226a5c6bf0d6e352a103c20708d130ae4028c2aae071e0c25c56ff89725bf620f83fcadf3113430d85baaa8b10acaa256f186261fa441852bf8af24afab76c5f9101a27aa4adc38312b55bae40b884cadcb17f492356e3900a21f2b6dc5f525455b464418a131451059e0b38308ad9b0a040ef9658ad93111c7f656c18f521d2c4554d3587ee34d29bac811112147460d991d0923723c448d9374ad7b00e403956b7845a57bab55c4250146470a684c08d2c4a342416d52a1a4ea1ae495056a181520a82b4fc44309ce11f2947c579251d4b0e0fc92c2ad1314442fe91baad035414a1c530b8ef607bc148930aacfb342ca34422b8ef607bc148822b04814c2e9858270acdb10dc38a566982c60e9a60dc85d1835340e42b8d02879b10441e643f9a2960fe2b30c1fd2cc1599e42d96e4a1a7216c869564187065902534c74914d14cfe3f8933e8d43202c35051538fda454a49cc60b1271272e3a689ca97ef215c5fb51178fe2445a991c74126452066333942687d706e41f546ad90321ab2b32c4c509052a8656885d91541597630791e0ac6358c495b56578bbe462aae7c3cb2b9d4ede35c9269276e46b2b18c6b92c61573e26395ceaca71b249fd93e52c89502e3b086bf2815591e4e0863eac8b1d94265879088db1d2c3bd885700c23ac414881ef06de11b2b1fc03f1a4d58c693d91acac571d443fe857d0fce26544da8730ac3f0f1435a925aa817502c8d64a538c22294a398c7312359371605b8dc4ac370794198517d8e7245f2a1ec81f2879585e1aa82caac270d54543560d876e0f52aefc779097956f63dc9250a23b132c88e55b989961e52adbc4d10e721e52ad1c6170101435642d86770f02) (ReplayFast.packedGroup 6 0x6320fec2bb03fa0d42299c049220514763b59114899b202ca0d443b86d25ab41578c392a1e499a1a3c85b2dd10cd63de87b50f5e0d6416cc3810e5e4f34b0a8862859b336c6734207850a2c2a0afc73917c90566223851c817f3f9c4398ffe8177048c19a403d8fc25c3401e928b017e2024286857702b2214cba0873d0b9e5cc49758a1f143a285c8f58995133e26d48ba86850a6214cc419882f126a0f1c05d81030d72057c2f8893e82bf15148c083e7098203a20acc207059a0b6401e87ff0f8e0d1c0ac96f9127e18a42f64159868e4a2c05f857710125c343ff87e102be10ec9498c9f0d5e0564521443b99f2329435c93ed24d1057e94580bf0aee0b64b8687ff02be4a4c5b643478ff60b6440087ff0f8e1f141a38a3c82b34a2c05f857710120b64b8687ff0fc222740ac92ef252610ea0acc2d9113a4a2c05f85770ffe1f843e38c9f194a32840ac9414868f597430d88b113ae2f6494f42cd8ffe2e1c3e082d9068e1a64103928b017e15dc3fd803d2e1a20043ff87e125260b34004877d0aee202452193a3143a26d48bd882f0bde1ad45b08eed13ad0d1e5c283472516290cb8687ff0d5e2e1a103d70d251602fc2bb9741057e1f842668a432526267416c87c7040e597452044cd8aee143440485f70baa4e8c50e8995133e26d4299858d1066040c9a8443f9e6e14bc811443b9a9a267467d42cd85b2057c65940bf817e0d1c52140bf8f821ffc16c80bf0ff60b3431489a70c3228fa166c549148102fe2a482d906fa0e241c697410c520b64945970d0ff61ffc3e2873d0baa4e8c3578a1f142e25f485385372b9e081c51c80bf16422c9c59183590efa5b2409188b1066a077486940bfae1a4a2c39e82bf0fc2468c9d18a1f0cde213c39e877303ca1c5421d843f0baa15f450e899523d61a1451088bd142e429c4da83592c361ef43db80bf054e14cc4178833116a1b4408188c3059a13343224537ae1a4a2c9d18a17214e28744ca86af0baa1cf42be862905b220043fd87ff0fc220d410383cb0b0a14dc29886b506a61ef49f0961b151920d641a8b3d163e2d7c5b09271234520d64eb861d0c362dc2342c3c90d9e1a1229bd3a3143a26d44ca85d5079614dcae6454985b24a2cb8687ff0f8220d42f785f30a9224cca718b6d0d5e2d9a2a4c2d9106a17bcb6385f30b8e143c945857d0c525c3440087fb0ffe1f841be83890a922db45be89d716b6493c61389d98d722e822a4c5c70a1e4a2c2be86292e1a20043fd87ff057e1f8439e86af0a925cc450e8a17132a26d485385310a660f1c10389d7167a2c7c1ac81e52e56468c9e081270f6e0a9c41988b3062e2f9a103c20716a920d6945970d0ffe0afc3f08a4d0e7a5cc4a0c88351439275e59b88b0906b171c2be850f132a14c41e48533136a2f5439e9731234a284c50b8101138227c48ba92412612168404d80b90e160364474898b09ba1b243c983a3106927263c588b0933b20241f1876b25fd232e97090ba859b02e416648c188420fea414c74f26211f0e38b84b88d5f201c2ea96308ce7201ca0745d9888e176c23e4585a3b2445a2a4c5cd24990b661a39708840f00f45ae815f85b215242e7970d0e7a081c01e928b057e1f8459d9731143a285c4da90a70b0a24ccb63837d163a07940af800906b20cc45a58a430f6e26748ea8b4c8b0b173c3be87e10bde50649368b4b0c3a2d322a4c7c12e1a4a2c103834714860b649d18a1d142e1cf4427866f0f8e2cec5a785492d8e2c748d181e50246170c218844d11821dcc5a545498efa17bc30c917b16990d1e01e800885b31ffc5ad42078ffe2d6c103803d0baa24fa103c207007a2d72103c38925165c343e08207126617bc3be92b7143a45ec64b8b4c840f5c3439e928b0fc21f043be89330bde4adc50e917b169a2d3caa39419169505662e29085153d00f63ff8a4d25160b641a385ef100a5c343f087c70e7a00f41c08359258245949409197241e1dbc0918a1f0b8647ac223844d16962c7c3398b66807b0b641a385ef10ee1fec3ff87c7007a4784455403da5162014b8687c7068e17bc16c803d040e4adc50b90591922287c4ed91eb0fc227cc0ac9269222e1ad44e493e108d33bb45234159a5160b641a385ef2e1a1ffc3e38b1d16762d2c5ab8787089a16ec2f684ed09720f742c28158840f17142ec85bb088e11345a5403d85b20d1c2f787c70bf6180c52191e1007a17642a48b4c807b0d1c2f782d90f8e4a2c2fd8a4323c21dbc40288512e1a0afc95b8a1f143a285c82c8c91225200f41be8b3b163a27640acd6df16a900f64be91eb0e7a19bc1e584330d5e445c99f846902b2081c368803d02ea243c46545858d7227da1f6c38516590b66b868a4125160b64b988a1720b245d41a386010bde20143f089f319220fb495291630e1620a4091858516ce2e7459387c326722d545a3835917751616945880505b25c345209731142e416464887e113e6287c8f583470bfe18042f7858516be2c845bc8eed0f861ad488b8b4c8b0b5c349458a4105b22014b988a1d136a0d1c2f7887723aa53a21f6d28b100a0b64b868a412e62285c82c8c91143a26d41a385f5148617fc30085ef0fc21f241be83ed2c862c842c28b1e87db5c34520928b05b25cc450e837d13b20e044028a1720b232443f089f3068e18042f78b67173a)))) (q (q (ReplayFast.packedGroup 6 0x19d433b84032e1257ec6e38023003e100c74e94bb2c2a102c05887a70cc63a3c2838489094a363403b891b11bd0a0e18786cf05055cc604680931b1a35b41308045011201fab8bc6b91d3957ee33a867708062514b848e9c928b100cb0a840b122f4a9474746cf8fb61f148d182e509b10a0e6d68103036e065470d8157058e066448c8917121a2514afd831905064d3c45b86cf1d395c3e26c97172e1e380ab8bce910136041c70d8157036e19d433b8199122e22dc201970929755c3e1418e912e2e5c3c15f84d91c360b1ca598dacae2f06dc3e687db0fa619dc3e2803101ee047408a810f1d2636b46e38413016e497429c853f2da55c3e056815328360a0c595810b286b2064749541ba69e3a7441686671d254d3e41294009817100ca0d94ba96573a440db8319128a251c48b819902ae232470d94bb080e073c8658e8e850706dcb988e1b02ae26a4727934f050526a604c809d1c063a4426fc66902990a0e4858283128a5cc470d801b036e5c5c70184df1b1a022c6b689a92872003418c82bf058e50d46d649a9840608b461282c31ce5137eb8b8e0312165cc470d8157011226a4101939b09be36b24d4d7171c06242c14189452e62386c00d8089036e1cac3ed89a91d0a0e4418c8e73057e0b1c6d6967d06a20dc24d4c7d904c243244d4927d0536554433088a51146302c74b85cf18251bf6116829a85075cc470d808906265c3c6128dc704060a0c72786fd1c060e6404680931d0a36345958d6c8dfb20940448675021e5cec6c680911d221bf474e882d02a21994749573b821e4414b958d6d012e19a47485731ae62393c0478095073a36346b68e730466539ab98c30f0fb619d433d87c523462ecc26c8e731ada0b941cf80971c063a4408a866922095cae0229438ae2f0e7c04680931ce63634b868d6cae1f0c3c0ca80e717ad5c360229102ae13075c3d186f6add353b4a328dad057e5b8e08080d8adbf465c101805aaa8300e433b86792a36550474884890926570c74756d3a46e3a3ab54c3a31c0544fe7378e2905863a0a859c7210e5644fc9284e61811a02646c34e5f9cc242cc72f5697839a33eab37c6b90d6e2e8aa4acdc101863692899c793226615226d3d4951b4d3a263d1966e9c033a24700567d8cf619e402680c5003159be927966e9b7f36fc6eb869b1b9559a63309104acbb1facb725647ac7a3a7ab18d6311c0925c64b88417082a3aa24b8c9711d71523e33a8679291d58f6759869b1c7558c66fb869b1c1d56be39e87eb2b5e4adab0ac411082e3a4aafdce1b176e38daaf2c6770cf20ff430b83faabaf1c84394871909f2210c3d448cb8e521c6446555d59d1e1a0470e55cf8d0238842958da0ab9b35b4aa9cd730a56356297fc87306f50a5e38c872b0e4200d414b95f325fe08f2a7fd45d069d535e0ea8d22a9a30b5ca4354c98a5636e2a5ec6811c4152a69458e0e90d31fc44345267a4ce3952a29c6750cee10aca6b5423885a506aa10d1cb2525506e0eb8684a32f19d433d9196a82b35b422f8e90a81f37ec1048dfe8edb1c8438c876ca80319d433b947ea7ff35a4739845d1ced21a639e8868a7f3357c6fd820b1be94fb60c682d504814fae08d9670a7c3092c6fb53cd9bbe37841d18dd8a78b201caea53c39bb6377c1058d5ca78310b434253b78392279a9d1c02d00561a129a8c1bd0382384a988c66527694c0e3e687c50f42213297fc72b0e3209040c195e4a5df08fc1bb447188e20f52975c6750cf6073c8e4818ca54b19dc33c855b07f94a7e70886811c6d4a6673d882d1cbd4a4e3e687db0cee19ec183915717ad4a2ea5e8df4a5132bb46ff52838ee617aa940cdb528a639aa938c2c71c4149b642386f2a4d30e1c1b852679b4a14ac7275251839a279a927c6750cee492e016802b0ded490606f80ab2ab947d633a86792ab1230633b8679118147663b087eb075d4756a428e0ea38f029c26f51a98f9a1f6c130825f060909fe502827ea34b1f343ec86550cce159a8d1c6750cf6089c8cbc1cf03194606a688ebe994f383c6538dfaa27f0c0413951158cce0532886c667243d433671286811d2d425639486750e3219e4211908589060f62815ce031ada379c04981012cf9408e06594fe9edf3664746824d1cb93ce6a648e449e6f54a46a6c4290a0d33ee215868499cf00f49814cb38ef6489a652c0ad2d6130e621491c6984f1d14a5449e193c20d2a5f3c7172bf52f5640285f50b8e1f9c5668bbd28412f3e566883297770ae484a4b7d8a222f3a5b6c6ef0de200d25a7c7e328292cf62899422966f1e0c22184c28ff7172cb2389ab117649443d787fa965b1dbcb714b27883e10a425c470f8dc61c3a58fc1df23512c0640393b6951f1fdc9fe4a8d8eaa05fc94b49f396f2180c5b449d78a2620543b949b7a27a216c01e87df0a32500400c49b38b5a188a4cecacd171d24d60ca9288910b409479c852b205520d61c093c89003554c01347ff86be07841c286458ee219123fdc5d124951f0655684d116011eee8b1913f14011ee620e83fc8a3b203c28e47b5807a216c3948453136d1dce42d8a8f0b851b4640588848d4b1ee43d687b30f763dba34cc0ab21991a1633b86750df119be0f0835f0702191688686450f621a92322d1290f5644322a4c73710c515164d88a2f1366254cb9b453783a6) (q (ReplayFast.packedGroup 6 0x1f6400d8093011603647018d8d016a02dc08d95fd009a371c882808101ea199425285668507021c0588283012650d2141c2bf28ca386c04394531d3a06fc0b1819d23b60a0c031805b08aa00e46c695fd1d3215fc8c4884912092466130927c920b021c05881d51d261e9c29482a11d2e018432e85ec8aff03dc08f811102363a4cb0a8dc71c0618ccafd85658afe5662141c0870397080c0cf41638aca072c701819d23b6379c0b18d6d120a393c08d80b9010e239414180d88acb06748ed8de702c635b448285651c9d0a0e08282831d25241604a833d21f915960e58e03057e519404380af02c61cac38c81d5033e01843d3829f267247ea141c6652209072e6f381631ada021c0ce91db28d2080c19e8e4f033f075405887a70541058e6f380b9010e0674472819f1c06040406c82bf28ca386c0e58163037606fc72794531d39072e04386770cf2100c00f81cb0aca3a744a2840b12323a3c47983fb11c21224252898d1b19072e0558e932c2a13ec2048e9d02223a3c0ec90ca833f021c05590bb0cca197c74985291d2d058e04380ab1bce02e40ce88e51c06040406c82bf28ca386c1648e7302c6393c0ea822d05324ce41b841639c0604046f38099118e237c0b18d8d05b6092c1268e3705e63a120b1ce03020202644638905010e035c3ec87db0cf619e4022801901aa0444a4d8e99028e18a43198e9308524302043c19d121a072c71b8b2b17f2393c0da8ca51c0604041cd8e851a16091c1258d8d1932021c65281cb1c6e2fe472781b5050635b419e902a810f2fe472781cb1c6e06744868b2b036a329470181011d220a0c1cd8e851a16092c6c68247033e231c4c4927d010e00b4014848902c613847498629218321242cb4d0b9d22067c14188c711be1ca438c828b0742080c19e8e731ada539c6c682db1bce582419f847d10e60dda652c11b17f2393c0ce890d039638dc59591db194a43046b64ca5867a016c01c8d8d0142434219ec6750cf6080c105833d1c352fe65fc93eb1c052fe65fc8d8d194a35b401c819d121a072c71b8b2b05063a448ed81012dbe386cac581b3118e241446f8075098e051a652cbf91b1a07540ce890d039638dc59582830cea19ec5d980a91c3606cc652822d2d6e0a646f38247007e43447018101118e237c0394ca58cf619d45d98e1b17f2072c71b819d121a2394390872b1ce60b24a4882032872011c6f380b901b2040407c8e031b8e329417a827699f702e4b714bf9833a24340e58e37165623945fc8e1b27d6380c0808cfb008a44f405a970d1ce60b2406c4cfb839638dc0ce890d16562fe470d81b305064fac7018101118e24148ed87290e3235b42408cfb04060184a8694151d2e17b4314814699f7386c0d980a303aa0a641238d0a97f307540ce91db0cea19eca32818d17660afc1018d6d1cf243f407c8de72046371a595ce910cea19ec04e8091012e393c6c68d6d2e1a2eccb958e731c36080ca4841cb85063a440e589e7165602740488e4f04be3632141c40305052cae59582f91b8e03e446488f319912cae0e589e7048e19d433d941b11e623845958e4f04be3634b5e80771ada12242478bb31d1e386c46081bf1d392cae1798e850cea06ec70d82eb05aa0e4c739419d91de506c0ce49199b8e19dc33c8403050613ec2b28e9d08163a3c1fe884b8a7233ba2b2c1d9109633ea27dc4030f9a1f6c3e986770f8a3a4c2048aff2da50a0e33a86771d22104ca5d8e931096548a0cfc6750cee1e2c3c7926d1d39067671b89190f9a1c8433a87190cf649bc17a81110506224452785651d3a25140dc819d0d363a3c0cf819902ae386c1d9946503a2063416a8061115222ac14b84fb083e3a443d48e93176604146b680971185067e74287cd0e4222441c18a4e833b3a1433b819f033a09241c281571c9e2d1c70d84d9256a465a2b2ce991d0a1f343908e370e521f6439586750cee211c85f952328fe3a44210842d1c9e09bc74784b90ace3a4c124853b091a2fe2141c2f51d0a246433a86770506008408081051c063a4cab6949f1d1e00342b28e9d109610b4a914565aae21a6c6c6819f01424e22141c2f51d0a246433a867b24ee2cac1418e9d128a3eb49ce81571c3651940e8818d05aa4ad473985651b1a023c04592ea8acb19dc33c90231bce0cac5a3869b1d1e12cc2b28400a73b4e740ce81991b1a1a6c123808509663a3a141d27705ea3a14088891903b25c3c70d8157273a06646c68247049201fc7278045006a35b4201828311855c3e0ec86750cf60ecc01a8cfb08063a444618097013a4bae6b68bb31c9d2cae0da81b91c9e2cac74e5277822219d433b802d2e1e06cc0da81b91c36393c74e92eb24ed5c3e044802d05ea3a1448c86750cee230c4a28e9d2a460ecc4258e1b1d26055c209939d1d2202946c6526f91de49baafdc5390cee19e429e85431d265bf47475435a1a2380aa0dc2f924df33246e34fad8372230a595c6750cee211ca3f491b832a59c41878fac8507025c16e8e908047008c083810b286a380a011c30f032a2f5c0118283036e030c89e803712362cac685ce1b02ae49ba595c6750cf62ecc6b68d0b2dbd246e0ca87db0f9a0c3c1828283021a0224b988e0302a2506c3348e91061e1f6c33a867b0f8a5c3c15f8b2b012e02446b68d8d17665c341714023836e) (ReplayFast.packedGroup 6 0xcf60128dad2cfa016419e87290e3203b42428d8d1d2e3a643908e91097e5054316849119350cf60128dad2cfa363404580ed1d2e3a6419e80af0162380c727862f2a82237446d91db120224140a381071cc50cf60128dad067a046421487290e3203b402c84852cfa363404580391d2e3a6439085010912130c9528dc700ea236c48083df09bf054c70143df8c5e589219ec0ed1d2e3a640128dad0f9a1f6474984df0c56472c2b58ac681db3a640128dad01da0f7c19e95330f710cf607687cd0fb21f6c3e2877311aa0cf2475c0610bd123563ed87c50f9a1f643b98de707be03b474c80251b5a00ec46a84290232163c2cb853911d6380c4248e63020e00946d691cb0bce371c4498d27122f17d452748eb823248fa46ac3df01da3a640128dad0f733a4c31986bb9c06167608a923e8aff00bc17d44df8a7214ec20cce8f080719dc33c87b887bf0f7c74c80251b5a1f343ec91cb1b8e15acafd8ac687bf03b40128dad0f9a1f643ed87c5023254cc3b983df247e380a1efc0251b5a0f7c6b681190852163c29c95331bce024c672825e87bf11d42f2433d8bca11d46b640ed9d323a4419e814d1c06026c0768de702f6371cafd8ce4876b21cc2f3417b804a472c6d640ed829a380c19e8e911d3200946d680c52a663a4c084816d02f6268c46d88ed01da408c89e8d8d006e546a076ce93021203b46e3433d9d223a640128dad0f9a1f643ed87c50c6a18c47018e932a661dcc3948719271e179c2f2800d00c21204970806884bf472c6e3420d841e083470d91971c9d05ee748841302da05e6566858282db3a640128dad0a7257eca9c8dc6810f19847014025804a021c73180d7038206f472786cf1c3500960128e91010e398c081816d1b8e02dc0bd8d6d04be03640bc809d2526393a12fc0871cc619d433d82bf058e0b1470d8e73046606420bdc16d1b8e02dc0128e91010e398c0818675012e05e406c82bf058e439470d4179816e3a440438e63020619dc33c88e311d223b44648403080e3a3cab383fc82db009474880871cc6040c06b87db0cee1f140b6817b128e23a412f88c3121a0cf470d82e7058e086406c8de7016a001c0ba817928b635b41058e4f15020c649a79716867b0094748825f02da021c7318103067a363446191db02f623a406b87210e5619d438c867b0cf21b3c72783b5057e036405a8001017200646f380471ada016c101853721d63a743d48e3704e21e3c1258a6e876b021c06b86cf1c9e398c08186750cf60baca5081911c6e3a7410194ee867b0094748825f02f623a40b680871cc6040c33a867b067a393c1da8e1b2046379c05c80d9057e0b1417594a1032239cc71b8e9d040608cc7d68d6d23b6137a1dac17b11d2021c73182192046379a19ec0871cc6035c3678e1b0432379c8d495ec84bf021c7318089013a024404b809b1c9e36346b68e031236011471b825f00fd05ee0128e91122205ec04e80911656393c6c68e37048b07240cec25f13cd05ee0128e9102da021c7318103119105b62018413080e245c7494025810e035c3ed87c5004a0b9c3678e4f1cc60e8c0ce4025810e398c0b68e03294e05b470180251bce02e40438e6302060cf406c88e91222035c3678e1b048a363401f817a848b19dc33d83991d0a1e9c8ab8261053638dc1018c2482f705b470180251bce02e40438e6302060cf406c88e311b6023416d8247282601d431484890f4e423a0b6c087015e05b4949810f2b1905b62bf8e1b004a379c05c80871cc6040c19e80d911d22354727816d1ada082c26f416d9c9e15fc70d80af004a379c05c80871cc6040c19e80d911d223944718163098a1c8433a867702f629445408a7f2c16539c03486bb02da11d46c680372b6222cc74b808f14f61104464859d0a520f7c1da841882f7393c2bf8e1b004a379c05c80871cc6040c19e80d911d62524474891111ca058c33b820302f6309471b8a810d763a7412296968d77021c73181030d7626a4461457f804a379c05c80871cc6040c19e80d911d2235406b86750cf61b3c0c88e4f0406137c6b68233073a39ca26fc03b012a016a19ec0251bce021c73181630206035c3e687d90fb61f4c33a86770cf619e43e282c7058a386c73986cf031e52840c882331c9e00cc74e82031ada025487e88d3118e44b44a28e8f298248d20e5c20f14a10096012819d89be380a012c0871cc6040c06b80250132024c0468e4f1ada363436796b72bfa408c6638e991b8e57ec6e24025810e398c08186770cf60e7c1cc83a31ce63a1472787a723465adc8ab8e1b1ada38dc16381570046091c14d8203004a47420b1c6750cee06c40e281c11d3a393c3d2842b0ded021e0ce91db010e072c727857f1c060264482810102c62434472839b07423a14739833f067a5694862820300c2386c1ba82bf2366001c06c433d82c6072c727857f1c060e84739839b1d0a0cfc04c8101033a23948ed872b0e3235b419e805b1cf2000415f96e9047e0dc25fcc48907c9241605580a51ada363419e803900b515fe04380af0507046cac641cb810e514c74e816301ae1f6c33a867b0f8a072c6b68bb32d6e386c73982e905921e9ca3d41cb810e06748ed857f0506363401c81cb00b50a0e1418163033a239402693eb1c06040406c80b5227915fe14180870162058c0ce88e50f9a))) (q (ReplayFast.packedGroup 6 0x579474884bd1b1a3a3c2478a3c82f700946d6825f0b923a4c08480ed00460f7c2d68de70b321aec0bd95e51d1e14fc5638d270c7a00dc01d8e91122a35b235dc5990a721f04693803f1b1905ee076802307be16b46f380bd0b923a4c0bd80251b5a1f343e286bb083a10ac7478e9d109a14fc74d94ed158e23cc70d814526891aee2e48e9318823a422e4c0ed00460f7c2d68de7004a36b408c91cb1b8e03ec2e48d8d0f821aec2c747c18b3214e430b8d2718ae00ec6b646bb804a36b48e58dc726b60afc87380b502f620942168e9d0d76212473146bb838a51522e4c0251b5a0f7c87380b52396371c07694931d1e046401185ad1bce166401f812b1a4e23fc29c88e10b1e54642148e9087bf05ec01180251b5a1ca43ec8e970b82053470183df148618e474984291092398ca2e87290e3212141d18e4f0b3b1e9c9bf43df829a380c0128dad00461f6439485c1018a3a5c38c8e9108fa18eca2d941515490e4e11f837a84eb19dc33c85390a7e555c747417b82f6292a106c4750bd905ee13a8e8f004603b40128dad02f608349b190e7005a0a7400695a2841b09d4747817b004a36b410680ed0f9a1f641c984a91f26189a1c9ce9304ea3a3c0bd80251b5a1c8438c859d07263a7421787a9105a028c9c28e62872709d4747817b004a36b4b3e820d1156008c8c8820d0726293a13ac3df1c06008c07695e52926108420e8e931d3a3a4431e947682f70f7c7018d8d011a083401180ed004a36b4390872907ba05ec2448617097a54e46e380fb04ea379c4d98e970b923a4c31c899c8b930464214859482f71724748820d01da189c1ee80251b5a1f343ec817b0ada10a49b145c9841a03b4313853907be380c011848f16c600946d6863b1d2e472c2d68dc70342379a2cec6750cee1bcc2afd3211d390f7e01180ed004a36b439087290cea1c6433b8115029645c496e80ad015e0284af286f91c9e3a446c684bd1d1e3a743d4878f091e2e74b378cf2841b19dc52380ed0046186430d8a3f0cee19e42008e8f041a00946d695391b8e19d429f83e31d262d9408c85950d7210b474e420d973e2dec1f18b6a804700946d6855f0d76167401183df041a2e3c44985c8841b008c1ef86750cee083474b85cb0c723a4c3e088931132211457a8afd11aa2c0a3e0c0230b3a0f7c33a8677120a2bec57988952cde1bcc74e420d8bce16740118893041917262f3891a8abf1724748859d00461ca438c855f112608345c7847d0f8117262e480228b3b008c33a8677104a167437987a10b9322542af459d904a008c74e85c9264203b44478e85004a36b43d3859d1c9e0e6c70145c9804a36b474e85c91d2620b4731802301da223c742882507be1c8438c8e91128a22543d481d513ba39cc46585e912023a5a465c82d1cc6232c1ca8e02928b081431e89448b93008c41285c90852157c44a93208abf0f7c39487190bce157c74b45c9804a36b441293628abf11f448042058cea19dc69f4023804620944578023104a293c2e482051d2e22ac1c9c6750cf6018429b8e1b0d6a209433b947f10e6393c739820914ba0e741c9855e88af030c89e42058b92008c52783df0b8a209439486750e3219dc33d894900c214dca3f87a11c36393c748847d040a18ec4a242058cea19dc5718ae5154a296c3f2873f0ed24a8422b8205072e419a4a4c5c50e521c6448087a108f9172601183df0cea19dc74e89491d2e1724a3b85cb13b22bd2480c5cf1a5117264a48e971d3a008c1ef87290cea1c6433b8901090a26a42e492e4935319d433b94e0934718ec552490180c2008c412872112025a44b0596c0920301840128dad0e3225243e2887500461ca423e95d70f4e01a4727800d21ae398c4808e93276a5aa24a4c023104a00946d687290e3225249b185e721ce00b421480610bca0034034848092933a4c5668022920b2e3c2e58b048047008c48289490046241444f85e69293227c1ef891bab363a5a482c02307be00946d687290e321f145c788ab00c2083474b88750b922ab40a6847d090a380c27c87a700d2393c00683a321ae398a106c06110e639cc0128dad0e561f6c5318357041a2a6ca7f8d6c804722bc45680610cea19dc33d89051d3a51e40a68e031236393c14d82471292398c1cc80231d0a455c71b494980c22124a6b8e930c7a3a424a2c14d1c05246e0128dad07420e8c73994d11cc5241692794591d12211c0a98e4f2d52398a3dcc2bf21590f7e1ef8e970f72179a480c6750cee209441694b51d39235635b8e9c8f730f7c74b80251b5a1cac3ed806114b221cc739820d1ada51741a783571521140623a960a87bf2b5456f80251b5a01840a68e030c7218ec7498e9102320f7c9208d6c89bf541403443df8e3217143948059090a0cf62e98aa281db1ca43ec87191d3203b474b85bb067a379c2cd83df090a2b54551862b0c5e505474993b51c050f7e74c80ed1d2e0cf46f3859b0e521f642dd80251b5a1f3438c86770cf619e41ef80452a7a006423e80c31b8e57ec5628571083a53021efc33d1bce00946d687cd0e421ca43ec8d8d07be122425f84c30156100c29c91cb1b8e15ac0d0811909bd0f7e0128dad23960cf46f38e9901da3a5c2cd87290fb216ec3e686770cf2371cafd8b8116e218b42b585711d2210a41fd433d804a36b419e945d1ad9) (q (ReplayFast.packedGroup 6 0x11fc6ec8a5d2a9111fe1228df70146013423f4a618f4a0674390872b0e32329c3d493f9047e298252ec45507b1276612287cd0fb60c323d2d53d08f2520c3d249b39bfa383c3e687c50ae620b442689b2833b383c0ce8dfd038a531470384150f9a19d433d86790f8a520c704884d021620b44d98bb3232e357c10183d9012e11548fb49b38e421c6465387a91745067670794c51c0e19d433d81d128ca53b40c682bf05aa367ca418e09020a1e940ce84792a79067610184150e561c646af8241012e39e47d6819d1bed1e967048d9f0a52382a2afc1d921d913ee16f94a087ab13ec1ea44878f82121a27dc7290e3202bca1644238cee316c62843df840a2e3a076c0230cee0f7c24491070f4a525c21180ed0abe195427d499d81f2371247bc4890bf6307246cd5791aed1e9633b8489220e381424787a487bf008c1ef88d90cea510470248d98046531433a86790046556403887210e5219d438c867711b2045446584bd1d4e2aec55c86b70d722af455f88f70f51236603887210e52232c25e8ea7133a029c33a86770f822aec55c86b70d722af446c8abe933b01c44658daf1d4e1ca439084bd1292024433a8679133a0f542128ea1020a105433a867715762ae435b86bd22e218a48f2499d9ade252420a87290e4201c425e80910cea19dc22a958b29062aec55c88d31d421af408288c6929319d4a208e9e87bf01c401187cd0e421ca433a87190cee1f141ee83df0f4a47d4a6284bd1d66520c55d8ab90d6e1ae455e8abf109a229414987a8928b19d433c852907b23ab422a84792b1635c2213c6750cee109a48dc4092be91e96a628e06884f1e948ef43df87ba01c43908729098a12f41ef802329060f7433a867912365564213491b9c120f743e687d91b7615b429f8ab2884f19dc55d867515721f343e28e0f2c621ae455f82f910990f7e213872907ba1c8403884c5097a008c1ef891b128a1f04053865502952516a418ebd07ba1f343ec8eb50ace14ec559491b8cea19e423c83d50cc245c21efc023084e1ca41ee872100e2131425e891b128a520caba87cd0fb2159c1ef84191565251639487190906542a48dc02307ba1ca43908071098a12f4916891b0f9a01c43ec87c50fb61f4c91a810f0cea19e4a4b83d9290600b484a8455294a159c55989450aea198455b49459c4635ca48dc3dd0f9a1f64a4180c30ada2acc20c89030c9224168b8949692073ad429f8dd291ef02b446cc8a502a5109e203802311ee23642e2872907ba1c8403884c5097a008c33a87190cee19e455c8abb1206120c1ea8a9f084e109422f8d791ae61adc35c8637157a2afc4528ab69207008c3e0872907ba1c8403884c5097a240c48d8905156d246e0539576920b17143ec87290b822ad433b8abb0cea2ae433c95591be6173c35c8ac111422afa481c72907ba1c8403884bd0f9a1f64ad3825f00c22b04481856d1566175420c8655156d240ea41802291b3376446c945d2906367c2948e0891b3171404884c50e5219d438c86790906357c1ea803908be017421288d91c1225dc31b84da91ef17143ec8729024617041ee872100e2131425e8ab50b8e1ca41ee872100e2131425e88f708be17143ec84550e52048c2e089030cea19e41ea8031005a2b04030806f0292357a481c5d1156923de203809111ed2406053910c91ef136c4c288db2a31235639e87eb22c9232e33a94408f8300c4a4b44718cea19e421184708d773af475185431ba517266668d008acb03b42afceaf091e3a9227dc675004619e48b883d68833375420c853b0a7a372a20ccea10a8637421efc10f265509d633a8679008e11e496c955484bf032ca2d417b908a1bca0b1d4970062037a076c49109263a7a043c679004619d41ec40259bf2016a011c0ed0046379c01295331b59008e07680230c9a03b40118663010e3a5c0b18d8d1d32166c3ec8729024617043908e91097e124455a4163804603b40b1864d1d31058e0438e97004a36b4b3e8de70b361c64394816308fa1f642e0953d282a2a8a0b6c41f2549058e0768663004503b674980870fb200946d691cb1b8e03b40bd872902c603142e08de7016a003427d8e9700461f340b68e030ca63a642b5959082f714e429f841882db03fc01186290cee03ac67288f70112026404989791c9e35b42c1806b104a13d4af0855e82c7021c3ec80251b5a472c0768dc71d263a5c011872901be00c457f84031d1e14fc0b18de70b822b142cd86511d31058e74980251b5a472c6e380ed01be00c457f84031d1e14fc08b8e6302c64e3c70184fb01fe008c314967d1b1a02342b240ed9d26021c0128dad2396371c07f8e97004618a474880ed1c06026c0b680c52cfa516c6c681471ada5054af5890282db3a4404387d901da380c04d80230e321ca423e80251b5a472c6e38e931d2e18a46f385c1096a339445088a304ea157a076c0870e321ca423e8e97004600946d695ab2c464e3c25a8de7001a01840368655282a3a642cd8aa2810f008c043802301da197474840ed804a36b40768de72a66008c323825f004a36b4b3e8d8d1d32124439084c50e5212fc0b687cd0fb2039c2b58b5e81db008c32380251b5a472c74c80230c52371cafd865d277a3a42050cc3d1a86171c6984023804a36b40bd8e03022a03b401187210e52052c8b880af0142) (ReplayFast.packedGroup 6 0x44b446981e6920736c417d8dea8f8320b45c7802300be19d433b86790f811b6e238805f0f9a1f144268a9f0046030ca4789710cea19dc33c88cb0db620b45c787c187b217849908afb15e62c1444e8a4f073e0e6446a46db8f823a82238c05f153e008c061948f12e219d4a38847122161b6c73487c128823a823e0c1c500be024c011912d11a6230c47286750cf619e4a4b83d90066115402e91f70002080c06c818d24e11b6e02f80230186523ca3884712216024c3e687c5109a2a7c3ec86770c7a399c41681c50a9a1af474f912d11a615d44a294971b2200cc81184870ada591c68d46bd9196008a2a6c05f0046030ca47809329a6252401d86750cf244b44698a5d00b911c602f8093153e008c061948f0cea19e4a4b83d9288200c422a82fb29a600ec02e88d308e244b4750863d1d3d11c60a081c519ed030e01194c501850fae33a86770d0a4c0c37b41e780ba562c01d8d932cfa37b20b1d4ed23f2387429f82f91b79030e01186750cf21c640618729210905060e281bf1cce53b470f40c380be008c23880c3013602644d98ead1d52394c8fa81410a5236c20a0c47129ce01841228ead0e521f6433a86772cfa1704a2096470629030e1f580c30282532c75c41418cea008c3ec80c32882525ca85845500be458423883eb12e2528c0a087290cee1f0436d85c10d7a039c484866b0bde248453083150d725c145279195101628ac4cf81e702c6240a0f3c5ef03ce14342a641e783ce229456e85cf16090c5657e85cf15b1058ea5187d90e521704484845502820c545298162921319d433b8adf28ee2ba444f947882c71f6439485c108aa528c33a8c57124224240b18a6092133aa44848d9294c3473457a4921914253ca18ac67515920c5435c88a1159d1af63ec872900be008c23883eb0186542c22a94970cea51043e086db0b824584a5187cd0e421f6c33d867901aa15b400c8045097a240c53086bd0f7224845634a618fb21ca42e0805f294619dc5728ad90b9e2bf4490c8a11146310235ec05f0cea0f8c55c86bd2af91b6e01687d929461f3412f95a50ada018418a84190db6240e75085291b5d1b6e01695a500c2516c12f916112e21c843ed86750e3219ec3e289030f521b6c5d996b7104a0ba49d29292920719d433b932128f2226c527880d03ce2be45778afd0ec61fc439a85cf25822b640988b4683cf0f8c0f386b715ea2ae42e7970a83cf2c0c55e860d03cd1b6e390872b0cea1c6433b867b0f161ea45d996b705224564531802712ee263c271963d0db50c5633a86770f722b2c5648ac70d6e1ae418a88a5159d1f0633a80230fb2030ca20805f22c211c41f5897129461f3475a8ea30f8237bc12f856d120629823e0c6750046030ca208ea31d6a11c4756950b08aa017c8b083eb12e2528c3e089091b2a248489695f7037239ac17c8e4094c319d433b8acb02c62b223e0cdd3120633920b1c6bd0d725662061c7c105f61f0407287190f8a058c16b8875057e53b4011847107d625c402f94a30186298453791cb165529be3908719004611c43d480a90fb61cac16b834f0f8a21d415f94ed00be29bc61e8a9d008a539c148807e953b360c6c28a9d1b1530f612282f926ca35f2530c7db0e560d3c6f68ddb1bc6042454e8ddd05e60e546f240c387d6030c5308df2953b47441b283571539030e0b194ed004611c41f5805f2946030c530c91d2641030e011847112e2017c33d86791d7230f408480c314de00640228d9882c7008c23883eb12e2017ca5187cd0cea19dc33d86790f8a213454f8c5102c6310499080c31be600640228d9914c229bc1238bb31cba319479c4163804611c439087db0cea1c6433d87c50f522ecc1719103001a058a628c7c101c93106a6d9321187b017c01186771bae243c6728539216d1f063e0802296f706cc7154b658132024c6b24b2b821203ec6e84ad592063a8a562c45f2b152a7e0848a9b820e39a2537c05f14c2051c12389071192298e0d889e723f129860ae82da9367026c62f4909891e2422487cdf31d66375c07693bc890f1f343ed86770cf606bc135830681db3ae471f8ea680bf008c02f848701d924163d388b08f4b1f6c3e6830688ff37b46f9882d1bc1108e68f8d190d7e1ae468943d590e622c20a9c67718a2108cb3786c918b103b601180ed00be1e9423f83d50f82054c6ca8d7b0cce14a46c947b995a2173c56247a58cc2241223fc11508fe19840a9802d292d11fe08a814907ab19d433c802d07a90fae8fa802280bf03b401186750cf23604aac805e833b19d433b970880bf5314707819d1bea06fc703841508fe520c70483eb1bf6329c4d9809d00be243cb008dbb018644f402293f905f237dc3dc8c2480bf0274b3e8dd911a6262402f87a51c15017e33a86792a060f646af84550076017a3d2d4831c1218dc271845508be54f46af43eb88fe381c33d86790f4a025c6af80450032030c949847f0cf219ec70387a5012e357c0228019018636eca418e09033a37d41228df702ae028c707841503aa43b420d8e050a7e0faa3d2c19d048a11fc7078e07082a37d40df87a5118a247c6fb8e0f037e19d4a2096311cad1e96a418e0901fe540223fce0f1c0e10546cf87a51abe025c530847f020604146fe96ab1c1111fe0ce8df5048a37dc0ab8e0f037e19d433c88c323b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b4196893682eb36e433d8675176638a41649475139a3a0a077c67b010219d45d98045091212a4252808901de091400087cd0e421cac3ed86771bba376c6f4951302ae2ce434d897511220d446f28b47123e293c1c2819a81df19ec04086751766035c0228083091212a425281630fb61f143e687d90ee6091400e808900020f14390817516722244527807f048e03bc94f95d52a261a6c68b40ef894a12a4022913d0f9a1f6433a8b830bfe17d45ba8b8b0ace03bc2728c39051a4d220bac0010cea19dc6de8dbf122a1a04a668d2c82c7020412280010cea19dc7218e271d4a3b04340869b1729035e215842681070204022913d220619ec33a8bb3016a245406b82450036007c044800102c6020c24484a9094a05d47218e390762150c043c08701d505d605a801b01d2020400f801d11ea23bc479891311f625cc0bc817b1d4a387473a859b02ae04b41ab835502e905ee073800107620f94a89854308323b04214842682f300046f8953b1bd1058e022913d02c602d400d80e882c702041308247008a440c122867b0cea2ecc00e88f5123e058c1ca8e192b0a38d20b1ce312b0a385a06bc081048a006c00e80891c4a39040ab80c30106091c24b80e88187039c00d801f0002122425484a50d763a8c07583b1010f23cc4b983e48103026404d8e6116ca394c0228081122a3962040c0991cc22d9404d8e530102011489e80b5003600042978da528ba377c04384890952129472d8e510c5e166c2a1860501d5021e5b28c571cc102066e0825f0fb61f143e687d929361dcc022913d292a035c00083c50a5e499c72c84750cae23ac9a440218cea19dc01040239be63664afe8ec080431e840bd40018046520c01186750cf2556433a86770cf6079c00081b100423ae403181c30372395471e8bb302c606ba010c023018619d433c95030041017e33a867b29d62ecc8fc40218002021c0dc808103ce008c061948f00be05e471d863d004105e60408001010e06fc0f381b10386081400e82f902f1081639586750e3219ec70993ed28c905e633b867b035e091c12281631b4235846de8d832d7a425c66441638cea19ec0c691a3076620a49904021804200740d886750cf6368c6b191f928ca063415f820302c5021e0408001004200740d881e70046030ca47805f0cea19eca388db9010e51940c682bf040611c46bc81639cf255ea0a0c0a31231021e00e805f004647e45318e29048e06ec17c8e5d1bae09146648d9911e634244708df32d7a09d46bc40818002079c01180c3291e017c33a94ed022e51048fc82fb05f2018c0409471121d0206a7691f905f200740df814102c636f46ed863d19c9018e75c81bf1c4100060f380230186523c4b8805f02f23aa4000811705f637b4ab291cb1ba100060bc86bd1d42000402f80230186523c754809b1d7225c433a867922c236cc89688c311a6262447283d908aa11e426d8d7309120202000c47102f235cc02f80230186523c754809b12e2021c22a9497000237b4ab295491ba2234c46391cb22c1000601180c3291e25c40bc84711ae6021c22a805f1d52026c33a867b006200cc17d91612216230c8ed88e500ba018c000820301b2063415f8e21041e4bfc57641798046030ca47805f0f82017c0bc80230186523c4b886db021219d433c88c3004e476c4b183d90046030ca4786bd00be18f474f93670c5204243e687d908aa11e46b8854d00ba562c2d680051b22408c2ba856d17f218820bcc0230cea19e452e80230186523c02f87c10186008ca47897103ce1b6c35e88cb00be0424102890902f2230c01391db12ee55242478daf2a1e37a2247d48f123653b408b949712060bec016803309c6123c6ed8d7f0f161e3c6ef82a1048a0a7c1018ddd048e4d8248dc4891b623674271848f0f1e35ec92c8da482f3017c084802712ee25e44c781789213545c01142058186008ca47897103ce1b6c35e88cb0912017c08486750cf2230c01391db11ca25dc4bc898f0102540c0bcc05f0212008ca4785c50cee35c46b784e32a5a123c3c5878f1aee355c6b28647014607541508245053e05e4102820300c2358c12383e326c21b64ad78d428103030c02f80232a1a0174ac58203006e000406c82bf06c2525c016808125fe362a465c05f0212008ca4786750cf20f6423c95091186009c8ed897709b63a7c6b895491bd60174ac590b91b2214fc8118dcc8f8302244d99509008a555236dc05f0046030ca478eb3013651c408489710cea19e42388d791186009c8ed8977292e0f64016845500ba562c26d80372ac23662238c0232a2e030a0f3c023018619d433c847103ce1b6ca818d788db7008c061847103ce1f343e2884d00be523c33a867907b211e46b98d711ace18f43e044718f9a1cac3ed86750e3219dc33d81b108e2070c0e281bf0372391c70a8e2f031a468c36791cb151111c673781c1037a397471494210d9d079e238805f153e008c061948f12e2079c75c8eb31cde017c04980230cea19e4a4b83d9288200b401984551d4e246c8fb8989290a080c271878b0541079e01180c3291e079c733847100be024c54f89711196399489689890cea19e4a4b83d9005a00cc22a91f709c6080c142878b0542391a0f3c47100be024c3e687c5109a2a7c01180c30cea19e436d87c11b660f64a2084551d42) (q (ReplayFast.packedGroup 6 0x5440cd81e702f236ec32f85271ba5079e00086771c12364c72a86530cbe035c12284191d6a373c2308ca8833700041e287290e3219742424179812a022c01180010cea19dc3348d811bf6381406b82450a7e58c465483cb1a2105460408097004600041e287290e3212047038dcd1d5205e4324815082f33aa400085271d59058e040808b012e00041e287290e3219dc33c8403080212046e68d911d5212cc0a8c1791d5d021e2958db08103008c6af80811ade021c0a88d710122058c6ab41518cca05420b1c0811ade021c0b180231abe199c00083c50e521c6402084811aee356c3e687d91ae615ac0bcc53d000219d40bacb7507962d320b1c0231abe0004a4986491ae6149c6ba41518806030e20e8afe810f02046b786770cf2021c6bb81510806030c2004151810235bc0438d772926008c6af86770cf245c41fd8aff018712cc6b880911aad021e0408d6f0046357c04487cd0fb217bc043921f0ad5021e3e687db0fa619dc3e29171246d02066ad80010f9a1f641ee83b10102356405b80c30bde150c2b8815102ea021c6ab849302c5021e2a180010762006c00f808924ae122404341758a8617bc00083b10f9a1f643ed87c50ee6058c5b985f316e105460118d5f0cce0436aa980008187020400080231abe0f146bb810d1ae202746b281510186193cae6415182364a4a061c0230186357a086cd770046357c329814c8103356c0118d5f0102150c29f8d771ae6193c0118d5f022a030e0448150810300041d88d5b010235c40488d572cfa357405e80c31aee12340b140c38046357c08a80890002030c6ba8527241235ca061c115294902060118d5f022a02240408d57011e359446c80d71af2355c1ee87cd0e421ca43ec86750cee17bc24985710986334466986b70f4e3352040c0231abe045400083b11ab60224b3e8d5d017a058c24491cf00020f143948719090a35d4a9385271ae5008e00f80010126023404080232a12355c06b82451af2358c0208d6f07621a6c0868d5b02f2357405e80c302ea0fa40bdc4c1185d05d60208d6f0a72150c29f8d771ae6192c21493a68187008c049810d1ab6007ca84808d1aae02041228d6301ae35e40208d6f0d3600041d880891ab205d429f8d730852030a0bcc001008235bc1d8967d2bfa35646bb854302eb558c677410d8126008c0468d572046008c0498081011a355c1228d632a12035c6bc80411ade1a6c00087cd0fb21cac3ed86750cee35740ba810d02f635a41a78b47065635ac13095392486159c61c81cf02f105ee0118093010202346ab82451ac6542406b8d79008235bc34d80010cea19dc8d181799ac21a045ca41758126008c04081752346008c0498081011a355c1228d631ac20004a8480d71af21a040208d6f0d3619d433b8b9482eb357439587db0f8a35a41a781751ad60bd436782e302ef331c51b4175865628e2011c0810136022401189b32e1a011473b8b39072a3a1a077d38b1215008e33d80810cea2ecc04680010f9a1f1406b80231b32360c34080ef02ea364c0bb817905f205ea0bccd931b1e1f343ec867502f235f20bbc08d004605d40778d8f0002020406b8d990cf619d45d98d830d02007c00e80891b0a1a6c0cd81e70db2277c3d3890d29ae080c0bb41e783aa1c8439588250f4e535c14f806104ee0e34454419b9b2636643e686750cee1f144268d89105a35120bac081011210a4061842902ea0004046802301de363c1d8808101ae366433d86751766360c340801f011219dc08980350392361434d8cf1033625a41e6845528de140ca8e889d12ea365c527860307d1066e0ab801d28e505d6046802301de020433d86751766360c3908729098605d4a8e80230cf6020433a8bb3011a360c07781750912363c00080d71b3202246c9819b03ce36140e48035021a14ac6bd41e780021a04a89896f121a2edc15f852b215a35ea0cdc0230cf6020433a8bb3011a360c077817504be12246c7800101ae3664340872b0fb619dc275819b05f227346c28d8b069e544c34d896f168e24345db835b02ed066e04680231b26000404080d71b3219ec33a8bb31b061a043e687c502f721345548d8882eb02346c780010102035c6cc86810f9a1f6433a8d7d02ea10a46c981798ada14fc5644175811a35f4000808101ae366434080890cea19dc0ba8d9315fe14fc688869b1b0a07242959293006a045c6bd41758102022406141638036007c04340ef8102023401180890f9a1f64201841d0106128407781630ad6195c3d3937c82c70234011841d254a364c000852b239635ea077c0011b2a03bc95285271b2503be3e687d90ad6030e8e192928047008c020c4a50105008e04080412d6e57a4000945d0fb257f412f8123008a44f405a824501ae19ec33a8bb3011a006c3e686770ae203bc01180c302c6366c6db8da11b4636bc340869b0a863442061c0c31ba5058e29780008047375c71480231b723a0c753854305923712077c081008a464a020c045010201048c940838cee19e4ae140418106011489e80b50102091406b867b0cea2ecc00d801f003a022400087cd0e4219b424484a9094a058c0778ea71bae39146f98e291aaa0ec422b8b3902ae36e44488e8d149e21e443d87a702ea036447188e912da23e4459891107ca010c02090bd176e15042ff87150d06) (ReplayFast.packedGroup 6 0x263e01e92d292eb00f495d42e3807a0b8a174c03d05d10b9601e82e4900700f440147bf8fe21efa45cc2ad25b5055e0ab88b892e7201ca054971a92e436a4b7c03d20b925b601e932e92d31fbc4fd49498fd2274227bc73b27c5133e42d84f683c7133c0f149458e52565249ecc53000124de39c96f69243546c31a815c8a8708a4af7400581f202dc2a1800529b9246e58c835906ca2c3248cd08d2de924563bc84e70e9a111c42d85df210e27e423e83c500024e5c02484bd216e510453491032899244e45d894d054a4eac383833085b3203416c40cf861a0c1406791b492230dac2c8490f82661c942268bc2921730448c849098fee21d2481cecf1f4611747cc48fb86d6513247cc109020e20ca31bc6371f4910768f0942b088e4fbc94891b9083a107c870847b0cd61d6cad344b7a72e12f217fc2ff0fbd03be0ab80ee896312dc258873284cb08d4110826485cf00f417348f596862cec2eb8b4891c3432425b95d08b3744248bc43e58b36117c551407586c60d94528400591c225cc03a800507c923be156837491d7208c312856691d30c0c98a83068f2f1d9426586bf079e4f943cb468da70e4dc423d823f0d1a57ca471c60316e11676214859c818b046406248d998220d1a465c735101215e4b29424d901215e49fd424b849a092c7e942499df23bd41248f0090f71cec0ef827d042520b63ad81f500ca08fa40cc7dd262e00623e0c1fb00fa015a3d0c4d1099231d2387c70510cd1bde3a486e92bfd1b6e183915706111b66b83904e8d7b09f491246bb8fde4ec2341c81d071247ba336c2a5296224f4b0b4665807a4f3a306c77909da18349f9465f8e6a0e0c3b8918d2262458a1d7c5c5075d19161ac83850c89196e3ba870e8c8b0794322464f870a4c7a325d71513a919262e787ed0e8649944ea4605a38a220a2a6c7630f2515060fc83872725141e32c88ac8a0717d42a2944889d71d8c8a144dba0e2422c59644c1a6720ad48b781ad104246da238c471090912ce39b93ba894b1cdc43344a19ec20b247be449786b2584a247cf651f4e1a047cb44798fda1cdca0c441b8e6e106a238c4430a0d109e0838f2e883717dcb9143d9901e15d41f19110879f201c35f91ac879b1f8ca0b40258072022c01296bc865b49ecb6c4275904600f4156834684330f2c83942058e6e459a0f3c3810b9e0d64894911b2635058e3409587079905460e684210d521bda0a5c41b2c1903be9cd8e2d043103a6017802b2b1903169ad803d2a5d022642b885d06e901162f691990bcd006e03085ec800f006c0038023029a36ea010c5bb0969001e011801b1b76001c00083c50e521c643348dcd012235f4a9e866108f9006e00d80210cd2053400d40218036001c022802101124342022c08900020f1439487d90e3211f49aa953d1c9601842e084b51d5a02446ca4021a526008400d800701121f3439087290fb21f6c3e986770f8a0314022808129ce03540308c5700fe03a42f3814b22e216b408e8c15246e12e2074c7cd0e421ca438c86770cf2196c3248a6709725a141fe40c59a82361c0488e528043006c8e380068037001c01187d90fb619d433d802101de008c003801b0042376406287d9001a1ca448a85c110be03a46fd808f1b02010400689151c16526c70287cd0fb238342b885432b2103a63ec8729001a24542e08e0b00020f1433a867b1766035ca548a60818b008c00380811b02023c6fd867b0cea2ecc00083c501ae52a45224021800e516c0008023000e031470395e90042382a062c023011203a200dc0230112006c0628e0701d3024404e8d811bf624644ec40c5800e006c01180012bd2382ca2d8021818a00762978d9e8037001c011801b003a022400083c50cea19ec6ec80bd02a200840408d81011e37ec5d980d71bea52a40b180610f4e0a6c1508247039237dc07483cf2b09066e2508082804305440118007011200041e287d90fb6003406a8069122a018470581e70336058c01094a88337066c00041e78046003448a8e0b011201a40008a652b02066e2938e0882c719d457a41518046001c3ec87db0cea19ec077ce07012202746c08dfb008a0204a738bb301aa080c0a880231bea09146fb8157003a022415f80ef18490546a439292810319ec33c92f4800f02040a88163000e02540118dfb01124dac04a801f80020f149334007a5260544040808b00460224003824521763602003d2930336035c0b180c308060544011801b003e0074044800103ce42ec7048df72c6238141d8853f07d2557c4ba800728e5079e94981510046022485d8dba81871f343ec80c30ad9066e0a88081012a025c01180891c0e394c85d929282c702040b180970046381c04a88191ca5058e0a88089243e058a0bcc4a92429058e2148151010202540458023011236046fd816309521e9c28341638082008c06b82452c62383c7028dbb0852022400083c50f9a1f6433a86771c1a15c42a18d112516470c0e786cf023230e20a8c081012a022c04b802300020f1439487190cee05440bc81630cca100c32b864b1b7636046fd8e051c16383406b82450a861184b1884851951058e04b802302c505e60b187cd0fb219943258d81008215c20b1c6671c0d0546040809700461f343ec81510ada15ac30880830caa381a0a8c081012a022c011800102c6))) (q (ReplayFast.packedGroup 6 0x1ab26bdcd7b0126026c76a4d7b9d92025c7ba4d779aee35fc6bd4d8389962d2a6bfc09701223b0a6bdcecd01163bba6bbc0930136023476246079e3a3ba47908f230c0e3c4a6b9c10701f63c326b7cd6f200618d47fc4d6f8c7618bc7fd49f5813e00d2497c9f5125e3bda6b6c1cf03aa0b9a6b5c7370fc644ca238c4710a112fd638d872d09050416080810480a307ec0288270957b1e2ca188abd17e9358e0478eee9abb3d3c1d18f449ab7216407a888927312dc61058b709ab321244584105820a03e47a34d5781f604247884d558cf61c643ed92f705cd353e76e8ed90c5e223c76f4d41aade03d269fcf3d0c5e3cfa698c0ab0a11318605e8c609a571d34b4f4d298eaa349e3fc9098909722dc476884b0b1d165608985948e472164391871b10ae22ac45688450f5134866fe8d9f0e560b946ff834f058a29cc6808061092d347e206956a9a3b223c4554d1b8e321ca42404d199a32346c0e181b51fa1346e68c8fcb03723f8268cc1b7038a07047e74d17822655fa3e8c1c50fa1344e04f94e703e2430a688c0932b252ea615a8ba89a173f7c80c878f203d29be2878a6e9a13143c5b24d01a6d229cc1ab8a5085ff154c17f44939db63bec80c90152026124c7964cfd9e1e3d4c2978f5489271014002c4930009160e39c81e50ece0a042c1478d8f0618743c64cf7811a3bfa66dc739137625f4231961f0f21334e8a6912e99a31fbc8ce4ccd823602bcaa24cc98cea1d543994cb98b9e20ac887926293d317445534853807a40c23ffc7450ffd160e42984d1086e1e544f889ab2b7a27a229fc0ff0a7e160a002c08b000932d6082810902163c62654c7290e4212f22afc4210abd05ee29f817b2c090b6615283550fde0b62652c03d258d324e28784d38fce134a643c453057131ee2ba96ed0bf24292637cf9708c23b32632cfc7058e40625fec0a300691b963728bfd1725318e7638edf058e3b4a62fc6b71971316e2a9830698b341e4b924c538fe24274b4e4c0da14a5c925ffc7670eca1d845ff4bfda31e2e02559c5ff0c022aca55ecc0d09922ff255bc4d1098e2af2552cae7154a132455b4c51a04e3cec295902c9883083c5b8c68116291e863d08c6f19251e863d08c690996318a372cb710dca2e225b8c5f90bea2dc261ed4670bf617e45af42cd99b60b322e4c5f516c10b362e482cd1a5530e63408411190d09a6134922b0e65309e29b82e2984b3d7c8758c10982b144c54f4c13854a0d541984c11855a0c741734bcf8fce2f3a603c16b061e0b8a22cc76303c20a141c0835724261e7c49689ef08b113063c081f9070e06b499c84c12cc6013413b4c0180624b525fcc1d303b20b9a5eac74327a6494a5e1c381225241e499e4bb785aa062a5cfc0492b05136e2fd84da92270d7448942558a26185c12a4b83813620cc41788f9257104ae05e812a921f07e499c8387121d2dfe33a87f90fbd2d9636885f525392ca64058a4695f717d43688881110626c49944a718eaa57fa4dcc2ad05c5245e08c89b882bb022c0ae89b28da317d451788810bea28bc44185f5145e1b44b928a71122e2e743b78b2894e328bc51085f50b9631ea48bc5f5145e45b457d891714e217d451786d119f2481c5b24afb95f62dfc48b8a71145e17d45c186e32666301a5c1cb7f14e217d45178d1d11012dfe48b8a710bea28bc36891a717412bee2fa8a2f2639245e53885f5145e4cdc57d86d11a9e2e0c44187710ede245a57dc5f5145e4cdc51085cb16fd29c62fa8a2f11061dc4440880d22da227c99b86d114e22bea5bfc881101a1b448b6888111061eac37f877110c22dfa5c1c5f5145e4cca5bcc6290b32179c51785f51102220c3b8880d22da2de499b889f14e217d499b86d1173d29c655f8acf22de29c25bfc9171a9d2de651785f516d35c943688b9d22da22044418b29901a1dc45948b7922de2da25b9c80d01ce16325b2cc011105245e6908c1322de33f2368c7690da11e7e0f08763050a417cb2c414b829632d45f885668f3717cc48b8a47147a17c42f796c70c5219dc0278a3e8e630dfc2e5835904a1134e2be8730838f071c26946e58be22dfa352d0972a8506960d286e518cd122e2158508809f1dfc8af83f7264a06ac0e682550faa48bc22792af098610ac052804f006a48f43cd92190ea61e7a12ad32522be07340d583f710421dfc9a98567287a03cc08991691872130a128c6a503ca213c39b87670502219c50f8a17144624c44dd8715214e22fcadf825117ca2fccb7783a9074a024424581b904a92ce6429966c963311141e14b0d80da01bc006932692ff20e44bf4aff90720312576c7050b412ba637492f095b3011c09a4a2786b20e048948a29129a22ec43287b1144d25fe87f967e901f2054b73476bab3a26422fec80f07c61dac2fe843d0a2225fc24a4ac9848207d40f9813495530cfc1ba4a9f90b241fa386c7070e1a5ccc43041af8f0a1df40d74a9d885246aa537c62917a9299e3f8924c924721dc49148b9807a22e20b1c1bf02c52996ae780009347117c4d142cd8c520b32531c7ed2e5929863f6972094bb1d3c985422b8e9e08aa529c52b000127ee3ea80c493f3217496143eb88560faa47bc87711ed043e08794a493bf1f9c97949d98e7e4f723e0c44f0f8127461b28c2689830e1c26041b3836656124d9c08b2d79) (q (ReplayFast.packedGroup 6 0x21644208839109221149ba89330e2e1c9c11f8161084a2fc42c7817f22b6044c18141af853a0014424951f1126223c41c8e02800b0a7442080050f0a22343be8ded26f20a7441c884911d10016002822510b208e43998049053a224c0d7860788860ef20d7d0ab00d50016303800482c334a473087dd05ee05840d74607853a1e0c249c893077b28f451f8a4308362932002d379053a224c85588590f162e547438005171a35343ad8e49272a110c14f8d2d0e6620b40f8825d8e06179a002c29d172a224c002875b08f6120422385e6800b0a7441c8e87112221145ca8d2926f2224c42490ab10b21e2c062921f000a124c1de829f04ba0984b678dda877b17b429a85bf0779124e2f6878b092608bc10e829f260e47ec17387dd0b7a0ef2249c5ed0a6a2a942df8cb1196e088680b83a31ff1001614e88591072224c7438891108a2e5469482350442089c6968005089a0ef66588a4d148628ec5228a6714810016855829d243e025442c8839018a224c2f6884113d22124422820310ee0ef455292291a8e33f400284930746181c5998c609d0f0a745ca889321561e2c743875b1bba179c223861b1a9a12026eecddd08f53a1e14e88930bda3a1a6cec22f24092c963c58abd164a0dfc3d041c19b3a07047da81bf1fc13a3677180251e093a1e5ca8859053a211442488391082224c44790ab0f162e3474380c51c4e1f7471844ada51a12b2718c8411c613a1e14e8d2926f242ac1138d2d1cc216d490f8dc49cc3214c4f34dc5896a078e65b81e30592405a65bcdc51f452e569bc829d1126210441c8849108a42ac42c878b122e1094742858f022632dcac4844526da0a7c73046c18d821b2c5ca4e61912630447304cb790b234b41dc83d725e232da742c42517e20f4c53883b91a5937b60898dec9c7f28d451c8a3712d22932161c2c3185238fa73cc033270139d638b87270e42214c11f4e7391620dd441c8e659cca1f6c3908773067e4dd2732c8590fbe36f41a1967926e9398e1638a369cc30dd450d912e87fb19e439483fc97fb075c5fe4e57a9ea01aa729c783273e5c0a125c24b04911fee72187fa9ca3524c6544e4f9c860caa724c4432c69390e51d84d1148538b606287190fb61cac7168e2a8ff729045218a3b0ff6293263ec49718fa37061b18a729097212c6e04e3f9efe3e3c1c88f869c73011c48c4e3780ca019cacf4e359ab6379c5528c8e9c63224c33293fd06e9389e1738e269c5b0b7c11f4d859be20312002cd851ff63ca477b8ed51fee00147a54e2b81ba389e4f0837494f339dc1cf8e6684871c64395824294ef497c0b291e28bfb5afc1708de7154a0b142fe8a7514fe29ec53b965d14f10cae250832a9c3b073c0b282eb05ed386e2b783749c3339f419f92b09c074ebc65bcd4b06e9327664e8ce9193a132465b4df18e321cac1204ded90b203d440e93989b07291c35f8a4a9ae7567c0354d5b8e3a4b8a65fc71724652f6e24b8b468d931b2435f8cbe877b4a341de40f99ae603e255bc85917b52a963c58aa5156e360a6a3c41f07fd34b611092ce93d3044c6ad46abac6252a47058d4713d234b21dec8592d9e1ab41de86aa9bcf1d6c2414de59bca0e5c1d18f949bcb3fc41cc8f7a846f08dc3564d4b87124d1a11bc5551265088e11b82228a6b1c7429a4c8f89425022642c28106aa3f8a250cde7201a0e5480342c991ce1e3c6f242c389423c5478c82c31e350b1616282c91e6a0b1c7e04c3b98763c72162c2c9058a0b0c7934c5d9e523f641638fb6988b1cdca028c84987f352cb528d4698773dfc1638f648bfb30ec62e8c450bfa30fa642c7ef0a9131f65a38c8518fa17f464747d18fa2517a164cfbb1e5a0b2480344d989b2073c11392950fbd37a60e796510535368e771862f1dc935ee113829a93cf510c0b28da285df0bbc3ef872b13cd02566bd80949bcf0e641cf902081f303e478580fd1e3130a63c58955099630a26f2c39b074640421fec3fd2e0536760e08d9c98c33d5c7658f9b1e8631847cc4d7b813235ea04acd7b013a02547664de19e0a18bc7834ddf8c6a18ec8254ddd885211c26edc4bb083e33da6ead4a927f22c526e7c001047635947248e5d1882384a6c4c04d097d2cc65988b970d7e2e524f3c27313cd2d0e6c481bd038a3f22599c52f1f45055e7cb8eef1e8a3dfc7ac8f871f4e3d947cf8f6b007e02f416186810762055a598c6c920b52c965988b5116662d0c5928b910e725882598c4d10c762c7459d8b3112d22d6a6e5c0fb020e3d3a47ac81d11d10cae7d18f591f0e3e3c19588f49b8f5b1c64c4dc59ef21e3c7d8484b9096401c1d08fd8840f0a041034dc19eea3dfc1ce8f8699ef1e0c25f84bb08960ff2046c08d19ee0e7c77d492f813224ba67bc09b19ed36366c68f1c9b7f096c14d4d639ac624ba6b9c1011ae536f642c88891b5b0cec3ef4d63813a358a0e0c1c30376070468c8fbe9b43510c00b81612b1d36166d08d849b3b34646ce4da38cf61f7a68cc1b1288a34626d0c40d082a3fd26cec1bd038a3ee26c6cf170f1e3c92425c39f07463f92205c40b1095317e62f8cb69b133ef40df901c8393072401a44a189420b141638f629a8b18d431e9000884f32d421340f98206040407c8f408d871b5436686c31a89361e07d93609b0b3ff42088ff29aff211445844ad895a) (ReplayFast.packedGroup 6 0x226c44985ed05f61e2c9ba919f0f0a444c11d417f82c2226c449806b0bda42ac90f9379023255fc3c58b8d109221140028859111e222c161861b196208ecb07821f04620b840bf84b085c321044248e51097a25fcae982e285870014035811905f6223c9ac889b112617b4855921f0f162e344248aa5065501ae00281611136212441c88930f1642ac5c6806b108a0b0c44692d726f20b8472b94f9113642ac4468e5710b2212413f939685c300140b0889b10921e2c8558b8d00d64b5c9bc82c52d8e444a162caa510950b0e9bc90ab0f164dd4a7187250f0a444c96b8c8f04762af4725878b26b2170c3d087dd190a0b94614406b8f16226c8558b8d11262104424884502c20014447888b00d508ee65885e303c501ae8558e4b2156216411d861b1962178c90f81e3046254f40358e51009108ee9ac8859047634a485592d7058a315c9ac85ed00d6464402580490436088c118944705862c9464742c58f1632c42f181e3091e583c170878b193a1e846148355204a40bc3408fc284772fc41dd8dc884370b9417087db04450586b8290ab02c21e2c9bc821b2d8e0a7a10dc005053a086c41c88591b09086e14e884926f242ac00288590f1608ec2148b8d1a9a163c10d829f2a4a4e54367942e84370014855878b04762e343ad824103ea4de414e821b1a9a110c6f8912f10b2058442088392dea1e2c5c6875b048207c40fa821b1a9a110c6f8912f10b24db49ba837d11261c0c56f925f1c7d08ee14e81610f16001485593790436210441c885904761d6c16284470902520c9b68733053e07d40f887031cfa2b22162c23b053a224c2f386071bcd08ee855829d02c21e2c002937904364dd4449884110722124422823b13d2345c267423ba15617b414e878b26f2086c9ba823b2c6e0ef422684a10b7e16e4b7e423ba156487c14e878b26f2086c9ba8cb1058a34a41eb84ad2a42451411d44ad8f16086c9ba84a1083e34a467b94f9047729dc11d44a189765c0ca7c8d5a87af17b455290291f460e7c80b42c5996217b42b9842517e25534acb83bb25e2447c3568aa518fa40a210dc785053e32fa0b0c0050c9a223c14e93791092224c0b087190fb61ca4a418df119560b9408c8a9d09020464855921f05f617b48c88cb102ff397c70541618c9a0a74424884526f242ac44788590f1605845c690cf1a9a5474356939511e90586326829d10b22bfc326829d112605842f3861b0779058632690ab053a2104424888b110e223c00288590f1605843ad93871bba379ca178425088a0f5c0bf859a82c31934855829d243e00144498841109221149bc888b110e223c42c85730f4a39f40b086ad095a553469488e904360b8416285ef0ff5123e2508fa282c3216473e90ab243e4de414e81611a521aac474821b05c217f4162c61b154a0b14250848f14fd17f62b985fd269612f48a496fc91d308ec71a861b2c4e04e471990fb28851e9632690ab053a487c00288931092223c9ac8e4e8d57356cb5f925f1c3905869bc842517e20eec2c78cc9022607bc474400590ee00243d2878b000a19dc0b086ab00c2520c39487d921564de459981192a66037cac08045001a35ca599c78b000a018439087cd0f4a22446ac867702c21aac11986792dfa1ca43ec87db05ce2ccc214937b0b1e130c089808115520352599c22d00c21f643e2878b1ce62b7c2f391808f4b1e2c002867702c21aaca4187cd0c9a223c855829d10922ccc3d2943326b52cce44787cd0fb6547418347a58466018439487db1c4e011caad8d7282c321140b046ab90ee00243c5800500c21f343558d5926f242ac33b86792dfa520c39487db0e3219ec26784810852163c0898592899f1c84394872b0e321e2c5c685ed2e06133c6588aa51d591aae00286770cf25bf4a4187290e32193444790ab053a4de442487a50232163c21484812a66046403094830f9a19d433b820310b21e2c90f935b0bda472c71682df2322001ca55829f19621aac1238dd31c8238946c38ebe8f4b1934447800500c2520c39487190f4a5474a8f848116651e96002864d053a212444787a496670a7442487db1c4e468c855921f053a21243c58b8d0bda46446e245b98efa1ab4b6789332a7e55cc25f4593ad8e51aa1e0cd8d196e14bc7ce8f730f1e3e5a1ddc4252bcd08d6b13813906d2063a0d7c02d0052164a0b0c42d0df600bc2c94005ae0a1e2c855829d108a20e44208893000a058411982250472392c0d782350e4a1e0c6a68e31060638dc2d885e6860710941dd9588846b21644488733088e38620d7c8591cfa222c55b87332c660d0c1e04161853a00144208839035e058498382350f0a21643ad8bd9027d08d60d7829d1072058400287851122210442c8e7d260e2bfc9bc88451d0a34a411a8303045e147a181c29d1126212429a85ed155204e42dd87dd05cd05860d78859053a00148558841107239f444988450f1605843ad83030f06110caf1927d1a5a1ccc59b8a7103e2510400c8ddd077e179c3328e72860705843c5937921560a7414f81af000a210441c88931a9a0c0c448833f0eb62ada181c85926e2179c2d88e751ce505869bc829d10b2001457f8893108220e44228161111a3a141814235846a34b473085b9027d0c0e6948aa9182208d46968e610b7238620b0d0ab0f164de414e829f035e)))) (q (q (ReplayFast.packedGroup 6 0x7024b0c85d26011fee1d187fb1a9d251689688de925f171c69b491791ce172660e89170b922b0a48bc5f30bf62b82095c03f025504fe253813e920759dc0308902827f520c4e79301027d240e42b8e7d008e56941b6813c8fa3041c6b78ffb0fa2401247acef11c463b3a3fdc28505020e8c0128efc879b0f3403447c38ff614d43e147d78fae1f6c0624687a77e1a1a22fc45f208a3b9c22e903c807300e47d7415d9e7e3b94783810102b90e6680f8399206523a67c2839d1f19239e6f28fdf201e0e6c7c248979d5e396c3c78ec08d93570455988e31569178e36485e290973d6c7c28f231ed203bc7b6483998ae3264a9e94e708864f1a400ccff100218042ff8cd69003338c3018d068a9b44ac898854c8ff714d411f872709711e9633c86770e521c84b7f44a18942240a22fc45f1dc2116c772445f88be118481c47a18e2e1c7c13747359f663dec3c78fa489431284637428f85722ee201ccef300723b42146c28f051a00d2048ca4b146e2fa451c4039812200e44d98df92a562b1481c40918122022c77246ad99a2291a355c1011e6111267b7827d08911aa61129348830b06145384607a7521e522fec7350e762c52224c4491629178e62a8cc28b7f2bdc9c745b9885a43ba2cdc37706ea08cc173458384660b9c55444bd9582173c55a426984d248f225bd1fd26ed128622f845b1d95123e9ca94831c9111e62d692d088e7132c26a880088df011c1a18134889f018473e444b8bde0ff65268a4108f228f21ebc065058a0f321eac44725bd0f363ad82250e650d3622195f885c31f143ed87d924690ade9f08d8084bb24bc6b140e189922b02063c0e1018e38aa125c22d2d210926214850883ef290451a8a391476160c5214157849609240ab8fee83c70d341bb407d80fa28cc3a28a4c835f0b4c94a407d9496290c5208a3f079a2932002c0050232123c15b81e30f06001408c885901ca037c01e80150192031c86396fd09721ca40628889280d001615b8783094206bc331807d097a0a749ba800507aa048c1be8a39149a27b451941af80fa128415b878310b21e2c1ea81af03ee1964225829d1afe00c441c884126ea35440b3804d24fa09acb6783fd2de907de03e84a1056e12f40fb804d027204d406996f883ef1e0ca1f813882cf50fc4a284be80ff589c09b91691b1101f625082b70f0621643c583d5035e01fc21486630a1222c42c7937502260b84239816703ee01f4162826883ef51b491e41678f1601fc3318429035e14241ea8d7f11622104170846f03da11cc59a85c5056e1e0c25093750b1e044c00293791072110c6ac8859166e100c39983d702ce1f040fb825c82cf0df40b3800f031a113a1ebd4290bcd0b8615b84a10f061e2c03f8663000a15bc4b081af26f20a841ea88b1243e356456f837724be0f5a03fd70509425b1c25082b70f0600141ea878b1afe06bc458883926ea0b8422580311aa217b422184b9243617141be885900fe51b4008923d2b1e1d4c875844f982238fa170c2b70f0612843c583d5000a06bc9bc82a110b212dc2cd844f05c1166e4b08cb112360ddc5978a32896f128415b87830f160f5425b44cf8d520c2225ec2b70942354225bc8b107124dd2258c5cb17a912b66a581388953290c2e58a408943223c15b86150c3600143c5814d07aa06bc2f38adf26f235641508a33050a239a0f1c2b70c2a00140d7878b26f20a841ea8d591afe186c56f85e7029a223c0f1449394664fc452341af835e226c855444fa9ce1e0c25f921b089e01b2247c4290cc6163a225c6590b1e2c9c22684430bc5112635b8a5e87af0ddc68090091fd20e8c7c543d59126225c14e42e188f64e1c221842512e20edc25c42b7ae0a0b82100c8931cca0dda0b3c201056e059a1ded48304350cae23d801108924b22170c49305390b0e3b087651575093e32c83d4847715bc1bb421f8bee28f210dc7190e5211f20bfc7190e5212120b0c2851465056619f837682af093c7e6408d8b5a17a2035c2ad05c90016046816100d6019c00288591136212490f815726b62bfc3ed82e3045209fa0abc16100d6019c44d93791126210441c8849108a001442c878b02fe1e0c221815906fa223c593858f0226086c0ab821f27aa100ca7c8b36843f457473e8ad882af1e0c42c84431b924de4033921b29f2055a10dc78310b2110c10d875b00ca0b14399821f03e208ec3818adf1b8e0b0a162c7db0fb252fa161c4430436130c201915d26da38fa11dc78310b2110c6e4806524365c0ca208da11c6e344c12e41598f062104422885908863724033889b112620e4424875b0f164dd465785e704765474254815910b2087c8898eab295609da0acc8450f164dd444d90cf0d5a547442088591b92212441c815911e908ee2218e372906510425b4157a6f21d6c42c93d51cfa055c75d90df15b1055e3ad822302ae4acc8a6417f9136124a0acc1ef14ee08f20abc18f02ca088c00b801302b21f7a035c06b011b5c1414e406b82c2001410188590f16211444d88491072210444990ab26f22e340358119122e0becabf921f0bda05fc11d888d0586315c16295392c1e087c1189113228a091c552815714f2372c046897f21fe1cccb798cb1208e3f549b08fc485870464abf8841107212e425d871d0e52012c22594f912fe43fc95980188477) (q (ReplayFast.packedGroup 6 0x4bc0e041db812a240440a81570ae221c4449858b157604ec09787230f1625fc2c483bd0fbe070422183f108fa5624429812f03b6239a0e0c5c915fe2af20abc1570f1622b430e86190895055e09d87230f1625fc2c58abb0a9e0254480881502ae07040fb83bd00c258220fbc7df1cfa11ba0e0d08718ae16642ac85550a9e20542c585890a72424c2e083bb08a21ed41e081c104ba2a941e64157912604ec2c58abb0aaa153c04a88150c4a4c9444985ef02ae224c124415795762404391878b12fe0ef43ef8157056a18942f7835310720d341c78a4f15fe28d4164895a82af0ad4312857310720d340b78b24812b1e2c0fb809500ab144cb1b85bb0b7a0154394885b12fe2eea04ac09503ee186407cc78b115902561e987f703ee144c42d80950b7658dc3948055177502562c58abb02760f4c0a688930fee07dc843851302ae20542c485ef0aaa156442d8aa501f20254026840b1cfa258409a440b800246042978db081f343a4b6589612b5102560598035036203e404a8573078228ec5278a4308160e6c2e98c0c87a71fdc0fb851310b617048c8845308a22eea1e6c0f91592102a199c961027107de3c581f706660f341e9444993d2574c25f43d3ae5e22b2199c13b02ae0f342c58abb196246043c588ad0a720dd415f83331c862ad21e6c58b157607dc992815706e7224c170ca4f1482290c2fa82499476293c5208a470ec608d64058c8c83ef162c55d8157027607dc658814d196e0886552822083ef224c312814d154a1724685873507463fea0abc13b0f16055c5df918b03ed055e0a6813b08f64e1c5fa93710b121e2c0ab84432d7625c43c681f78eae22b20abc15702762fd42c4832b077a20543c5897f2cd604ec2c58abb049211ec1bb83751bce4bc4222948082af04ec04a88930c4a1f4209dc78b12fe20542c4813b01564dec843815712064b440f6d5471159055e2c58abb0f16162409d937b210e34c44bf909103da05340ab87db0e561c840fb82e7046643aca738271046a0a8e56f947c846b0dac449838f184907de0ab878b0b1204ec9bd908703ee0dec56f82331cd636d47318e2483ef055c39587db0f16162409d937b210e13142b9889300c20dc4597835082af1e2c2c4813b1a6211dc9bd846b0156055c45688590f0604fa0abc2350f16162409d937b1a6211dc23580ab102a215c1b5889303ee04fc3c384a3094e055a11ac78b0b1204ec9bd90871a6211ac23b80ab098a022409f84a7046a1e0c4564235829a224c5994157871e446209fc049079904ee2c58abb0b121e2c09f815702761c6433a87db290605fc173847109fe00ac84382351aa904ee0ab813f0f1625fc2c58abb102a1624151836b027604e484384fe8547055c3c58815027e22b419982a315c212b2151c6192a6204e209dc13b10e20dacb6181390a26111c42995890909055e3c5897f102a16240ab87190fa61f6c3ec948302fe11c427f80a505c2156491a4157829a04fc3c584c50b1214e4151850909fe0294244908702ae22b456f83332a8e0df452186a50ff629e20abc14d102a224c0ab8b3285470afc0a6878b0ae614e41a982a3115a5b2456f83331482293428787370e3626747a88f4907463d32199c5530cc90a8e0a6878b098a224c0c58ae1166507de40a85531a05062e40a81578a9e340a09fc78b12fe162c55d88150b1202240fb813f0a1213fc01580a5210e4c9409c962722920cfc1e99547288622b4891836d03161c840009121146a285422481570a5e36920c5d08702721e2c19f9547068605344bf90f111cd04fe1b981f70f1625fc40a813f06ea2aa44b0834318b504fe0fb8089029a1e2c4bf881510e2224c0c59087088604e4242833f027e239a0c5c87106e607dc3c5897f0b162aec40a921505462b8409c962712c20db48a3818b06061212151c8930f1625fc044881506e6048c1a985ef0a9e43c44b082a3149e28e41c08c59066507de3c581f7115a0dd4124972f09fd09263c588ad2d925a8c30e844a83ef02243c5887103ee48ac53b80a5095609241b9923d13f2123c1b841f7912621c40a6878b098a205457b84ff210e07dc59942e18e521c8426182e083ef1e2c27f808912fe17bc2a78559093a129c91a82e10e660d041b881ef03ed2bde4498871029a1e2c4bf84c506e62bdc8438b2716672ccc473ca411486293c2fa88e6966715cc597c37d164b29045218a4f0bea2c92593c443011213142b985ef094e43c4399834106e24e540b78b2495ef13143c58af715c2172447385c90ae60df4592ca43149e303457fca410b8e290a57bc54f21261892570d087167a13fa261c55b0985102e7a58f291fee102c7fe4ac9874635747ae963f1df5076e19d83710466019c01a82fd03b5268e08c935b06de137a396ceb3134635e219ecca70cea19dca4294790b8e0cf238dc8670fda480a00ac84102324d6c06f82df002a56240bf8aff0e361cb42424373a90605fa0c3c18706e52b16a4094410a2a15c255ed04520061e3c8254abb908a584255acf3d133a3d523e8c78b115e17244228d0b0e6a0e8c3e84ab3867e166a352ced71e9a3cac3528ef894f33bc47908f491d9e1a963528cee94ef02946a6413d90ae0db409e49ed855a0dc24f4c4bb2402273e3948721097d25fe43688411161113e20f83fa827b113c09e41c19a32) (ReplayFast.packedGroup 6 0x89c53883db0302144c2dd9637190e0d1a0c0caa50b92411481c852f1e7d00e60978055002a509c0ed881510ae0314044824b0fee16243c5829b048e06040c9967505a6214c1a392ad0071064e02a8181102a215c0628c108303162c02a801503b6205442b808915761fdc2c4818103261364956925a8303015440a812f002a509c0ed8857018a0dc461b884907f902262c5858900aa04bc00a875715760604116822714e202220c0c58b00aa2aec3ab88150b12215c09780150f16096c89181cf2c1e06bc19581ed030248bc5bf41ed825e1e2c00a80550b162aec42b85890eae096c891960f26e207b41b881f928760e1c6f4425b811250e4299801129025a3a0f6cd7b053629c4116808883b721cc02a418ba452096a0aed33b2c06165a09fc33b027e0dc2044c18b090500e62e48aa50072117c0ae8da31bc2562c6fc89b280ab01543c581ed00aa04bc00a878b115a223413088ad1036223c4bf81db09761544044426185a20984a7b41db807a22b44468859089102260448dad06e9015609780150f16076c2898341045e089c116897f115a22c46bf869110361864732930500aa5b0c2f685b3290212021a0c0150f160dec1bb8263102a25d2199c7850dfa4dc2131c6f52a52466c2cb408b9686405c7828ee31f8a411c81b8f3d0116104408182c72a0d096613a837483171114b70412f8f160054214944f26fe110c199875704b2551c1cc848f10ae04bc25390f11b3a1ccc1a08371031622ba097c78b002a10a4a27937f088604bc199875704b2551c1cc885705ba2a740e7912310e622bc40a8ac5090a08b429984a30939096642b847704b2098c39943998dea4f1c99d43338f160054214944f03da1e2c00a842926fe513c22188ad11121874235829b260e0dda100c7372b921292097c78b002a10a49bf944f0886122422a80b10a72154c2ae85590226156c8e18a9d05ba07240d886b1039e11bc42b875722460804aa3848f276a340c24e8203043a08b424f80c510e6421c19980c9109628dc6318a4301260e640a186c1025d127614d8dbf2151123e3fb85968403080423bc29b06da11ac1c7446f88de1e2c00a842903da513a237c55b0ab21e2c00a842926fe513c2218201053622b4235c859111a3672100c261215104fe146838e802b1e2c00a813f0f8a1f6c3ec87210f9a520c439824f115a356423585e70c324c1464b82010bda54cc2c18d1a88d700543c5824f0b16162443988ad027e1f1433b87190f9a1c843ec872b0b8a0d4c262937d08d6556c2f385ed11220804554823f030600d4274914b17fe1e2c526873710ce287c4dd92450f2111ae00a878b10e622b409f872908b33fb42f3444b8b86114c9084427a60a179a20ec8730bd90fa66028a3c827f04fc00a878b049d09a646180271276258c1d891e907d1058605e8c2e827f210400a8873102a17b42f3885b0a2604fcb6486190402258473e837510a620b409a413f8f1641f400ac13f002a1e2c45880610cee1e2c33a86f31662058472e413f827e00543c582378a2622bc4bf906f1b7a49fa09fc269046e10b409f80150f16584401786fb08171e2c5258a4114862bfc491840b147a187497d440b899617cc85191c087fb189452180c9147a28dc2658c3b18ca34fa134c0150e2108de0a6813f002a1c4411b861d264a290c57f8d83196e377c8234237802a04fc3888269046e290c57f8a3d1b06132c8234269911e29045218aff147a17cc55e413f885200543c585972a523cdc08c8c01023e044c57f844308aa12240a680150f1614e445788b110b21e0caa38757027e0df413488f50d4a1fec521409b81362482067c7dd019d0fc62e88a668203040421343d38b8e34221e6c4090a7d0f062e68c5287771ce422c43738bb610721a6c60111c50cf61ac972685ff029c2df40d181a211ba164ce51139d09260808d568443161c40741f783a22eda0e0c6630b3906863e789fa830b1bb40c241698ece5b520abc3872c9104f63aa868c8277207c359412f918e234c02e958b007642e477540a59482291c5278a4d014a03265208a4f0bea290a052c80b2545025652685d514850056424814d012a00543918815018a1e2c2c58abb23020ef4a999191067900563c5801509fe421c2c48815012a162c55d93110a1202949928373196222b442c85392a6625fc24491cb2a5e374c6f78e0b0342365200ac09526221e2c4bf858b102a162400a80ab26f6268c84380df0fae22b456f80c928fa2a7a00ac0950b162aec2c48014812b055c04a813b102a162c3c58abb12fe1c8c097804702d2582409e805515be3a54b139181246104f6023813d00c2144c0fb4169902a0ef459e966a825f04ec391878b12fe162c55d8157012a240440a8589025e07044568249196232dc110954705921f7428b855113d2394c64c93490d5245a4135823302d10b26aa391811b7a46043c1939708920dd2110ccb1044109263c581c1115a04ec3918157012a0ef41249397243509260e08157025e076e51e8a41148617cc1fe41c182ae025409d81db0aa20b24449858b157604ec0ab81c083b7055c04a813b03b6156c12482c98976027c9b7953c8493076c449858b15760254480813b02ae04bc3c5897f0492172444b424991261c8c40a82ff122d076e09d88930b162aec0ab812f03b60704a1e82e08383))) (q (ReplayFast.packedGroup 6 0x13e42798034843b06fc61c41f9a08a18f482441ed85e25baa0d7c1af0c6e3eaa0edc85b22d50726315862f0c5a3e820d7c6390c76410a0d2c62b0c5e3e220d1cf8d0c7240b20c9ca39149628cc1c08f91266d061e5228a4b0d72291a036c5d50ba6332a025d4e700da582c02584be830b0b1c1058bb083030004230845b1ae105769e49079266d04fe08f918881f310b421487a8811310a4aee407b800210442028ea6807300e400a889f1491015669d83cb197500e602a80890b1200e4a4b87db0b1603e409f9191121654cc422884900f6166c0bf8fda827f03e401c8001104a005456f88451092053475f8e6b1c1607140838023030e0a8c01c40f980aa02242c480390e421cac3ed87190f8a162c40a85e70bda22645278845027e23641a9872b0fb60d441be86750cee2bac57288d515c5025600381851ba5015601c805501f202242c4858b12162114424809500f503e62f685c50072022402a8899149e1624a4b87210e521cac3ed87190cee1f142c5881506a615cc4228849027e057446c85ef0c2e0d441be81930c7e13143d48d1b2346060407c884309be0b9a0c9c9c1137e22ec82c919520f645b467c413f86ee0dd409f87a908ea13e411f8183006901562f3803915be05347058023011200042c4858b104a0054422884911323afc735807b038a041c02a8187a34630e4712407b8e421c6409f87a9262251f202aca4f01120d4c02a807a830b03f405e925c82bb205446c9304814b254cada40398112227c044815d0072162c40a8589014a144c4ba818181f20dea052c0891132057440a80890072162c2c480f906f625d42a8865b01490576044889f011200e42c58589027f0ddc07cc295239100e601c8899011100e6044889f007203e442089fe81f3096401cc089113e022401c813f01f22e0403dc58b0b120d4c5c382ed142e41640ae8b610ef2469c5c2880b22c632441be8b2303f24484137807b034600d20aec8f722da46541c18b850a822c8a07cc089027e0d4c02a850f0ae62b7c5c880f916c61fb498d8181143a2d444ca8531078a0f2c3478b8a80ab17d402a91a703020574b6d864910162d520aecba103262d6a02ac5c700a904fe1a9889f17122e4c09f850f0ae62e9c3f682ed143a285c4ca91750a622f7c0d74039834a022444f8039170221442c5858906a615cc07c81851962057207ccadf01f22e4201cc353030e00e45c38b6116820bb48d38381142e28945c240398ede23dc56f8b8700722d020c3c3530392171c2fa850f03b6061c3248b3a83b72d242818b5a8393171c0c080558c4a179c02a41a58112227c0448353034a2e4c09f8b890ae6143c5d387ed263628744ca8531035f0f145b7868f03022e6c1f88b5c834b0d4c5c9813f17122f7c4d88a2126362e9a02ac5730bea400c424805483271da411a4187866a0e042fa8afb0a8a28a42d088bb0e1d05761a9850f02ba1fb498d8a1d142e265482c8531078a1a3c0c3838122c6064c8d38d388327326c1e58ce8830f26bc634415d997a32546768779234e350c33887691016061c69e86f70e921ba40ae87a909de00d20c3c50f0fe20f2c39f83c10f7e14c41978b39132d06163a6818119da337463a85cf26360e0450b905922c633ac32d87750dc60694abf84f90f510606422818080731fb41768381007106063a68c7682bb06140c3413f8baa24ba097c37f2c3503e68aa8865142e45d482c8a0281631da42664089802a292202ad01b07460e5c32088bd0da100e6386894a801f003c98640158f16005401c86770cea00041e28055284e02242dc89c910e6086c12580b11c1e12842f140b180020f1410d86750cee2cc43968ebe8113005401c80550b120224058824b0f16018414d86750cee477ca138539109221cc07c91a9059103e633b867907f62a9400083c529763acc7568e671ae2381c74f81c5020e11840118268816300041e287290e3221cc23e40898f1600e433a80150cee16248ef805500020f148d1872901f2022412585ed2b5a32c475f8ead1aea433422e8aa6811300041e287290e32346c23e96b708b1015601c80150f16015404480611126098a044c015016210a401c878b289e015430e91c32a8e00041e291a30fb61c64458858b153a02242138471045a137c045c2e706f5022655495331ad901563c580150852513c01c80b100020f148d187210e521cac3ed871901f201841cc94d70536072443984711346539c173926904ed00e601c8055002a1e2c04488932a8e0e340ae40898f1622bc044858b0072076c55d9325210e0b82044c1db011100e60ed80390116186402a8857025e00543c5813f04960604a94826302ba080c117821d048e1e1439991d3154a2bfc746418180aa224c045413f8f16005402a80390116076c30c8857025e1d5c1998533090611ec4bf88930772098ca40840b2ca9022e0ed80390aae015442b812f002a1e2c062813f040608bc1168227030222bc42288490b12162c89183db051a2384552808b1476174c5214181890611ec4bf88af108a0ee42129588827f005402a885703b600e42ab878b0dea098c2c4829b0fee43c42a78181027e064c46689ec827f340c09f419392c227b20c0c62500731e2c0ed8039046e290c52583e9148100e602a8893102a015442b858b018a1fdc2c481db002a04bc0448abb0072) (q (ReplayFast.packedGroup 6 0x97441287210cee0c741ba890b244e28d425a967b056e460475f8e2522c20872031c7d900020f1444d88a511421f3439087290e561f6c38c87c50c8e018c24085230ee602f41f6808b0d6a5164927823f0266074ca9b84b924ae04063e687d90ace1c8439587db0cee04041838273002504063e687d90ace293c390867706fa0e3ca06819506021eec20c8aca817b0c7c18e85cc80c7018c45086470c521f6c2cd87cd0e5602f4183825f06a102f61f6808b04661f6c2cd8101104a00041e287290fb22acc1c385c324a2326429180bd139e097422a88c10809018e423891d11420dd433d81f70c8e18a439587db0b720d4412f81050fb21f3439587db06a2097c2b58847104a000439087d30f8a0c7c8db813305de148c62b84550912142403184130a5636922dcc8a106ea191c3ec8729067e170c291833f0b711a4600083c529391a3e0998374878f0184a9c87210e32440c3d483c711591a36a9e82c88ce308cc29b465b8fb619d433d865a8cdf1f6c33a867b0bda196e0308873184d19266fa8dff1abe3104707462783a6189a31bc7db0cea19ec030889f0a6e5164313c2e301b90c2e439808c82f30fb4981817907d502f60da8624812b001c00086770cf23ad46f78e251cd6374c20781bd061602f447980951d3614e4aab8ea28acb2ecc13f455988ea1a6206dd1cb0bce036c1e3c88f0ab1036e1f687cd0fb222b437786f12bca15b43138ca90102036c4fa43798e561f6c38c867701ae42fc1f58bf903a604cc1bc417b8fb21f3412f856b299e00041e287210e5219d4a4e84b90832315c6868ccf078e516c2b280b51b22365c6c78d7d02f6364a106c20d00c21402318c72b0fb6223c1a8859a8217042c0848dfc8c5b19e433b89cf08020d345af462b890e2f5a312d3511c8d182600083c50e521c6424287d90b76228425a843e8beb14ac6da41338e5219ec33c81332bb1173650d837a8b832c3403085ea82c7243449d81628b7f086c25a434d8aca0d346cb45bda3f2142207fce0901fe36ea284c00700020f14a5d96871d5219f428441f7846607da209c1c303760ecc71444058a2e104c2028ea08a2f16f428b8ea88b7b000401389790a5636dc6d895f11b5d022e3ed86750cf614dc04545b98e421ca43e9837b05ea0f5a043c001010e3aa20dac1bb036a38422dbc3a31cd5167673f8243123516560658ad88b175b0405990cb2bbd162664187db0cea19ec173823325ba063222bc45700ca17a445586192a71160e68e81e2880f1c8438c840681fb160c6fe80fd1b75160e07d81071b8515862db93348ab3207487b450384ea1792209c4130a05101e2ac84068abb00041e296092cee086a203c0f90b290f9e20383e712ba13822adc47528dd155e202840f1d41061622e81848aab19dc42d844d2699005600a8004819b43841fd401381ea004c06693f48aa720149ef88328aa300c437c42b7856e37ea2a7c249247104fe424813e8a7f273c1fd45338dba5072298c74b10ae14c2071c0e501c600a4aae41038206041c35541039f06040c79045318f3a14a60558b9e868b144c2b4856b103e41a2124c26d291a539a11cc85d068904161248104844b089411c8732899f133cb75451d800210fe6da852b1d690ff611689cd07fa5a82082c105087e03fc7854101820232d428e45238bca22842f5451d9f02040c0838f1e8a2f231cb4389891e1254b42488f028a135664545840f2075140e204840f2069013e33b804e8623521c072935b06225bea27fc06109fd07c60f8922e857b0af44aa44ff83e61d6465f8d5b0e650af63148c29186507f61ba837b13c207f43ed82bd19a513e63bd8c1e894f129c63f44f38bee132ca6344efac5628aa052c385014a586a274c27d040113663b2911c899b0f744e344c382d61b4a256c4ad0c0217fc66a44ad99c2180c682404b8ef2539c90e804a89371d9435f856087c70f8c4c089db093624d428e41c9901a17fc0e444ab932a2eaa253c9b1145e2cb2251c9bd2e2112869ed879500b210c4b32449faaae12ea24ecc3f1a91123e304823e87df0fbc37389c689171f8c41744838b620c9a23ec1951ebd0de611f837888ef2014635446f82462782128c37f04a111ae4a98a3118d5118635f8d6a88b3204c3fc93d885471fd415144498702148c441439792a6288c25242b186ea0ddc158817d05cd06be1cb81ae888b177c4ab43c1856a50721cbc3c120160e8c7f5435d86ba18ac1cb443f8492041478f442780020f1468d41ff83fe015a212c7db232e0ba21f8c57507e1102e69194d707fb075c42643f18afa32b211ac23506b237021f6c7c50f9a21321cbc39720050fa625c960709750c9e40b832687830e841cf8fde87731e9c4564399910a10fc29385291e650e5e80086391ef50d768018fff0c663de21a0c38522010cee223844d09fd0cce41f88370fbd0cbe5418b0306ba2a62195c0ab1c950c9e01e88d6864b0fb45f742f1900a4eb441841c98ec632320d2c1a503910b8663d8a3e85a728dc1b08a3285a3171c2c682c792ca4d5a151c2a506aa27f2146c1d1064d09a6925848a84c7205c6814261873e0e54638883284b71fb42a4423786b228e211ad613169108be3a2866e83f30c94191822e839307240fc86330c6a41020e4cfa91f5e18c47d141af91d23dea0d2c1c9035d068e0d281a2845f) (ReplayFast.packedGroup 6 0x1e9c205889104060bd48ab80c323f2100c03a91f7021907e6af480bc813b02740fc86910002147431c83ae858730841d08e70840323ac30f41f984ba1f3439587db0f8a07e40308873069e227c423840b05de0c8c07241f980c6179c3ec804504ba083404e84c50e561f6c0fc834f05de246c6f8827907721e9c30d8677149a292439b82c30f2a27c445d971883f3018c2f685e70fb2011412e820d0b8a131433b835303f209e41dc87a70c36293452482c3040107e6058888f20fa07e41c9c72b0e3251941c940b18e561f6c38c8351091e078a04ec0b10a3a46440318adf113e211c04e42d391324f4212ec25d29120b4a284c527075f14bc6d942d384ba00041e2821b00c60cf212ec25d00c60ebc42382d289e316b400083c50e521c64aad85e500c2109c42195a485a7533c2d683b525121f6caad806106460ba416943af84ba018c1d784f10fb60cf421385432bde0ba40308bad05dd13c600083c50d22499c272c3a105dd0ebe03180010cea19ec571833d084e07dc532884705ed097612e80630162211c1d7801b80020f1439486750e3219ec25e8bb3232e120400d44bda5121cac3ed834f00020f1433a82e91a020184a8a94a914ca51c21fecc4f1abd0ebe031887304ba17b4213822d23d902c639587db108e02c41a782ef00c60274549889f213d02c642380630f9a1f643ed87c506a621cc2f387730bde018c33a8677013a2b8c5728aeb11321fc439e80b1149d0cf6000867520990cbe00083c50f9a1ca438c87c5084e210c5b683fc865736046c8863d1b250c8e00083c50e3219ec0e892f684bb211c3b680630e421cac3ed809d299e097443988ad0bda223c18e81fc84bb0d3c17783b301cb1cac3ed871905d208f4680409d80c6000433a867728f20bda041c0231c0e02746fd406380c6020c12e83ed07d600bc17d80e484bb039408b82fb010503963ec8001078a020c03187290e321974450889b0ca216ec072848504b90c065298db481cb1ca43ec85bb04be0cac06184e508061b2420c87b91d79020e031830101ca0fb445086510cba1f6439485c307d6074c28491cb09ca030c04a808308321ee2072c30100c653b400083c50e521f6439587db0e32039445086510cba170c24294d1096a0d3c2ce40e5a9da045c395871901560394a6880df09be0c8c00684f114d50c560008eb70a5636da180c0630cba14743ec87290ca2170c44d88a100020f1438c867706020c548c295c5010612f436491870f7101d62ab800080c701d41f688a528b20cbc17d832f00ea226c45288a107da018c3ed82e529420cf41218e8904fd0cf61f687db05ca52846638a4f249e1ad40238001078a1ca439586750cee29fc5408a87150654d46b987f10ed209e41d7432f80ea018c197851702160cf2291c419147d0cf600083c50e521c6424088a10c52101419e9191096a382c1cfc39f1cd50cf6394833c8a2f1f6c17186750cf61592197c32f114a1f343e987c506210cbe39580630fb60d3c03a889b149e0fb4452924f11420b9417794a11a02331c12185170fb60b94395834f00020f1439486750cee34846b9951517b60cbc54383950b8a1fc4102451780ca0c021e6ce091b760f34702440580020f146ff93ff1ad223446f14173848600041e287290e32120433a93ff1c2e2a9c53a817314a901d64238075123a521a18fcdff021239ea04fc001078a36aa03ac09f076601d2180c8a10fb21ca418f830080eb228403182ef00020f14394871909021f6c1748243000219d403a8af507962aba04fc3b3080a211c0828063013d0e6600083c50731027e4528001078a209438c809f03aa02a48898e4b0bb2164409c409f84be001c0cc86290f9a1c843ec872b0fa61c6433b86790f8a54d411e802d0056027cb04855d02a21154323805f0a7e145a202c847114a228403183b305de1cac3ed834f000219d433b82e9065e2f6ca8a86b705ef532475c42ef800239ec2958da882a30bcc1774063914a018c17b83ed28b20bec03182f707da13ec00083c50e521c640a884811142101428441bb8c4a4d440dd8e148a1346448e584b50129101638c8001078a1ca4240833d8fb20c7e32385c30a450bdea68806281ff2cac07f415180c6226c45294d107da516492781b30c8e05420d9c001078a1ca4a828d7282a30fb4a2e87cd0f8a0ff40a881b28217042c54d8e0882a31f6439485c30f9a1c8433a81510ace12e415bc6c91c1a52b473641b3a3962f5a0ccc001081a103c7544105a2c253c2001c001118623148ed891f033206cc0018e1f2a963582031c001078a229445087cd0e521f6c38c87c500c6468c1fe848105ee0b9c1ba82b71142191c082852285ef00041e287290e3222943e687c500c60ff4240889b149e228433a82f70602048c28e8181096a2a9c557890b067a160217bc063108e00041e287290e3222943e687c507fa120445086470a462474082c7db0f8a1f643e6868f0ee5018e00083c51136293c450872b0e32018c335821b0bde0414180831f07da022c35a823f29420da4202880b0ed2465451689db0d3e0654390872b0fb60bdc5eb838f204609c2202c7db0cea19dc577896f15f90c7e450810501790c0628e91910969041600083c500c6086c45087db020a166c15bc90b04bb12d428e410580c62284423867b03ee00041e2821b2a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d603188730e321c843d48507003d018e422801e80830d3451e403f9092007e00083c500c601d41f6801f007e025405583eb008203b2055c7db005e189a020c03f003e01d41f680950c6e010204ac03f003e01d41f6806300020f143948719012a0bec017945d07d61204055409580ea0fb404a80d7007e1cac1f581cd0ab21c6427d823f260621cc03183770d0622b204ac873007e007c020c06300020f14394871928ba454201fc01f00ea0fb40318001078a1cac3ed8719007e010417294a1012a52241f593030856035c015953508e1025603a804107da1f6c17294a1198e1ad43958719012a131498180d70ab208f400083c50cea19dc53f8a81150629443f892672b9a17f43b0820b0d0d025600f803f299e01d402080630d2213c45024041807e007c03a83ed00c6000402094890d22036421f404190e6556c2f685e7299e11d41bc403f80ea0fb403187db007e0b94a508cc714f900fe00f807507da1ad4031803f06a60fb435a8001078a1f6c38c8677008213141f59303085600ac5fc84712cee2b945738a7d00c21d846228aea808300041e2821b067900fe3ed867510e6556c57185e715d625bc347401f80ea0fb405c80d704fe018c03a83ed007e02e41f581cd03a64c0c0208001078a1c64015842b08e200bc00f84df00ea02e404a869101b30fb406b86391cd20e8c72a409580ea0fb405c80d7007e51f2020d1910406018456f8e6b1bde02547128e41239603bc6da401f80020f1401f87190172018c03a930307da0fac015842b08e2074c01780d909be018c03a83ed007e02e41f581d3260603640e680d723221f3439087d90e560ee400f8893162609c40bc8041062a159c37240d9a322018456f851d2396025205cc03f00c6027600083c501d900fe04e803f017201d43ed83ed07d6074c17181cd215a2f5a05cc07507da018c05c80d91d12042e03080db80020f14394871922a1036603a80b9007e02743ed86750cf62ecc060c2e3215a4a4a05cc03f00ea09fa01fc67700c601d41f686b50b8a0d4c04e8873007e1314981872b01ae1c6427d8559047e02e41f592150fb2472c02285e70186186c52782e1149102e65758a5b15ca2b9c3a292630ec2501201fc07510e60fb4031803f0f46516419785ec807f21cc0318001078a1ca438c915100ea027443980b906f60afc1f684fb0376020c0cc810b104a539c06d94cf065623244a380d90332231c46f88c911fe17bc43985c50e56534c01f898d06ee078c194837d111e04b40948a4f16f210f406090ae81b701d404e80b907da13ec0dd80830332042c03180010cea2b8c52d88c71312036c7038dfb050a0f2c27140db8332537a06cc3191bf902e606c8075013a0fb427d8199010606ec3958719047e02e4a67887300c6036a06cc1990106027403a83ed09f606ec3958719047e02e4101810b00c603647038dd91bf638248568dbb2c02262447e87c50f9a01d4439810b00c61f4c2f685e7062211542cc878b02560a2c26e8d81048e122491c40d98332534c43985e70b320dd419488c911fe04b205cc075013a042c41288c9128e241c05c82bf0632051c6fe40b980ea042c46489a50cee0fb44128679215a537c70483cd2b3214e4aab409d8b8a01d408583ed00c600041e2872b0fb619d438c867707660b94a508cc7013a0fac98180d70ab206c4134823d08aa1a445288a7f27860f2468895cc813b01d413f807507da3a2403a83ed0f4609e43ed82e52942331c35a810b00c6018420586910332008c88594d3013a02e406c88e5118606f4692440b8cea19dc6238c491896476462643b380ea0fb4395871910e60ecc1f580d70ab2074c11f83b980ea022c1f643b390e6018c00083c50e521c641d99150857b381ca3082bc87671f6c3e287d90f9a01d443980630bce1dcc1f686750cf618c41dc867107650ee63d188ac876701d43488023033206ec1d98001078a442c2959267074639a21d9c0750216537c34843999bea52a4a078b1484bb00047058ead1bde35d422e88d082c751c4620809c821b090c00086750c9103b610d80aba9120cf204ece210c7a387a03ad5110d22211c086809d04ba04140318001078a1ca438c80750156121419e83af01da0c8c0b18df081db211c3e686750f8a090c0768dcf0f4e102a076c243108e02f61d081f881570434031810504ba027412f80ab0e3201d448488472cee0ecc06184030e561f6c33a871905d208f41cc80ed03aa0ee43d3829f075e300c532951480eb211c00083c50e521c6403a8485017a227c19e9245075d02f642380bd00eb59dc0308074882700041e287cd0fb21f4c33a87c503a20b544f340bd80020f143948719090a211c19e83af017a058e3d3924480eb008c33d80ab04be5adc0fb96771c96030c1018455080601d407683af00020f1433a92670826230c532816315ea175471243af9d7e18e475c40ed8cea2b8c5638a6501d90436348809d04ba57a433a8847021a0184439889f0646535c2728dce83f3000433a8d691c2e2dc4741410d8046027412e95e9020a018c3e687c5021a07e43d3840b0766090a0fcc063020a097404e8023021a211caf4872b0cea1c6412083231b9e211c191955b03f20e8473d86331d0107e633a8ae319022994741410d908e57a43e687210cee19ec3e285ed2ab611540fc91a30772) (q (ReplayFast.packedGroup 6 0x1a2019d1cb00c65344323807500d2315c22a87d90f9a15ac07f81bb0106066431487210fb61f4c33b86790f8a122492a9557246e00cc24385bd116e5a1c23f88ed1c0e3734754867d02c101a63ec87cd0ad61f6c3e287730cee19e403440758fb21f343ed87c50ee61702036c6470e561f6c03a91a32d6e08b41bd81e300da0bd417340758c8e1f343ec87db0f8a0204057825f0ee617ac22a87db04be04140cc86290e421c642cd80b90f161ea444e808b040608cc06a8c571932122412381bb010601d48f2828b18b903563ed87c50fb21f343b989cf1182159c15b40b98e561f6c1a8800d071222a2057c0810f9a1f6c0538ab3060d029e323806c8103020c0828647001a1c8433a87190cee19ec0fb808128b602d405385db015e1ea4a9194c3005a56941b48138815f1f34006872111524b4444840a784be066400680010f9a1c843ec87d30cee19e43e2953d1c9658244e7802d00560fec3428151083257cc8fc925d295e027e2958dd08103191c2e2800d0f9a1c8439487d90e561f6c33a87190cee1f143b9806d05f202043d4889d2a46293c21082f50ace12e41a882490a9e027c1a6832516c22dac5be8b5e810300343e6872111520bd4448407591865a1c4728e071b6233ec6f5406d8fb61f143ec87cd0ee619dc33c80d50ad60204034c9cf08021064316800880ab0b5c1c9400d80ea0154334800c80ab029c02a8069015e00041e2821b0e3224241f6800d01be39fc73580b9072206740eb87a31d1610848b894fb234a32a444d865500d9037e39487d9029a59cc25a40b99cfe39ac1ce8e5880d302bc423800d00aa1c64484811b2ce200041e2821b001a1c8439487d90e321ea403a80690caa00848c040afa706003202ac055014f44540064055801a1f343e28055015e029c141884c814f003402a8ccd01d20faa02ac7cd0f8a02e442694d100aa1f343e280b9109a00041e2800d023659a410d80ad0496029c85d40b9801a01540ce80312ce101563e687c500aa2134a688055001a4e0c00083c504361c6439087a900d201bc8c04075829a003202ac00d00aa04540a6800d114a493c0a4405580ea015400688470fb619d433d82e717f20634119814d014f003432a860880eb015400688470cc2029c5e28074814f19842c48075884e19ba02ac847001a52849c194b300020f1410d805500de1cac38c823f00020f1410d8e591cd638947568d75030a36d2037c5090001015600680a71c9601bc06f919100c212d4940403f873e39fa00fc0011c2e1a04741400d80aa00fc3ed800d02160b8c00f80b90232073c54e86750cf62ecc38c8103121201d442282fb00020f14a5d87290e3212148c88cb11c163afc7358ead1aea37bc08381c508ba3442085c0b9215a042a081c01f017201d401f8055001a040a095c12b038a06e4717412b9cde06dc722412980023a0c6b48de308223442085c055007e4a4a081c1190fb619d433d935b05c62ecc0e79197153a042a076c6750cee29fc5408a8728f6476454140df800219d453f83cb14e902e601f8055001a1b3c66387db05ce28da03ac01f00020f142c386590cc6228444d864d043601d202ac00d007e09fa006c01f00720154424800d2a724a4a006c055001a007c01c8001078a1ca438c80b9077a05fc421822d0f4e198c9bc82a08173003433b8679003e00e4b7e8055109221140e0807b017242ac9bc80ed2346092c06f40ed80c2227c15040df8fb60b9c000837506f6242c1018adf1c163ab40818d751686008c9b940b980aa007c0e0800d0072228444d864d00eb1e94036c7290fb216ec25a86c91d79018e33a867b046602e202ac01f007201d402a8429274e007c4248063000214bc6d38d9e80c7003400f884928f90156031800d00ea007c01c884900aa01b205cc2df0321015608c91d528fa1c6439087a900020f14a5d821b0cea19ec855937900aa54cc03093cd25ee06ec26f81811baa02e431d81431a2235c205cc6750cee317c65d406d80c6007c424800d28fa1c6439087a900020f1410d8075007219d433d937900da015403092f71baa02562978da680ab22b4002805480db007c01c8075001a4de4855806310924754a3e87190e421ea400083c5043619ec725919119620184449953d25ee293c164861f059a0254a5680b880ab01b402a40b99cce391c736878f095901d600f800d00020f1439487d9108a198c45088a50c9a086c2dd8069096a4602034c0010cea2bc41e58aaa801b007c00680398b0e00e2006c075003e4d6ca68811901be0034a9987d90cb242ac9bc858f2b0210b4439841d008a109c1e3806880eb007c03a8657007202e443987a7025222b205cc01f00ea195c01c80b901da04a600280ef91322922076c3530b8a131432b803910e603b406c8a4f115a00041e285ed139630f2076c5730cea03b4527800511322b9c5788b030c7e286490740ed8cea03b433b919515de2b945658afd0c7e20343f592a681db28a451788bb117a18fc61140d98466140205cc075007e1f6c1738873003e195c214872b0fb61c6433b837b06ea08fcaf48475166a0d4444c837d149e290c51b8a3b0d5a293202ac0010cea015204ac7db05ce0af203ac03f0fb601d436782e7003e19644398001078a1ca438c837b045a454203ac7190e42018c3d4801f0cb200e403a80051491) (ReplayFast.packedGroup 6 0xce3ed86750cf600cc0c8400780ca02d40038013001a1c843ed86750e3219ec05e82e5116203e43d480890322063c6f88e7908ea156c30b85e8817b004c0328007016a1c8438c811f00b603e4044832328ca074414b40898e321c843d4872b0cea08f403dc5010171016e00688b0806f003439587db0e320ba411e93211cba3a0c7148bb504122942003c06500261f343ed80bd000e547c23c8306800f004c03280b5017a524c03d800d0f9a1c843ec87db0fa61c643e280d501ca1ea420380d9000e03f41629235006e022402d84551186476c02e8d5f1aca0e8c6b340e5801a093a06ac01300ca1c8439587db0e320b9c1bd823f01aa08343d440d58fb60b9c00688a726420054a3a8a82817b00343908719023e22c407c8596816b0034032842d0d0a073400986770cea1bcc203952317ad029e61082c31c990196032809f80260532032c09f00ca004c00687db0cea19ec0538061016a0b940c88cc7150a29fc5668a651d7102d60098065014e018404f83230e4219d438c80b50f52083405ccdcf017a043205ac00d0e5622bc177961d01c9029e04f80650026556c39587db069e0034390871911621ea41068241014d027e009800d013e45c4058d2dd0d09027e032809f00db0184036827e813f0194009955b14860034a5b92890e561f6c1a7804080cb019443980132ab6027c106814d001a19d433b8d1d016202be0c391d4813f003452187210e321ea4990814d28e2383a032c013076a16b443985ed029a003452194b703320414041809f00020f1400694b70e521c6424087cd0e421cac3e98d1d115607f40f18caf057e019411983d718ae44f485980b500ea48ea04fd10b1b3d004e32e86590025026e0868001078a4ffc18f812880eb06d45bd8e1280db00343ed86750cf614dc17494c280bf07543e687d90fb61f4c3e282f517a648d2019c32305c9004e330801300c218a40068001078a1f6c33a87190cee19ec451864710e61bcc01991cb00be0bec942950f005e4bdc171405f800e003433b86750de64c8475c8e0f1d82375c6f9853d19c900ce00686770cea1bcc02f80008027198403691cb0025009e00083c51bfe39dc6b493ff1b1641ac74040138c8e01b40138427002618a400687210e521f6438c867b0cf204142f585c30266408c0658019006e00cc04f807526421ea448d8425232e05ca03ace0f1d663b0404d8d988067066400687cd0e421f6c1018cab05ca0bd444888a90f160104019406d804e109c00980010f9a1f6433a86770cf2191c2b58075015e02e4b3e806c817303fc314872b0fb60d3c48d8404815f37c412194ed252501d63238027084e004c39487d90bd6170c0998075014f246c177409f8fb619d433d853712360ba40b94075801a1f343908df100ea0504af68891105222a2045c427001a00041e286750cee4ffc00f8e830bc63302019c001078a39dc6b493ff23b9009e01391cb0c8e009c009803301164a4c043c0a90cea19ec5d98677001a51fc3ec87cd0ad600041e2872b0fb619e40ea9385085e021c2009159139e0c340aa953c8117004c013864700661cac38c823d00cf53b413f40338fb21f342b586770cf2539c0194041846e2932013c013001a1cac3ed86750cee19ec013825f069e191c020947f17660ba45888cc714fe29cc24b801e808309fc00680010e421c6402087a900bf4c8417b404185f21f6c3e287d904be1f343b9800d0e421ca439586750cee1bcca918421113a0bd42b384b9149e09bc91c8040804f041400981990c52171400687cd0e561f6c33a87190cee19ec00380a728b602d4323806704f251fc5d990b52bde0ba422a820300be331c544812b004e25dc076878b09c638ec8e88e1e80bf1f6c33a867b17660ba433b800d28fe1f643e6856b000e0664000872b0fa61f140ea93a5246e1064043915900be49740454087801a1f3439088a922260e344484067802609fc00980a728b602d404381050fb6011c03482e90646060c38c87210f52191c00687cd1152224404f85eb00ce02bc93e9177027102be3ec87cd0ad600041e286770cf2273c200842f063600d204fc7190e421ea4a2d80b5000e066400087cd0cee19e43e285db026654f47258167005a0bcc1fd805f295e106492e809e80d30034395946500d1021e3ec87cd0c8e15ac08286290cee19e4aab841904fe003433b86750de61e2c00381990002548c0168e4b08aa021c271898911e203ac045cdd10a56366a034d4d5218500ce4e784010a45004e00991cb0c8e004c019806921b24a4c03484270e561c642f5928502660b7c9774069884e1f343ec87db0f8a4a0a02dc1b1090e53aa009c033084e191c39487d90cf619e42f585c3026601a40658019006e408c6bb8105001a1f6c33a867706ee0dd4101801328fe468c17382f923f2066400088c323b60f1402d95cc8027273c00687210e561c6411f82d50306004c3d48081ae0a22a2009c00d0f9a1c843ec872b0cea19dc37990b30df2230444e82710062159c1c7801280d300343e6872100d20ddc03a81412bda224414888a880eb1f643e6856b084e000433a86770cf201b64e78401083205d2034c72b0e320ddc1ba823f03060b5431581210fb21f342b5800d00020f1433a86770cf202cc4e78035080210bc35a86f3113a0402019c64700da5174019970d2396))) (q (ReplayFast.packedGroup 6 0x7e00f8045006e001c0018013001a22ac033872b0e32090433a8dcf03f25c0448d4045801a001c009801f0cea0154455804505be303a022c7210006007c38c872b047e08ea01bc01f00260034a5b80da803f004c00387d9000651740224007813e000c0098007006e01d402f806d00c2465c2128069198e003433a867714fe2a045428a51003e1ae4059406980c21094044806880db004c0038037001a241406d405f800e01b40098003006e21cc03a800d0f9a1c8402f8159112222aa03ac00d2846035c019406d8026001c030800d120a018401b801301b500de0098003000e19d433d8bb3006e1f6c174807502ee01a609f803280cb0034a004037800e02a433a867b1766000c009800d0f9a1f6c116887311560dec1bb82e7260e5ac2019d4cf1485001e39586750e32001c01b8065048200cc05c4065800e00dc032803300c2004c00687210e3201a2032c00700ca1f6c01b82e500f6331c3958719047a000c009800d0e4214043d481531cba3b047418eb31c52082431a8a5a80cb00dc0038013001a1c8438c806500660184034c0750161019601b80070006004c00687210e561f6c38c823d00f60ba428087a900ca0d3c9908ec11d063acc31a8bb5179901960238068806f001c01b8413001a19d433b80ae806f21cc38c8721000e004c001805b0f5201d4395823f001a1f343ec88ab06ee269c19f8044800f001c00694b7006e109c03680130bd900de00694b70006004c3ec86750cee19ec032853703a6018437c842d006d01960038065001a19dc33a86f30006004c3e687d90e561f6c38c87c5047a0ba4a9a804b0ee60d3c2f388951a021724740400790e60034a5b8013000e036a032c00d2745001e00386750cf619c2003c873001a52dc3ed806505ce001a032c0030026003400083c50fb219d433b87c523ae548c01bc42102f60112003c00d0026000c43988ab0e42386a001c003000e02b4087801305264a4a003c083006e000c00687db000e019403091970a021e9c0cf82e326423a0c714913f039635e2044c061033d01960448007800e020c00187db00ca01848cb80c1010601940018061232e001c01b85ef0026000433a830f022e0754b40810d01162254527809b2a6602ac05a92888157003433a8677171e2b8c57294770fca1da4178409b884e004c2e2800d013615cc14e8a430bca420c51e8a4b09b628ea04dc72b0fb60d3c08680ab1c2e3a0c0df809a8157000433a80ab016b058c1fe40ab94b60d5c549408ba32e0034990964f0536022c7148d791b32091c107802480cb001c0418003002619d433d806500361f6c0604065802600dc003806501060034a768d1d1162472c39587db069e00343e686750cee19ec18691591236061c7414007810600dc001800d000e02ac0309197084a14040cf87a7198e4c845288e83016738a41078d788157001c044c0130112000a03ac0130419001e0098003010600dc00686750cee001c0309197084a02ac2138075198e29f45428a7f15022c0453a4075a32e00340ea94d50532164403a40ab80c210948cb800d00020f1433a86772bde290c0558cc725262a1453f8a812d6652a435c9470815704fc25e40078026000c04180370cea19ec003801b9766036a003c00d0fb619d433b82e9000e331c53e8a87150a29fc3578a80800f04fc003955b0035029e4398089801a2412041c8730105017e00083c50e561f6c1bd81e31ada017c6aa40838006004c02d87a710e6004c001808301b6003439596b70b05020e0018013045a036a01bc6770cea000c006947e800f00345c786750cee29f45718ae5278a2baa001c09f006e001c001887300c2020c280827f0cea53b405c40838026001c01b800310e61c6439087a9001a30c403380a700f5000e009800d0cea19dc00192dd0111000e0038037002621cc05a800d296e19dc33a86f3112a000ca9985ad2cfa020c32d80ab0aa20372041c0b3001a19dc33a86f30e421ca43ec811703b2157c2c582008007001c01b8873016a00343e294b70cee19d4030867b0a6e00041e2872b0fb60d3c03a865b23ae000a03acd0102e5000e0038037002621cc05a800d296e19dc33a86f3112a018433d85370006290c0538e0129b24a22001c72b0fb60d3c04182f505e603fc03a8199071e091c0018a431c7637dc31e8e3c816b018400686750cee038c32d81172a4600b426f40b18f5222c2046c42d26c500de04f8036811345c437c406580265174032407b8e561c6411e8001078a19d41cc4065884e023201bc00d006e001c0098d1d04fe1f6c39583490e3253b411e891b014e37fa01bc013000e00dc006872b1a3a534403d80652ab6078a032c00d00263474003872b0e320194a2e823e80f700041e287cd0fb21f4c33a87c505be279c01780c680cb00343e6872b0fb61c641a8837505be019201bc013000e0034a5b807b001a1cac68e803703c501ee0098001078a1ca438c830b28ba120201bc00d006e13ec3e6872b0fb61c64032c23f08ae0c1a01bc1d913b9001e009814d000e019438c80610e4219d401b806d0f5200cc03d4037801a19d433b86f3006600da032c873000f0194003811d00261c8438c808901f202c491f87a8816300340584089811201940038013001a19d433b86f3006e00cc89a8df08113001c032800d0e421c6407280f92ad1) (q (ReplayFast.packedGroup 6 0x1e2201dc009169a2d4c5ab8b5b101a1fc461a4037948a29345249139147900d60008225152d00ce0008223152d009e3b880a4804715cc1ae40038f9e000a010c3570f3d007e3e780ce803b1f1c181401b8b8e324a009c4d708e5003615789b6800f0d6412840038a36055a000c001029a001a000c00d000e000c00083c50cd2086a006c0070cce004c003800d0cea19dc00d8061114619a49aa86550de6011439487d9000616ec00380011d6635e4760852f07ca36e4b118df28037000c00980df000d004e003800300020f1439487190cee19e400e8ebf0046004c10d91850ca613d4066801a802700040038003002635d4010845d0cd23ab200ec00300020f14011801d0436007a011c667000d007e00686770cea1bcc3c58629000e000c0008eb5081e004c6ba801d1d5a117404b84e3130e476c295954b1b6a00ecb118dee803b19a400340138002000c75a800705fe17d2003c00300020f14013821b002610a4003800d26c6000400f801d0045007e0018001078a009c10d80130852001c0069363002600340018001078a009c10d8429000e165c08f8023003e4c843d38094803f000c00083c5004e086c00984290046001c0069363001a0004973801f0a5e36e2013c0070046009c0198a42804f008c0098007001a4b9c00f8e0f004e3acc2148597023e0704a4240278c76290a011c0031c16008c0098007001a00041e2829d2a524b9c29c8037006a10a410d8007001a19d400192e7003e3afc5218ead0002009c4d483cb098e117455c868d1ae900de0008003003e3afc20880f70232047c0898db51cd6374c05b81c524b9009e00680010cea009c556401f801a4f02009c007000600041e286750e321f140098a43003e05fc01b85d50b8e149c037945d232200fc43a8063297a2b5a01fc00d0cea19dc69980a10d7234ba01bc0010006001c52194891d6a15d42958acd1b6a00348e580c3159d007e00380131486007c019c5d3004326a40068aac803f004c010801e804f0f2c57940218006001c0068675148652247058eb50c663af40cd80010f9a1f642ba852b159a0f2c6da8f931a29007e0018007001a19dc33a8a432912382c75a86331d7a066c084802300021f343ec85e307e214ac566856d1b6a08748568e2529da0b7c01f40138026000c0038e0f075e290a009c00d296e001c001809c800f003433a86770026228c37980210ca2198c0039245004e0002003c7cd0fb2007c00340218026228c0308629004219340199245001a19dc33a86f300020f14001821b0e421ca47078eb300aa122425c816d006d01562b986770cf2113c000845b001a19dc33a86f31d823a9c246852d1946328464f8bed178d00ce001864d00020f1410d800d0cee19d445186f31d5a3af475f803308ba35d4a9e8d950592124449e800d0cea19dc6788cf50d7e33ca010c0010026003433b867511461bcc0308021004e01160018001078a086c0198527008900860018001078a086c00686770cea1bcc7568ebf000e00cc22e8b0d1ae9004e0098663004100de00083c529763acc6eb845b02b500ce00686770cea178c660966f19890086009864d00421ca43ec80030b7600041e285be8043000c00986290cee19e47058ead0046008475f864d0066107c0b683fb1ba6122407d814701f600042068023001a19d433b89072306262c36184e08067000c75e87291d7e0004756840d0c521c8438c8ea309720ec424680330f161ea427083e7130a1a6c46d8e41276e091412380771b2900ce0018ead091a3afc00083c5043615cc314800d0cea19dc24e80330bc60f2c67a8b4f19e100ce00083b1001a19d45d183e70d7233ca010c003001a19d433b9423085a3964a9185b68027004c01980370ca213d400187290fb20082022c45b1d5100de0018001078a086c0198013001a1f3439087db0cea1c6433b867b096a464403791cb05f6543c018802f0df21b6c3d4403380262274527878b0006003400083c50e521f647058eb50046103c08480330ca252dc27687a70b763af475f95c51cb2200466c83a128fa0e6c0e193431cfe231450b841312be416486691630dad00ce00186290cd600cc01b802d0062000c7058eb50212011417d81b304b901160018300806f1f343ed87d30cee19e43e292370c220fea019c007000600041e2821b0f9a1f6433a91cb15aa15b40ba40278a4e3ae200fc01b27ae100a00dc0031d7a003433b86750de63afc75a87cd0fb2159c751853b0845004e0068080800f1474001c01f000e004ca288045003e001c3ed800300c2465c01980890181000e00f8013001a2414022803700be007c003800300260034a678b8f004e006c64092991d05006e0098003003e016c022805f000e009c02a86750cf60a5400d87cd0006011400387db0cee19ec17190ad0b25015600688aa804f533c0068001078a302c3e6872103aa22ac448838d05ea015464096b117a602a40134055a9da021c1214045803e001c0099451003e004c05380338006017c019403780ca007e04f801f10e60184022850100aa001c0338036808b017c02a80030026003439087190f52533c1ef8e5d1c1e0114a72405f800e000c009800d0f9a1f6414e9363083e472c2b84055800e004c006808d001a52dc0018033802600ca022c873003f027c00f40378e561c6412086750171) (ReplayFast.packedGroup 6 0x229402f8a4e807f182c0364031800200acaa685eb007e293401880610bd6171402d88a880c30004018802b2a9a17ac1e28ab100c200fc5694061960e1f9c58485c5207e277a018c8a5149a00ac32380092a9a17ac11085eb006216c4b53964d06a601ba018c5eb0b8a000403a885b2a9a0ad440b93fd10762dfc3f0968d21c60f6c430802d0062285c1f4806920b24fa41e0837d00c101d639b87431555014e0298a4e802f0ab4b2140118022005c228870280db208ca014069819643e4a0180f4807f49d44ff402b807e2274015403f805617ac03688a50012182c2e28a4d00ea28ec3f69153143e287450b89db136a41645258805192228d451e876f225201a4260803e80eb28ec841812304aa11343f6851310b6454c50f8a1d13b626d4525803f100a01d201fc37d00ca00fc52340758002454c50b905919221d0c3f6916714da305c52f9279168e306c3a4880326b901b62f5802b0b8a293c526805b80b600cc51488bb00ad019e89d8a3c80b722943068a3b07ba01548a98a1d147e26d44cf89950a1a292c2bb8bc920c225942a54057a2a628ea029ca3f0bfe290201fc0010ed2144c13a882313fe0ad4a01856b0ce6200c1ee80f10d6a1d243508693032a0a34182402f8946201c017403b945e512a01ac0010146062a017c7610d3900ae01a8a49005617ac42d891d0076144c49c802f0ff2013401b932500a500ee2f5885b0056191c004803f0b6200ec01787f9123a01340338383146a3bb4029ca3b149a291452386b710d100ee42d803b0a66000441d82b500bd00ee48e803a809b28dc1b18a4c807f247401d964d00bd00ee1be8a37149a0d8c033402f800207b2015c5eb005600bc323803f0d6a00ea01fd1cb0a2615ac2b4881f08421bec2bf8344805f00042f5885b005620fc41b952f005200bcb7d889b0c8e01b48e58939007e1134026805300ad0136000844d106e216c4ba82af0b62013441b805b26720c2425c86a3216100fe00085eb10b600ac41f88372df6120c000802b007e17ac42d883f106e54bcb7d889b0c8e0acc19985af00af0acc42d806d23965074184838f04d6069c0d682670e06515c02b92cd161900fe00085eb10b620fc41b952f00525bec323806d239624e435a85c512ea0abc2d785b12d5a2c34b26837d2d4e0d4c99c8309010a06540ff80090e061eec0d58ba1007e2e72036c001107a065a02ac8052e690136226971b097e2f9c28c872700a900ae01580348077292c51f8a3b065a293201ac8a910ee5c72019ca3d227628fa015c0010d6a17ac42d85c50c8e20fc41b8033089a00aca018939068e420c12a83dd273200d40368135009a12fc3c3800900ca00ea036c44d21420aec40c403580020d0c12c402b8bd6191c004802b006a017e02f8065870228e202fc04100cd00d6000883f00c900ae000802b0c8e226c2f58033089a211c41b883f10b6017c1bb83750562014c3819551006a56843e0807905ce2fe41c7829f04ca01b400f405f86a600242f58837107e017cb26806f86fa019a02dc837108e20fc02d406d89721f0c3bf81c680cf28fc5268a49101a1fb461a405b8842133c91b40538002216c73e96c3026a014c0268be700a900ce3238837107e17ac019851328061084022805b2d860fec3708036808b00044ff40338066191c35a85c50012019c92f804127d23144022806110f201a65268a271471016e000885b08960cca022c04500b5019e000883f0bd601963cc96a680c700049fe40338002191c41b883f0bd600cc1a3803500be096201ad14f05660dd2019c0010c8e20dc41f85eb10b6002401985b100be23bc199403386a61ad42f585c500660ddc1ba92cd006d00ce9f4964d06fa0184514805b11760114b568035006501160228b030fde2a0a030d129101a28fa02fc0010b622582022ca29117600cc3f693b0806b2f2c433402b800200ac2f5885b0c8e20fc4238837008a00d438e85c32d4e1f7428982e5149a002451c8a3f05b228da022c001108e1c7438b885b008a08942e1875d06f61f7434582e680b728a445d8865006700cc5574037806e28ea015c0010bd6216c01585ab0b66114c2d79211066500ee6a98a6d168e2be40038afc806700cc581402b8002191c41f85eb0056144c49c85c327fa165201ac5b11c7100ce39c8a2d145226ec45d879122a60382015c0010bd620fc3238837006a00cc393889b2a7a1ad442d802b0dc21bac34b960f007612ec02a83bf002224642e1403b80021d7c323953d0bd6216c2e2878907fe00ec2d880471cfa58241e18a8d003100eeb53804100763144526931b143e276c4dd800913e61ce401f837d10f209b43c8819509921a7c5b3403f8fda30d4102880d16ed00ae2f5883f0c8e20dc01a80330e4e54f401585c3007e146402a402b800220dc41f885b0b62011c7258e7d2c120ccc0158ad914d625d40b2403fad4e010401b803b80122d345a5860318a100ce000885b152e012486f8033252e5bd438140358c8e20fc2f580450b861f744eb85eb008a191c2e1885b006a1c9c28c953d00aa17ac02288470c8e170c3ee859b10b600d444d803b0dc200fa02ac555093d0116000885b0b620344199403b8ebe1c9c1a986470d6a17ac2e187dd0b360d441be803b001200fc3c08045174a2e64b579694808b1fb43a1858509fa20345ba403f8006)))) (q (q (ReplayFast.packedGroup 6 0x3bb40d683f303f6211c147412b8f064dd41be8c130ade2cea021d4990b4a10dc5a640138c3a17bc44d8a430b9628dc35d8a1f13761cdc3c1801300862f943c1889b148628dc2f7861d111e004c02185cb0d76287c49484d102562d341b186d9014a1ad458786bd10f6130c5ba412b856a290c2e586bb142e45d423794988087172c35d8a21117a285c8ba8a1d132a287c4dd89290fde1cdc590836309622794a4c8143163a1c4c38580a51616081c893821509ee05c468f9728802728d444d8a43146e187444782350bde172c35d8a17214e1224a5880050b961aec51188bf144222f450b9175143a267c4ca8a1f137624c43f78737167e0a0436c8be5096214444f2949902861ad426a8b3b0e26010c2208013061e0eb40a38b4502560f14b9441478d6a1d9c35b86cd168e53f4b67819504a5004e35a96eb0dba1fe4a0e8b4501ce15d435b86cd0026151a0a1c57b028619020a0c7630c0d04fe911886682771d94adc4135887a1ec43de85f301b904ce2f991ba825b144c42d881516fd04ae3a98d26825328d45228a492c82292a011c0231ffe40043178f7681ff0c4c3f1880906b2244c4ac8a0901fe0e941d390632de2418404c8417152904862bc85f10ac6279431f83dd0862131483b411f8fda17541768a1d132a4d5c4cf89650b1903e614080f8823b110c08e40f986b21cdc42a876703ca0dfc08f88630f5a1ec407c812f00e225444dd871517ca10c489b411f83ca1d9c42a8a1f142e24c44dd90a72b7e2f944b58071098a5b1208ec75b00d9046e3ad806d03ea07c208cc1e106be0e5c198411783de0a444148c57237904564a88a2d064100863b1873b050a07849098357004227bc25040f5948203d451e4111a14e0ca442f804110ee0284520806501ea5cdc8b18a3d00a645bc523410f948a124c51b409181222922086ca4b062628da024c0490f81033606680bc8217000c060410790ae031c2d88eb0820b1e141c593751161033e06795f281ef24a407b40e98ec60e040749142809f45bc0274103904646840d6814f0f0206a40fd83f502760ae4079933081c309ec07041018e96028a071c03d257a4bf41be80e281ff23e418b83a6801707841c08805225224b45148439086a25349628331054e0aa400540fd8e8a0364495821281f746544fb85ef250d03e61bf84b7025d03de2d182e281d30eec07440f5a14e41641ac86012e6d03c61ac825a81db18fc4e289c1137626ac5768be481d728ac4cf85f9101a16344ca87f1058d03a63b1873b06ae07840108285258a13dc1d28795075206f420a81071a21039699b93b91455038e09183d2805700ac33540e1944622fc50f89290426301c1d240df901a036a06ec5cb06b249242d040db8be20b4206cc74510c5035e189855280ab01545698809160d035632c802a80df1d3c03740d1811248ac8df405f870a553c3d9912a805f1d9c274402b8056228c017403ba6724524b13964a805f00ac2f085dd10ae1714017800900ca2284439803b149228ec51c8a4b0a1e0eec3f385212896322c5198a371456291415684aa80772a8c56d8a9115ba0eec2908c8b14b229ec12b8ad6805f00ac2f085dd0b8a21ac323886f0cba00244508873147629245208a4b0ec6072402f87e7147e28f4068803b01aa28dc1ee83f7062600bc52340d1949629249c88a33050a5ad45228d350ad243cc8e580d1131e0bd408892bd21f20d2a01dd2b52d5a10ec4b6837d024605acb4e89d9136200ec5cb40d583e6215c25d90f300f62f841a7814109fd034603a85152c950046b6180108057197401540018002140a067c0010a51033600082388197000429840c780020c9a062c00104c5030e00081da8183000454740bd8002147a05cc0012d3502de0008ab6816b00046a0405180020142059c001182902c600089f8815f0004b8940ad80020682055c00104e902a600080c4814f00041a340a580024572051c00118350286000894e813f0004af1409d80022f6204dc0012ba1025e000917e812b00049ca408d8002599a045c00121a502260008c16810f0004b1940858002576a024c0010091020e000952e8103000487a407b80024e5a03cc00126d901de000866480eb00049ae406f8002437a036c0010e6500fe00087de805700ac01f85db14810186020931a807f5c1401f8a4c80bf1804253403f8056176c2e28a4f007e191c036806f29d2143c02f876f00c101be0368c6d147e4bec5258a47147220143b481e680db229403693e929d20182036cc6d0fda28fc97d8065148e0814524406180ca5b4201fc02b149e176c2e28647007e22a403694e90a1e0182036c0010e9a31b43f684430ef227e48978a350ee201b497d838316523064519406d8ee2015452b8383183100fe452803f29d24fa4509806d1452220c1c18068807f31b43f68a3f25f6291c52482052762016c1c1803f146901b659492a280d3130451a4061a0da292a02fcabf20da2b0a02dca1720b2287c4ed896722c628041be847c807f000442e91fe80575c14015403180025042015c02b0bd6553401f85c5005617ac0188a4f2a9a0f1402f864700c2183402d8ad1160a2b043b589de80c301845578ad1160a2c0c4ef8997133225f450889372db22b0435a86bf138e2bf2030c0752742285c82c80550066113425c875f0f0e05bc894405f8062) (q (ReplayFast.packedGroup 6 0x29242a48a1f1376226c5218859147e00d430d80950026290201ac38d2d8e0054526889914921cdc44d814d148628f431084cb027602741698f8707364082018c015149a001c51a881d003e28dc3f7837503de1e1442c96c7071a17bc0188a3f006a227430786151492290451e87370eca152421e8a1f13760f8c8d08a46806b22c404483d509f100c6309861d022e22c200fc2ad003e290401e81ef0f0a00545268859007e142c0188a3b023a28f401a8a4b1136226452184b3149100d60188a3b10b21e1403c8431007a0ab401f850b003e290400a8a4d0b9e00545269343142e5b1c8ba8be2806300f442c82ad007e142c00f8a41002a29342e8932d142e45d45ee91e6803f07bc3c28015149a216404e8a3b003e292c44d88111132290c52485d7094a28744ca8031147e28ecb499055148900c601e8030803f00f400f8a3f103600c615680a6803f5b1c30d801f1479001e51c8015149a00c452097051486001c5248899149600d415f80770156146428d8a3f235e202408f80c3043d00d600a8a4d14725c1452180071492226452587e306fe28dc086837501fe19b44b49619147e05ac2e282792249001e00a8a4d0baa001a018c877127e0dfc00a8a4d0c521cc42e58a4912d21d3c44c8a37149600f49a18a1d142e28844ca899f136a45d485388bd00ee04bc28587b7026a28f40188121147e013c52386af00362912018ca3d002a29342e58a491132292c9a18a21117a285c8ba8a1d136a1f8c2f7861d01ba479c51f87050af24aa45c1813e803f17bc00a8a4d0fc65b94520860f251e290a00ac015112a292200ad7051486224c5258031159a00544438034802b224c00a878b013628f40288a470efa15bc03b96c7003d01464498a4b180a290426587e7141625cc51f87392cae28ea01ad7051486224c525888b00a2390c51d80350e7225cc5234051ae0a290c4498a4b002a1e2c42c80511482301451e8095014a28d403b809080a3224c3c585df013a021c758801e806b222c2f78acd14861e2c7218a3b1246174c30c863f147e45ec4e140319126005452588590f1628cc39d8285006228e41ab881d00ee28dc08683710122250c4a491f3146a05ac522837d0f0a448cb1d8beb0ffa1d4405b965f007e01b40d6814f076e0ae402481fb00a200d413b406da1de49cc7eb4031912600540188077146d00c644980151496252452287fd0061007e0488a34802b00543c2801e802b292c31487dd0f8e28d4140806d016628fc14e857d017e186c51e87971196291c522877d0ea2005205fca35050218a43c5809b147a132c2fb9043211e4002036ca4b148201b460280bd813628f2036ca41146a17bc314850b159a171c60280ed147a390c3c187570029007e00f8a4b0c5205343c5851900da15f45fb87e714662fb41fc8a46803f292c31488590f162904b63888f0fce2b344918c05147a02fc04a8a3317da291c0d6801e80db18a43ee87c7016616bc2da833b053a069200ad705148600544498a4a802b0a0412386290faa1f1c3c58825159a02f42e285d30b8e21d451d8a41115e005428d8447019a01b4222905720a6223c14d8bd1147102f641282470c521f3c3ee850b0f8e1e2c05e8a3f014e29046028a3d017e293c06481292e72201427740bf8c3a026a05ec629159a20941408767048e1e2c29c8809053a03e44dd80bd2b6e28dc0488a3b20c2284445e84f3147a0294519829b06c202fa07cc8090a161f1c507811b049a291205ec9bb017a2fec52240bd85021d9c4dd95b7147624a440487cf0faa142cb1589ad138628ac27996ed147a293c04d84430bde186c03694c72552050c52081dd09aa2794a4c870507562fcc52386b50daa05a49788d11072a5964519409bae0a290c3c588590f065b1c6a88a3514721d9c14080f9149a224c5258091007a01dc285809b0156146c51f8809017a28ec2e989d32b6e29143a889bb0237265c50784d2817b1d5c05e844481371e2c6a896c7146a5c145218a390f0603e45268893012201dc2858a4b17d22b3414088591482248c2e387570886046c523879b009e03b400284c52002026c90d411b8fce0f3c4038bed1412281c51989931336046c06d8a3e828f0e2415a8a49103a21dc00481471486293439b9719143e285c4dd9175029228cc15589e1024605445208caf147a106c2658a3f17ca337c51a415194c220ac51e85ef1aa105265248a43149a5c6450f89bb0baa1cdc1c48203050a04ec51e8d512a8e186c2f78005147e29042f38cb90aea3ffc091968a828f21dc0048a4307120ad452488931812292c51987e7159a0a145f68a470efa1304499829b028e290430c85a9053a431c4368fe6828f224c52585c7180a02fc51e9547000904ae520812b06fa0e0cb308a35267213048a38b290162141451e412b8b8e1d8c1e98afb0da2048c51689b1267224a44988c7f146a5b347118b1e8087080c314814d06a60d841ab8a37055a28ec51c803d18f22444520829b0086293c06488af102e0c740718623035d010e40e807707124d04b808ce70ac1004e3f792470a72172c1b18865143a285c4da917520c6010c5ac8123002622645ab40138fde172c1b18865142e429c50e89b520c62d648ba968916962794389812b0e161c1450f89bb057e1444427885f0026223c99c8b3b054a5b5c5aa814f2342) (ReplayFast.packedGroup 6 0x28b48f582ad06de1d6421d8a450fca005451d905102d64cfa004c00114660dbc00288af0012002c1c7892524bd002e0028001146622bc1b78857055a031492f881726260c748e580ad0102062441396dd28ad002600288af1486000451996ad02464ad41be8eb10b8a001452780c1020e142c5b28a408003000445182030002002451d82ad000a293c5248285077628e41b5801900162284525401981aa23ea006c65d0cc21964015400b904a29240028a4f148a04a401093b28003290c1018005149e00241568a3b000229243b18285077656dc51c89ef06d64164b768a3f0156208c0718a4080031d2c1018009001a290c01e8005149e002c1a9835710ea227c51c85c50002292c4888a3f00aa28d42fc85791922098495f400b8e96080c0048a3b0e8e0ab45218005149e002c51c836b194a244444f8001146a0154648827b03be2834516830f01ed002e101800914761d1c0028a4f070207847b38a3d00161dc43b48a35148e227c410916f149628fc2fc80e480170784101800914761d1c0028a4f070224b421b800b2915002651982ad001a00f40028a4f0eae00245218015003228e403287070dfe1cec3a08357242629245228991140e227c5258805003644a45208a290bbe111c48a894d017656ca004c7570bc2228c0048a488033290c0028a4f1466003400a80650eae115442b80190bbe111c0048a49122a227c51e95b30bf6048c0c94019948628e40f08357007a0afc0028a4f1482032409c85c70a1e2bec1e986d1022a15145148a31024a049c45e8999134224a449889bb026616844a688bf185628f4385844101d20cc452487b7054e1de406d88b3116a28fc46788dd104601744c6803f042e2c7c0b58a352c7601249174015807a0014527836b271a31e45218a41002a0df41c1926b1469005601e82bf000a293c1e986d1024626644d0834f1752037c51f400d807a007c00a83530032003422a938d0086290a006c01f00320034524402186fa49aa00fc73b003d005600a801f949200663f3948a802b1eac3d78005149e1d8c14280150012171400685e10bbe290406487e70fe22ef44f58a4b148a249c4f78a29228626ac35a85a12bfe1c4c2d1400d850a1eac15687f1148a00343f38a4a801b001452788a11486390c0a080c90bf2003200ac285000a293c3b187ab0e3e1d5c3a88a3b148a0eec51c836b21f60df4894854d145a28c433f86cd0d9624a44dd88bf042256dc1d483a501261c22006c12d147d00260028a4f194a28e401083bb1475001e02b8005149e217c0048a43000e005452287eb241e4aac1a9804d008228cc42e875b03e6003451e8443010a02c486e8a49146a197c523400d855e5ab4522873d0fd60014527896d0b9e05ac0be8a4127de45cc0988a3f001a0064406913b0c061f3c5168a2b23d6267c34483c50a4e2c641ee9110802b00545198365162d005600a885d000e17140048a43000a293c42f81f3087628dc02687ef209e218c52486ff114a13d40428a4b021a007c1be8383146a0a448df8c570279007e0028a4f100a1fbc06b83d1074e44a41d28109013228ac13c89b514d220c452386c50d8e537a00ac00914860014527885f147201940208335185a28cc00a8a370fde4eac82782a514921c0445288051495005642f8041000a293c0328a39000e002452192f10d6a1fb407885cf10c6292452087070dfe22949f7887f149628fc02a8a072111001e42f89e3256e001c5198a4508760182004c85f0baa278c95b8a33148a001c21d804105d9001e42f8a37009a4bb2002c005002a29341b2804d00820aac5194005903a0024002838d146900160038a33002a29340028a491132292c4e88a23117e1f8c40e800906fa077c13d80fd074a05ac187810d07120ddc4dc40058f16001440e8009111e0df4b828a43000e28cc00a8a4d050a0534458801f146a0a6c0118767109200e40d78f710fda18d4ae5401f903a0e340044005903a0024447837d2e0a290c0038a33002a293400f87b10fc6292c44c8a49029a0014011810514720ddc0d1811880470a1451a829b004617140178d4520e9007e51f801f1492001c5198015149a036450f89bb103a0024447970514861d14142813b0179007e0038a33002a293406c8a1d136a2074004888f06fa5c1452187451132292c8318a3707120ab4b638a3906ee28d40f080e080135c145218015149a001c5198745001232bca71861d148217bc51f85cb0962219c51d8a1f143a285c5108929132a45d445e89e50e26179c3f6972921360f142628d2b08f6292402c82850429004e35a807c801300245238a3d2e0a290c00a8a4d000e28cc3a282ed143e287450b89bb133e45d45ef8a41002622443bb87851492136451a40138bde18641ec8a3e801328f4b828a43002a29340038a330e8a1df449985ef05da298c50e8a410c3228fc8bd841b01de292a003c0070556001c0048a4b1132051a004ca37002a29343f7800703e621dc00f8a1d142e26d48ba8009104a28dc00a8a431162418c3bb8a3f00de10c4009401f802a29348328549268628ec5248777113a022c2544013802a29342b78389056a17bc30c89e11482048c2e585a4800f00545268007146a207400f8a370062226452487371136290c1ba96c70026186430e8a4114c228f2009d6c70bde005452687ef1132))) (q (q (ReplayFast.packedGroup 6 0x293c15a84c1070e164499c8a47165246fc119822d008e2924b1d826d261e1cdc0ca8a3d0066126c8a0922f1046292c5bf8a44801300045268007142e429c82c8005149e002451c80412e6d00260008a4d000a293c0038a1720b20024b9c8a34801300045268005149e001c50b9059232a0052000c005149e00040048a43001628d40078a3d0bf60e0c8b68a2b136a0044525810d100a2f3a008c0050016293c0008a370012290c51a800f147a17ec00d8a39002228cc00f812306da1d641c1916d145226ac51689bb0ee21fdc44f89091492171414095b7261228ec63c8a408023001452780091486003c51e85fb001628d41c18001146e006c51c87cb0032292a007c00b146a000451b8005149e003c0088a3900370a941aa80268023003c0028a4f001628d41c180111496006c091801f146600660008a3706c200245218005149e002c51a87710182220c51689292c5e29143a88a291356006452089d5113e04ac524401f83e60db4b14401b8022292c3fb8005149e002c51a8771001e00245218383110628b44dd83d314820064519836d113e31e45248a3b1c86057a00cc7f7000a293c0058a350ee2002452188831456267c5168931000228dc1b0827b23e218140ca830f056a205c022830916e628fa008c005149e002c51a8771001e00241c18883145626d40008a37100a0c4c5e7400f8012290c0028a4f019217e451f82552106144c5238123001e00145278a471016002c51a8001146e0e0c8b18a2b136a208c0608c431496061cb78400f800a293c405800b146a000451b8a3902de07942358338801700245218001146e0014527800b14720a9400c8a3306b6078400d85ef0bf603242fc8011147a28fc84390830bbe048c0078a3b066e25448f58219148a1ff43a8964a80370064519800b1472000451b8005149e0e0441a815d12a6292c518889f16d100660058a390012000451b8857000a293c3ac81ef0036007c52483550a8a00645208021147a02144ea8a3a8043002c51c800914860014527875903de006c0008a3706aa151400c8bdf14810066004875903de006c5218005149e007c5248291001628e40008a3706aa019408a89db130225f48f5801917ee10c410182470186028451e8a3b0ede131c8b69221145628a40388025129a46fca068c13032a06b43838a4708ca119c50083c500521ad492d81868037290c0028a4f0bf6006a00fc01f0042008c0058a39000a293c0328001146e1d8c4418a29129a304c3838a2b06aa04544dd91eb00322fdc0f78029234209cc5238839101600ac29a4029902e1fdc0058a39000a293c0328001146e2534609870700322fdc014853502d600ac3d5880b148e56ec7769319148900ae0b58941001628e40008a3706aa0a943fa82a30a4a0b3a014c005149e002c03280191472000451b88571072503417e81ad007e291c285880b0545008e3c58009000a22ba010c00914860014527876300322fdc2188001146e002c51c82a5048e215c032835508920454441897d130226ec5158a29128225346098707004228f404a8a3b1c8656dc9e5846319b64d7c1d19463148900863b18883145e22f42658499092a507c09d935f011e0b6c2048109050e4ba200fc009148600145278763001628e40008a3710ae09e40328355022a220c4dd8a292b6e253451d8c13012a1c1c09d8a3c803300640028a4f0012290c3c38a3d0bf61dec52487590b8a007c484944d14962a84522401f800a293c0048a430ef629243c08a4710161d7c3c38a3d0bf621f4514894d145a26ec4c084cb0e4a000451b800b14720a94123835300ca2f0c609872f02461c4c0f581e9027656cc4c184950512290416d83e1024a498200cc005149e0024521877b14921e04523880b0ebe1e1c51e800b1472091c0008a3700ca17ec43e8a2f117a132c321941f021228a44a68a2d13762604152835518260514397871303d604ecb228983092a01cc14389448017002c519836d0b21002e0058a45000a293c1018001146e215c2609339021e2ca4524874b0ef6040404f890f026e034c0608a4b030e1fca005c0091486001452787fd0ea2002c525838700c6130499c810b2cc2291c594914701921da408080b110fa292451e8a2d0e760a144bd400b800228dc00483130016292400c8100803703240468a3c803300145278a43121e29bc520400b8626001452788050fd21d8c39d8285003100260008a37000a293c0048a33001617842ee88a11496228c52487cb1292148451a8a4514721ff43a8803a8017228400588a31491002e0028a4f149620140008a370fd2002451987630e76002c522944d06e21f2c0868285146a00669f386bf002b1304523400b800228dc0048949146500260008a37000a293c3ac80d5114629244508a4b001221d4a2687c9148a0b04290944b14720df45f04009800a293c0008a3706da148451c4001800228cc75880d5000228cc1b78759007a215c004800b08da07bc41482910ef608ac27c80cb01724be4af9802d00520bcc353808300d5002e0028a4f000228cc004889f149620145218a35192228ac4da800b148a4bc435a91ac801728d40058005071e00045198009113e293c5258805192228ac4da8a431d6217141b782bf179e03ac1878a3f104622e2005c0011466002444f8005149e292c4028a351922) (ReplayFast.packedGroup 6 0x4451b925f18220d4c0b584f6802300045268007000a293c0018a49001e28d40048a330ffe28e415a885d0016291c41080110d6a003450f892906ce420443d8a4502d61fe45bf801d0d29003e00886b5001d00460028a4f000229340038a1f1376000c524800909d628ca006c005149e000c5248763000229340048a33000e287c4dd965b001a002c5238001149a0014527800314920024519800f146a247451b87ef2102291422c830f0706169a007c00b08d100360058a47000229340028a4f000629240038a1720b228744da899f14962014a25800d147e019cb6c85770a1a5a0c35a800f099a152a007c30f06fa002c523800501ce3bb4a1b816e801b00145278003149200045268007142e4164525944b06fa4b2c0058a470ec600245198745143e26ec0068103146900360058a47103e17bc0008a4d000a293c0018a49001228cc0038a1f137609f4b5c86b5264a28f4a7485fb22fa500c52183731475002e0028a4f000229340018a49000e285c82c916306fa1d8c0048a33070601941b28285146a21742c8846106f6292c02d93af0072044c05a4003800229340038a1720b200145278003146a1dc40058a4710160e0c894400b800628d40008a4d000e285c82c8005149e002c3718fdd1495002e0028a4f000628d43b88009146600045268007143e24c46338195070647c2001c003148e3bb40058003148e00245198001149a001c50b9059143a26d450f91eb000a293c35a86e30dbe292c52287e3100a4cdc991837d002e28da005c00b0006291c0008a4d000e287c8f58005149e003451e85fb0c06290c51f93ef14763bb435a86df222e2912006c00b0006291c12a8a3f1dda0014527880d000229340038a1d136a1ad43718a4b0aee122a005c00b0006291c0008a4d000e287c8f58005001a17bca74805325f632249928a3b148a1ad488b400d948200045268007142e45d4006920b147900360068a410016000c52380090002003c51f8611103e3224a12814b00965c7c22f8a3a801f00045268007142e41648ba8005149e203490b8a3b088622040578064801b29040018a47000229340048a330e8a00145278a431a1e28f4776920722de004a005c001149a00245198745000a293c0068a410016003c5218d0f147a139c3258a3a801b000c5238001149a0014527800d0982481c5d78a3914962c6c522400f898a000c5238001149a001c50f8981000a293c27a84ed147628f4219876f18e61252006c005149e000c523800d147a1dbc0048a3300022934260822f147100360028a4f04aa13b451f85f91485000e0048001149a001c50b9059000a293c405876922524654032859106f6000c00580ab147e00cc2fc84ed1485002e00280c909da53a2001c001001200145278769149a001c50b9059101644a4032859106f600f499c91950bde1dec00194e900a601fc0698074800700040048005149e1da45268007142e4164405912900ca16441bd885d0ef6287c4ed8003121e02ac06380a30066292c3a494b901f500260008a4d000e285c82c8005149e0024523880b0ed200348944009801228d40078a49001628e40008a4d000e285c82c8a1f23d6001452781ad1dda2ebc35a8a452c7204440b58a5c801f002451a800b147200045268007142e416450f89bb000a293c39b8763001a458c8948a47101a053c7768a3f07ee1ad451e80f50f22132486a8a3a801b0014527800b00c900260058a39001200045268007142e429c82c8a1f000a293c3278385146e0034524873700be31ac3db880d068228fc2cf80ab148100360028a4f000229340038a1720b2002c51c838508ee292c853864f146e2ba4522873d0c89002e007800b03e6217400485ef000a0034524874f236208fc1b48011146a32cc1c3933917821dec05180d129d2014cb30807f095e451c41180f30ae100460008a4d146e1fbc0b58353000e285c82c8a1d128200145278383192211dc3db880d1652292c1658a3f241a0c3c01c845905d5003615a800f001200045268007142e416450f89bb000a293c0088541146a0e0c64895c708ee203435a8a4b147e4c940064011801e002c0f98009000229340038a1720b228744da8a1f13b647ac0028a4f148e2ca48b18c9106fa28d495a8a370fde00445228755002a292c0869710802b0ad442e88170ff22dfc00a80032cc100561a88005012e451c05894e880231adc8a09639032a05ac3d0823e801f00045268007142e416450f89bb000a293c13c800f148e202c3b4916319220df451a92b52c5a0a44026822714921cdc3c984610d6a1adc5258a711489003e00480690bde00045268007142e41640028a4f048e0e0c6488477101a0ad45258a3f001a0fbc8d3932507ee4cec16e8bfd097500362f78001000a293c51e94e90bf604b42898a43114a478401b400b83e621740048001149a001c50b9059000a293c0058a351922203459482b5147e0034118822d04520d3cb4c90dd147a53a42fd93ef148500360028a4f000229340058a35000e285c82c838308ee292c6488b2903e62174004800d0e9e1dd437180ce801b00145278001149a001c50b90591922203451f838308ee292c2f78a1f1376292439b95c717ca1ad426288ad001a4c942c394e90cd64fbc94d93f68017217403d8009000229340038a1720b2287c4dd89db000a)) (q (ReplayFast.packedGroup 1 0x41640018a49001e28d40048a4b0706512a004c00d0016291c0008a4d000e001452780031492003c51a8821001228cc3ff8a3910ba02a40ef8a1f1252) (ReplayFast.packedGroup 0 0x5149e00045268007142e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43785 : (runProg 6 (evenMask 217) (s43785,get4 s43785 0) p43785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h91 h96 h106 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z3973 u14 14) u15 15) u78 78) u79 79)
  have u66 := (R (R (R (R Z3974 u14 14) u15 15) u78 78) u79 79)
  have u3 := (R (R (R (R Z3975 u14 14) u15 15) u78 78) u79 79)
  have u67 := (R (R (R (R Z3976 u14 14) u15 15) u78 78) u79 79)
  have u42 := (R (R (R (R (R Z4741 u14 14) u15 15) u78 78) u79 79) u106 106)
  have good : Claims4 f s43785 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R u121 Z2981 121),Z7679,(R u1 Z12 1)⟩,⟨Z1070,Z3839,Z1070,Z1070⟩,⟨(R Z1817 u67 67),Z5266,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2415,Z6314,Z2415,Z2415⟩⟩,⟨⟨(R (R Z329 u67 67) u79 79),(R Z3234 u64 64),(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,⟨(R u32 Z1191 32),(R (R Z4794 u14 14) u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1973,Z5553,Z1973,Z1973⟩,⟨Z2576,Z6558,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z557 4),Z3469,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1384 91),(R (R Z4898 u14 14) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2078,Z5789,Z2078,Z2078⟩,⟨(R u53 Z2722 53),Z7005,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z899,Z3684,Z899,Z899⟩,⟨(R u32 Z1557 32),(R (R Z5029 u15 15) u79 79),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u42 Z2258 42),Z6042,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u117 Z2845 117),Z7439,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R u121 (R u91 Z3040 91) 121),Z7735,(R u4 Z155 4)⟩,⟨Z1107,Z3878,Z1107,Z1107⟩,⟨(R u68 Z1854 68),Z5334,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2449 u79 79),Z6382,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u68 Z365 68),(R u128 Z3302 128),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1234 u96 96),(R (R Z4840 u14 14) u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2008,Z5659,Z2008,Z2008⟩,⟨Z2639,Z6634,Z2639,Z2639⟩⟩,⟨⟨Z595,Z3506,Z595,Z595⟩,⟨(R u91 Z1430 91),(R (R Z4928 u15 15) u79 79),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u42 Z2140 42),Z5814,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u117 Z2742 117),Z7078,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z3722,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u32 Z1620 32),(R (R Z5049 u15 15) u79 79),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2316,Z6114,Z2316,Z2316⟩,⟨(R u128 Z2902 128),Z7474,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),(R u128 Z3090 128),Z7833,(R u1 Z192 1)⟩,⟨Z1126,(R (R (R (R Z4743 u14 14) u15 15) u78 78) u79 79),Z1126,Z1126⟩,⟨(R u53 Z1888 53),Z5391,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2477 u64 64),Z6434,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z3341,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1290,(R (R Z4857 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2028,Z5694,Z2028,Z2028⟩,⟨Z2672,Z6702,Z2672,Z2672⟩⟩,⟨⟨Z758,Z3566,Z758,Z758⟩,⟨Z1478,(R (R Z4971 u15 15) u79 79),Z1478,Z1478⟩,⟨Z2200,Z5844,Z2200,Z2200⟩,⟨(R u53 Z2760 53),Z7191,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z987 4),Z3759,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1703 65),Z5109,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2346,Z6186,Z2346,Z2346⟩,⟨(R u121 Z2930 121),Z7525,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),(R Z3179 u64 64),(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨Z1163,(R (R Z4764 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1942,Z5416,Z1942,Z1942⟩,⟨(R u128 Z2496 128),Z6498,(R u128 Z2496 128),(R u128 Z2496 128)⟩⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z3386,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1335,(R (R Z4882 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2055,Z5728,Z2055,Z2055⟩,⟨Z2694,Z6860,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z840 65),Z3632,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1511 32),(R (R Z5004 u15 15) u79 79),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2228,Z5974,Z2228,Z2228⟩,⟨(R u53 Z2807 53),Z7400,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u53 Z1032 53),Z3795,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1777,Z5223,Z1777,Z1777⟩,⟨Z2388,Z6250,Z2388,Z2388⟩,⟨Z2946,Z7641,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z3002 57),Z7693,(R u1 Z17 1)⟩,⟨Z1087,Z3859,Z1087,Z1087⟩,⟨(R u4 Z1827 4),Z5287,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2426 u15 15),Z6330,(R Z2426 u15 15),(R Z2426 u15 15)⟩⟩,⟨⟨Z334,(R u128 Z3244 128),Z334,Z334⟩,⟨(R u32 Z1202 32),(R (R Z4798 u14 14) u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1977,Z5559,Z1977,Z1977⟩,⟨Z2585,Z6582,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z564 4),Z3475,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1391 91),(R (R Z4903 u14 14) u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2082,Z5794,Z2082,Z2082⟩,⟨(R u53 Z2726 53),Z7028,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z908,Z3691,Z908,Z908⟩,⟨(R u91 Z1592 91),(R (R Z5035 u15 15) u79 79),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2276,Z6058,Z2276,Z2276⟩,⟨Z2857,Z7448,Z2857,Z2857⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3061,Z7755,(R u68 Z168 68)⟩,⟨Z1114,Z3882,Z1114,Z1114⟩,⟨(R u68 Z1862 68),Z5352,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2454,Z6394,Z2454,Z2454⟩⟩,⟨⟨(R u68 Z372 68),(R u128 (R Z3312 u96 96) 128),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1254 57),(R (R Z4844 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2012,Z5675,Z2012,Z2012⟩,⟨Z2649,Z6654,Z2649,Z2649⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3531,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1447,(R (R Z4933 u15 15) u79 79),Z1447,Z1447⟩,⟨(R u42 Z2149 42),Z5821,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u117 Z2747 117),Z7112,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z956,Z3733,Z956,Z956⟩,⟨(R (R u32 Z1630 32) u64 64),Z5059,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2322,Z6130,Z2322,Z2322⟩,⟨Z2908,Z7479,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R u128 Z3097 128),Z7843,(R u65 Z207 65)⟩,⟨Z1134,(R (R (R (R Z4747 u14 14) u15 15) u78 78) u79 79),Z1134,Z1134⟩,⟨(R u117 Z1907 117),Z5398,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2484,Z6454,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z422 65),Z3355,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1305,(R (R Z4870 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2033,Z5702,Z2033,Z2033⟩,⟨Z2677,Z6781,Z2677,Z2677⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z3586,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1495,(R (R Z4977 u15 15) u79 79),Z1495,Z1495⟩,⟨Z2212,Z5858,Z2212,Z2212⟩,⟨(R u117 Z2780 117),Z7198,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z1002 68),Z3763,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u42 Z1726 42),Z5130,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2350,Z6204,Z2350,Z2350⟩,⟨(R u121 Z2934 121),Z7562,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R (R Z275 u66 66) u78 78),Z3183,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1169,(R (R Z4777 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1949,Z5525,Z1949,Z1949⟩,⟨(R u128 Z2500 128),Z6514,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),Z3417,(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨Z1339,(R (R Z4886 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2060,Z5732,Z2060,Z2060⟩,⟨Z2703,Z6886,Z2703,Z2703⟩⟩,⟨⟨Z859,Z3639,Z859,Z859⟩,⟨Z1531,(R (R Z5008 u15 15) u79 79),Z1531,Z1531⟩,⟨Z2237,Z5990,Z2237,Z2237⟩,⟨(R u53 Z2817 53),Z7408,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u53 Z1041 53),Z3803,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1789 u3 3),Z5228,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R Z2398 u78 78),Z6266,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u57 Z2950 57),Z7648,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u121 Z3026 121),Z7703,(R u65 Z30 65)⟩,⟨Z1097,Z3863,Z1097,Z1097⟩,⟨(R u4 Z1834 4),Z5298,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2432,Z6350,Z2432,Z2432⟩⟩,⟨⟨(R u4 Z341 4),Z3263,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1212,(R (R Z4818 u14 14) u78 78),Z1212,Z1212⟩,⟨Z1986,Z5566,Z1986,Z1986⟩,⟨Z2608,Z6606,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z580 68),Z3493,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1406 32),(R (R Z4913 u15 15) u79 79),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u57 Z2095 57),Z5802,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2732 53),Z7048,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z915 u66 66),Z3707,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u32 Z1607 32),(R (R Z5040 u15 15) u79 79),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2291 u106 106),Z6078,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z2880 u64 64),Z7456,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z3074 u64 64),Z7787,(R u68 Z172 68)⟩,⟨Z1118,Z3886,Z1118,Z1118⟩,⟨Z1871,Z5358,Z1871,Z1871⟩,⟨Z2459,Z6410,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z379 68),(R u128 (R Z3316 u96 96) 128),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),(R (R Z4848 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2018,Z5680,Z2018,Z2018⟩,⟨Z2663,Z6664,Z2663,Z2663⟩⟩,⟨⟨Z644,Z3540,Z644,Z644⟩,⟨Z1469,(R (R Z4940 u15 15) u79 79),Z1469,Z1469⟩,⟨(R u42 Z2157 42),Z5830,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u117 Z2751 117),Z7124,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z970,Z3739,Z970,Z970⟩,⟨(R u1 Z1663 1),Z5076,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2328,Z6146,Z2328,Z2328⟩,⟨(R u57 Z2918 57),Z7484,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),(R u57 (R u53 Z3116 53) 57),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1151,(R (R Z4752 u14 14) u78 78),Z1151,Z1151⟩,⟨(R u117 Z1914 117),Z5403,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u128 Z2488 128),Z6466,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u65 Z430 65),Z3373,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1316,(R (R Z4874 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2044,Z5719,Z2044,Z2044⟩,⟨Z2681,Z6790,Z2681,Z2681⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z3594,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1499,(R (R Z4995 u15 15) u79 79),Z1499,Z1499⟩,⟨Z2217,Z5869,Z2217,Z2217⟩,⟨(R u117 Z2784 117),Z7244,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z1010 68),Z3780,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1750,Z5160,Z1750,Z1750⟩,⟨Z2356,Z6214,Z2356,Z2356⟩,⟨(R u121 Z2938 121),Z7586,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨Z281,(R u128 Z3199 128),Z281,Z281⟩,⟨Z1178,(R (R Z4781 u14 14) u78 78),Z1178,Z1178⟩,⟨Z1963,Z5533,Z1963,Z1963⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6534,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u91 Z529 91),Z3425,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1370 91),(R (R Z4890 u14 14) u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2067,Z5738,Z2067,Z2067⟩,⟨Z2710,Z6942,Z2710,Z2710⟩⟩,⟨⟨Z875,Z3645,Z875,Z875⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5021 u15 15) u79 79),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2241,Z6006,Z2241,Z2241⟩,⟨(R u53 Z2821 53),Z7424,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u117 Z1056 117),Z3827,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1802,Z5247,Z1802,Z1802⟩,⟨Z2402,Z6282,Z2402,Z2402⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7657,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R u121 Z3036 121),Z7720,(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1102,Z3874,Z1102,Z1102⟩,⟨Z1839,Z5329,Z1839,Z1839⟩,⟨Z2439,Z6366,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z351 4),(R u128 Z3295 128),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1229 u96 96),(R (R Z4822 u14 14) u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2001,Z5584,Z2001,Z2001⟩,⟨Z2613,Z6618,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z587 68),Z3500,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1418 u27 27),(R (R Z4919 u15 15) u79 79),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u121 Z2126 121),Z5807,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2738 117),Z7071,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R (R Z938 u3 3) u27 27),Z3713,(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R u32 Z1612 32),(R (R Z5045 u15 15) u79 79),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2295,Z6094,Z2295,Z2295⟩,⟨(R Z2885 u64 64),Z7464,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R u128 Z3084 128),Z7805,(R u1 Z176 1)⟩,⟨Z1122,(R (R (R (R Z4737 u14 14) u15 15) u78 78) u79 79),Z1122,Z1122⟩,⟨(R u53 Z1881 53),Z5369,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2467,Z6422,Z2467,Z2467⟩⟩,⟨⟨(R u1 Z392 1),Z3325,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4853 u14 14) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2024,Z5688,Z2024,Z2024⟩,⟨Z2668,Z6682,Z2668,Z2668⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3559,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1473,(R (R Z4949 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2189,Z5838,Z2189,Z2189⟩,⟨(R u53 Z2756 53),Z7133,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z980 4),Z3754,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1692 65),Z5103,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2339,Z6162,Z2339,Z2339⟩,⟨(R u57 Z2926 57),Z7510,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨Z228,(R u121 (R u117 Z3142 117) 121),Z228,Z228⟩,⟨Z1157,(R (R Z4760 u14 14) u78 78),Z1157,Z1157⟩,⟨Z1928,Z5408,Z1928,Z1928⟩,⟨(R u128 Z2492 128),Z6478,(R u128 Z2492 128),(R u128 Z2492 128)⟩⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z3380,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1327,(R (R Z4878 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2051,Z5723,Z2051,Z2051⟩,⟨Z2690,Z6830,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z817 1),Z3615,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 Z1504 32),(R (R Z4999 u15 15) u79 79),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2222,Z5958,Z2222,Z2222⟩,⟨(R u117 Z2788 117),Z7301,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z1016 68),Z3787,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R Z1763 u66 66) u106 106),Z5192,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u42 Z2365 42),Z6234,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u121 Z2942 121),Z7637,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨Z311,Z3230,Z311,Z311⟩,⟨Z1182,(R (R Z4790 u14 14) u78 78),Z1182,Z1182⟩,⟨Z1968,Z5537,Z1968,Z1968⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6548,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),Z3441,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1375 91),(R (R Z4894 u14 14) u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2072,Z5745,Z2072,Z2072⟩,⟨Z2716,Z6978,Z2716,Z2716⟩⟩,⟨⟨(R Z888 u2 2),Z3652,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R Z1551 u78 78),(R (R Z5025 u15 15) u79 79),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2248,Z6022,Z2248,Z2248⟩,⟨(R u117 Z2835 117),Z7430,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u117 Z1064 117),Z3831,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1813 u67 67),Z5259,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2407,Z6300,Z2407,Z2407⟩,⟨(R u121 Z2974 121),Z7674,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z2998 u106 106),Z7682,(R u1 Z13 1)⟩,⟨Z1076,Z3840,Z1076,Z1076⟩,⟨Z1818,Z5277,Z1818,Z1818⟩,⟨Z2418,Z6318,Z2418,Z2418⟩⟩,⟨⟨(R Z330 u67 67),(R Z3235 u64 64),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨(R u32 Z1196 32),(R (R Z4795 u14 14) u78 78),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1974,Z5554,Z1974,Z1974⟩,⟨Z2580,Z6562,Z2580,Z2580⟩⟩,⟨⟨(R u4 Z560 4),Z3470,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1388 91),(R (R Z4899 u14 14) u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2079,Z5791,Z2079,Z2079⟩,⟨(R u53 Z2723 53),Z7017,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z901,Z3686,Z901,Z901⟩,⟨(R u32 Z1562 32),(R (R Z5030 u15 15) u79 79),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2267,Z6046,Z2267,Z2267⟩,⟨(R u117 Z2846 117),Z7440,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R u121 (R u91 Z3041 91) 121),Z7743,(R u4 Z156 4)⟩,⟨Z1108,Z3879,Z1108,Z1108⟩,⟨(R u68 Z1857 68),Z5335,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2450 u79 79),Z6384,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u68 Z366 68),(R u128 Z3304 128),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1235,(R (R Z4841 u14 14) u78 78),Z1235,Z1235⟩,⟨Z2009,Z5660,Z2009,Z2009⟩,⟨Z2646,Z6638,Z2646,Z2646⟩⟩,⟨⟨Z599,Z3517,Z599,Z599⟩,⟨Z1435,(R (R Z4929 u15 15) u79 79),Z1435,Z1435⟩,⟨(R u42 Z2141 42),Z5815,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u117 Z2743 117),Z7079,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u91 Z948 91),Z3725,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u32 Z1623 32),(R (R Z5051 u15 15) u79 79),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2318,Z6118,Z2318,Z2318⟩,⟨(R u128 Z2903 128),Z7475,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨(R u1 Z193 1),(R u128 Z3091 128),Z7834,(R u1 Z193 1)⟩,⟨Z1127,(R (R (R (R Z4744 u14 14) u15 15) u78 78) u79 79),Z1127,Z1127⟩,⟨(R u117 Z1900 117),Z5392,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2478 u64 64),Z6438,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3351,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1299,(R (R Z4858 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2029,Z5695,Z2029,Z2029⟩,⟨Z2673,Z6716,Z2673,Z2673⟩⟩,⟨⟨(R u32 Z777 32),Z3568,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1479,(R (R Z4972 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2207,Z5845,Z2207,Z2207⟩,⟨(R u53 Z2761 53),Z7194,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z989 4),Z3760,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1706,Z5110,Z1706,Z1706⟩,⟨Z2347,Z6190,Z2347,Z2347⟩,⟨(R u121 Z2931 121),Z7527,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R Z3180 u64 64),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1164,(R (R Z4765 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1945,Z5521,Z1945,Z1945⟩,⟨(R u128 Z2497 128),Z6502,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z3412,(R (R (R Z491 u66 66) u78 78) u106 106),(R (R (R Z491 u66 66) u78 78) u106 106)⟩,⟨Z1336,(R (R Z4883 u14 14) u78 78),Z1336,Z1336⟩,⟨Z2056,Z5729,Z2056,Z2056⟩,⟨Z2697,Z6870,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z843 65),Z3633,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1513 32),(R (R Z5005 u15 15) u79 79),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2232,Z5978,Z2232,Z2232⟩,⟨(R u53 Z2808 53),Z7401,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u53 Z1036 53),Z3799,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1782,Z5224,Z1782,Z1782⟩,⟨(R Z2395 u106 106),Z6254,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u57 Z2947 57),Z7643,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u57 Z3010 57),Z7694,(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1088,Z3860,Z1088,Z1088⟩,⟨(R u4 Z1828 4),Z5289,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2428,Z6334,Z2428,Z2428⟩⟩,⟨⟨(R u4 Z335 4),(R u128 Z3245 128),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1205,(R (R Z4814 u14 14) u78 78),Z1205,Z1205⟩,⟨Z1981,Z5560,Z1981,Z1981⟩,⟨Z2599,Z6586,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z566 4),Z3488,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1392 91),(R (R Z4904 u15 15) u79 79),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2083,Z5795,Z2083,Z2083⟩,⟨(R u53 Z2728 53),Z7038,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z911 u66 66),Z3692,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1594,(R (R Z5036 u15 15) u79 79),Z1594,Z1594⟩,⟨Z2278,Z6062,Z2278,Z2278⟩,⟨Z2859,Z7449,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3062,Z7759,(R u68 Z169 68)⟩,⟨Z1115,Z3883,Z1115,Z1115⟩,⟨(R u68 Z1863 68),Z5355,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2455,Z6402,Z2455,Z2455⟩⟩,⟨⟨(R u68 Z373 68),(R u128 (R Z3313 u96 96) 128),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1256 u27 27),(R (R Z4845 u14 14) u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2013,Z5676,Z2013,Z2013⟩,⟨Z2658,Z6656,Z2658,Z2658⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3534,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1450,(R (R Z4934 u15 15) u79 79),Z1450,Z1450⟩,⟨(R u42 Z2151 42),Z5822,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u117 Z2748 117),Z7114,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u91 Z958 91),Z3735,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5064,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2323,Z6134,Z2323,Z2323⟩,⟨(R u57 Z2914 57),Z7480,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3098,Z7849,(R u65 Z208 65)⟩,⟨Z1135,(R (R (R (R Z4748 u14 14) u15 15) u78 78) u79 79),Z1135,Z1135⟩,⟨(R u117 Z1909 117),Z5399,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2485,Z6456,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z424 65),Z3357,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1310,(R (R Z4871 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2038,Z5703,Z2038,Z2038⟩,⟨Z2678,Z6785,Z2678,Z2678⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z3589,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1496,(R (R Z4991 u15 15) u79 79),Z1496,Z1496⟩,⟨Z2213,Z5860,Z2213,Z2213⟩,⟨(R u117 Z2781 117),Z7232,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z1004 68),Z3775,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u42 Z1729 42),Z5134,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2351,Z6206,Z2351,Z2351⟩,⟨(R u121 Z2935 121),Z7567,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R (R Z276 u66 66) u78 78),(R u128 Z3196 128),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1172,(R (R Z4778 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1954,Z5526,Z1954,Z1954⟩,⟨Z2502,Z6518,Z2502,Z2502⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z3418,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1340,(R (R Z4887 u14 14) u78 78),Z1340,Z1340⟩,⟨Z2062,Z5733,Z2062,Z2062⟩,⟨Z2706,Z6925,Z2706,Z2706⟩⟩,⟨⟨Z864,Z3641,Z864,Z864⟩,⟨Z1533,(R (R Z5009 u15 15) u79 79),Z1533,Z1533⟩,⟨Z2238,Z5994,Z2238,Z2238⟩,⟨(R u53 Z2818 53),Z7417,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u53 Z1043 53),Z3806,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1790 u3 3),Z5229,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R (R Z2399 u78 78) u106 106),Z6270,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u57 Z2951 57),Z7649,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3027 121),Z7706,(R u65 Z31 65)⟩,⟨Z1098,Z3866,Z1098,Z1098⟩,⟨(R u4 Z1836 4),Z5310,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2433,Z6354,Z2433,Z2433⟩⟩,⟨⟨(R u4 Z345 4),(R u128 Z3291 128),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1218,(R (R Z4819 u14 14) u78 78),Z1218,Z1218⟩,⟨Z1995,Z5568,Z1995,Z1995⟩,⟨Z2609,Z6610,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z581 68),Z3495,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1407 32),(R (R Z4914 u15 15) u79 79),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u121 Z2121 121),Z5803,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2735 53),Z7053,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z916 u66 66),Z3708,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u32 Z1608 32),(R (R Z5041 u15 15) u79 79),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2292 u106 106),Z6082,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z2881 u64 64),Z7457,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z3075 u64 64),Z7794,(R u68 Z173 68)⟩,⟨Z1119,(R (R (R (R Z4733 u14 14) u15 15) u78 78) u79 79),Z1119,Z1119⟩,⟨(R u53 Z1874 53),Z5359,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2461,Z6412,Z2461,Z2461⟩⟩,⟨⟨Z384,Z3317,Z384,Z384⟩,⟨(R u121 Z1271 121),(R (R Z4850 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2021,Z5682,Z2021,Z2021⟩,⟨Z2665,Z6666,Z2665,Z2665⟩⟩,⟨⟨Z645,Z3550,Z645,Z645⟩,⟨Z1470,(R (R Z4945 u15 15) u79 79),Z1470,Z1470⟩,⟨(R u42 Z2159 42),Z5835,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u117 Z2752 117),Z7129,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z973 4),Z3741,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u1 Z1668 1),Z5082,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2330,Z6150,Z2330,Z2330⟩,⟨(R u57 Z2920 57),Z7486,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),(R u57 (R u53 Z3122 53) 57),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1152,(R (R Z4754 u14 14) u78 78),Z1152,Z1152⟩,⟨(R u117 Z1917 117),Z5404,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2489,Z6470,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z431 65),Z3375,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1319,(R (R Z4875 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2046,Z5720,Z2046,Z2046⟩,⟨Z2683,Z6803,Z2683,Z2683⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z3596,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1500,(R (R Z4996 u15 15) u79 79),Z1500,Z1500⟩,⟨Z2219,Z5872,Z2219,Z2219⟩,⟨(R u117 Z2785 117),Z7266,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z1012 68),Z3782,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1760 u66 66) u106 106),Z5164,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R u42 Z2359 42),Z6218,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u121 Z2939 121),Z7601,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),(R u128 Z3200 128),(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1179,(R (R Z4785 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1964,Z5534,Z1964,Z1964⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6538,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u91 Z535 91),Z3427,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1372 91),(R (R Z4891 u14 14) u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2068,Z5739,Z2068,Z2068⟩,⟨Z2713,Z6943,Z2713,Z2713⟩⟩,⟨⟨Z882,Z3647,Z882,Z882⟩,⟨(R Z1548 u96 96),(R (R Z5022 u15 15) u79 79),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2242,Z6010,Z2242,Z2242⟩,⟨(R u53 Z2822 53),Z7426,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u117 Z1058 117),Z3828,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1803,Z5250,Z1803,Z1803⟩,⟨Z2403,Z6286,Z2403,Z2403⟩,⟨(R u57 Z2955 57),Z7661,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R u121 Z3037 121),Z7727,(R u4 Z152 4)⟩,⟨Z1103,Z3875,Z1103,Z1103⟩,⟨(R u68 Z1848 68),Z5331,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2441,Z6370,Z2441,Z2441⟩⟩,⟨⟨(R u4 Z352 4),(R u128 Z3296 128),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1230 u96 96),(R (R Z4823 u14 14) u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2003,Z5656,Z2003,Z2003⟩,⟨Z2623,Z6620,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z589 68),Z3501,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1423 91),(R (R Z4923 u15 15) u79 79),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2128 121),Z5808,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2739 117),Z7072,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z940 u3 3),Z3716,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u32 Z1614 32),(R (R Z5046 u15 15) u79 79),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2299,Z6102,Z2299,Z2299⟩,⟨Z2891,Z7465,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R u128 Z3085 128),Z7806,(R u1 Z180 1)⟩,⟨Z1123,(R (R (R (R Z4739 u14 14) u15 15) u78 78) u79 79),Z1123,Z1123⟩,⟨(R u53 Z1883 53),Z5371,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2469,Z6426,Z2469,Z2469⟩⟩,⟨⟨(R u1 Z395 1),Z3331,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),(R (R Z4854 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2025,Z5689,Z2025,Z2025⟩,⟨Z2669,Z6684,Z2669,Z2669⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3560,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1474,(R (R Z4967 u15 15) u79 79),Z1474,Z1474⟩,⟨Z2194,Z5839,Z2194,Z2194⟩,⟨(R u53 Z2757 53),Z7134,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z982 4),Z3756,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1694 65),Z5104,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2342,Z6174,Z2342,Z2342⟩,⟨(R u57 Z2927 57),Z7516,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R u121 (R u117 Z3148 117) 121),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1158,(R (R Z4761 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1935,Z5409,Z1935,Z1935⟩,⟨Z2493,Z6482,Z2493,Z2493⟩⟩,⟨⟨Z469,Z3382,Z469,Z469⟩,⟨Z1328,(R (R Z4879 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2052,Z5724,Z2052,Z2052⟩,⟨Z2691,Z6833,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z819 1),Z3619,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1505,(R (R Z5000 u15 15) u79 79),Z1505,Z1505⟩,⟨Z2224,Z5962,Z2224,Z2224⟩,⟨(R u117 Z2789 117),Z7304,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z1018,Z3789,Z1018,Z1018⟩,⟨(R (R Z1764 u66 66) u106 106),Z5194,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,⟨Z2376,Z6238,Z2376,Z2376⟩,⟨(R u121 Z2943 121),Z7638,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨Z317,Z3231,Z317,Z317⟩,⟨(R u32 Z1184 32),(R (R Z4791 u14 14) u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1970,Z5538,Z1970,Z1970⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6550,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),Z3443,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1377 91),(R (R Z4895 u14 14) u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2073,Z5748,Z2073,Z2073⟩,⟨Z2717,Z6986,Z2717,Z2717⟩⟩,⟨⟨(R Z890 u2 2),Z3674,(R Z890 u2 2),(R Z890 u2 2)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5026 u15 15) u79 79),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2249,Z6030,Z2249,Z2249⟩,⟨(R u117 Z2836 117),Z7431,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u117 Z1065 117),Z3833,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1814 u67 67),Z5260,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2409,Z6302,Z2409,Z2409⟩,⟨(R u121 Z2976 121),Z7675,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z3000 57),Z7685,(R u1 Z14 1)⟩,⟨Z1077,Z3854,Z1077,Z1077⟩,⟨(R u4 Z1822 4),Z5280,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2423 u15 15),Z6322,(R Z2423 u15 15),(R Z2423 u15 15)⟩⟩,⟨⟨(R (R Z332 u67 67) u79 79),Z3237,(R (R Z332 u67 67) u79 79),(R (R Z332 u67 67) u79 79)⟩,⟨(R u32 Z1197 32),(R (R Z4796 u14 14) u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1975,Z5557,Z1975,Z1975⟩,⟨Z2581,Z6570,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z561 4),Z3471,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1389 91),(R (R Z4901 u14 14) u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2080,Z5792,Z2080,Z2080⟩,⟨(R u53 Z2724 53),Z7023,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z903,Z3689,Z903,Z903⟩,⟨Z1568,(R (R Z5031 u15 15) u79 79),Z1568,Z1568⟩,⟨Z2273,Z6050,Z2273,Z2273⟩,⟨(R u117 Z2847 117),Z7441,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3052,Z7744,(R u4 Z157 4)⟩,⟨Z1110,Z3880,Z1110,Z1110⟩,⟨(R u68 Z1859 68),Z5337,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2451 u79 79),Z6386,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u68 Z367 68),(R u128 Z3307 128),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R (R Z4842 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2010,Z5661,Z2010,Z2010⟩,⟨Z2647,Z6642,Z2647,Z2647⟩⟩,⟨⟨Z618,Z3521,Z618,Z618⟩,⟨Z1436,(R (R Z4930 u15 15) u79 79),Z1436,Z1436⟩,⟨(R u42 Z2143 42),Z5816,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u117 Z2744 117),Z7080,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u91 Z952 91),Z3729,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5052 u15 15) u79 79),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2319,Z6122,Z2319,Z2319⟩,⟨Z2904,Z7476,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),(R u128 Z3095 128),Z7837,(R u65 Z202 65)⟩,⟨Z1128,(R (R (R (R Z4745 u14 14) u15 15) u78 78) u79 79),Z1128,Z1128⟩,⟨(R u117 Z1903 117),Z5395,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2480 u64 64),Z6442,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3352,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1300,(R (R Z4868 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2030,Z5698,Z2030,Z2030⟩,⟨Z2674,Z6725,Z2674,Z2674⟩⟩,⟨⟨(R u32 Z778 32),Z3581,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1481,(R (R Z4973 u15 15) u79 79),Z1481,Z1481⟩,⟨Z2210,Z5854,Z2210,Z2210⟩,⟨(R u53 Z2762 53),Z7196,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z990 4),Z3761,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1712,Z5112,Z1712,Z1712⟩,⟨Z2348,Z6196,Z2348,Z2348⟩,⟨(R u121 Z2932 121),Z7553,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨Z264,(R Z3181 u64 64),Z264,Z264⟩,⟨Z1165,(R (R Z4772 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1947,Z5523,Z1947,Z1947⟩,⟨Z2498,Z6506,Z2498,Z2498⟩⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z3413,(R (R (R Z492 u66 66) u78 78) u106 106),(R (R (R Z492 u66 66) u78 78) u106 106)⟩,⟨Z1337,(R (R Z4884 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2058,Z5730,Z2058,Z2058⟩,⟨Z2699,Z6871,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z845 65),Z3635,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1515 32),(R (R Z5006 u15 15) u79 79),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2233,Z5982,Z2233,Z2233⟩,⟨(R u53 Z2809 53),Z7405,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u53 Z1038 53),Z3800,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1787 u3 3),Z5226,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6258,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u57 Z2948 57),Z7646,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u57 Z3011 57),Z7699,(R u65 Z28 65)⟩,⟨Z1090,Z3861,Z1090,Z1090⟩,⟨(R u4 Z1831 4),Z5294,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2429,Z6338,Z2429,Z2429⟩⟩,⟨⟨(R u4 Z339 4),(R u128 Z3246 128),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1209,(R (R Z4815 u14 14) u78 78),Z1209,Z1209⟩,⟨Z1982,Z5561,Z1982,Z1982⟩,⟨Z2602,Z6594,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z574 68),Z3489,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1393 91),(R (R Z4907 u15 15) u79 79),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5796,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u53 Z2729 53),Z7042,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z913 u66 66),Z3694,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u91 Z1597 91),(R (R Z5038 u15 15) u79 79),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2289 u106 106),Z6070,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z2866,Z7450,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3072,Z7760,(R u68 Z170 68)⟩,⟨Z1116,Z3884,Z1116,Z1116⟩,⟨(R u68 Z1864 68),Z5356,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2456,Z6404,Z2456,Z2456⟩⟩,⟨⟨(R u68 Z377 68),(R u128 (R Z3314 u96 96) 128),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4846 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2014,Z5677,Z2014,Z2014⟩,⟨Z2660,Z6658,Z2660,Z2660⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3536,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1459,(R (R Z4935 u15 15) u79 79),Z1459,Z1459⟩,⟨(R u42 Z2153 42),Z5823,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u117 Z2749 117),Z7122,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u91 Z961 91),Z3737,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5065,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2325,Z6138,Z2325,Z2325⟩,⟨(R u57 Z2916 57),Z7481,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3102,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1137,(R (R (R (R Z4749 u14 14) u15 15) u78 78) u79 79),Z1137,Z1137⟩,⟨(R u117 Z1911 117),Z5401,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u128 Z2486 128),Z6458,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u65 Z427 65),Z3359,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1311,(R (R Z4872 u14 14) u78 78),Z1311,Z1311⟩,⟨Z2039,Z5717,Z2039,Z2039⟩,⟨Z2679,Z6787,Z2679,Z2679⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),Z3591,(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1497,(R (R Z4993 u15 15) u79 79),Z1497,Z1497⟩,⟨Z2215,Z5864,Z2215,Z2215⟩,⟨(R u117 Z2782 117),Z7234,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z1006 68),Z3776,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1735 u2 2),Z5157,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u42 Z2353 42),Z6210,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u121 Z2936 121),Z7574,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R (R Z279 u66 66) u78 78),(R u128 Z3197 128),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1176,(R (R Z4779 u14 14) u78 78),Z1176,Z1176⟩,⟨Z1959,Z5527,Z1959,Z1959⟩,⟨Z2507,Z6522,Z2507,Z2507⟩⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u27 27),Z3422,(R (R (R Z518 u3 3) u15 15) u27 27),(R (R (R Z518 u3 3) u15 15) u27 27)⟩,⟨(R u91 Z1368 91),(R (R Z4888 u14 14) u78 78),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2064,Z5736,Z2064,Z2064⟩,⟨Z2707,Z6934,Z2707,Z2707⟩⟩,⟨⟨Z871,Z3642,Z871,Z871⟩,⟨Z1535,(R (R Z5010 u15 15) u79 79),Z1535,Z1535⟩,⟨Z2239,Z5998,Z2239,Z2239⟩,⟨(R u53 Z2819 53),Z7420,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z1044,Z3823,Z1044,Z1044⟩,⟨Z1796,Z5230,Z1796,Z1796⟩,⟨(R (R Z2400 u78 78) u106 106),Z6274,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7655,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3028 121),Z7712,(R u65 Z32 65)⟩,⟨Z1100,Z3868,Z1100,Z1100⟩,⟨(R u4 Z1837 4),Z5312,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2435,Z6358,Z2435,Z2435⟩⟩,⟨⟨(R u4 Z346 4),(R u128 Z3292 128),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1221,(R (R Z4820 u14 14) u78 78),Z1221,Z1221⟩,⟨Z1998,Z5570,Z1998,Z1998⟩,⟨Z2610,Z6612,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z583 68),Z3496,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1412 32),(R (R Z4915 u15 15) u79 79),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u121 Z2123 121),Z5804,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2736 53),Z7068,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z917,Z3710,Z917,Z917⟩,⟨(R u32 Z1609 32),(R (R Z5042 u15 15) u79 79),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2293,Z6086,Z2293,Z2293⟩,⟨(R Z2883 u64 64),Z7458,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z3078 u64 64),Z7797,(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1120,(R (R (R (R Z4734 u14 14) u15 15) u78 78) u79 79),Z1120,Z1120⟩,⟨(R u53 Z1877 53),Z5365,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2463,Z6414,Z2463,Z2463⟩⟩,⟨⟨Z387,Z3319,Z387,Z387⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4851 u14 14) u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2022,Z5685,Z2022,Z2022⟩,⟨Z2666,Z6674,Z2666,Z2666⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3553,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1471,(R (R Z4946 u15 15) u79 79),Z1471,Z1471⟩,⟨(R u42 Z2161 42),Z5836,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u53 Z2754 53),Z7131,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z976 4),Z3750,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1680,Z5085,Z1680,Z1680⟩,⟨Z2332,Z6154,Z2332,Z2332⟩,⟨(R u57 Z2921 57),Z7501,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),(R u57 (R u53 Z3123 53) 57),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1153,(R (R Z4756 u14 14) u78 78),Z1153,Z1153⟩,⟨Z1924,Z5405,Z1924,Z1924⟩,⟨(R u128 Z2490 128),Z6474,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨Z436,Z3376,Z436,Z436⟩,⟨Z1325,(R (R Z4876 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2047,Z5721,Z2047,Z2047⟩,⟨Z2684,Z6823,Z2684,Z2684⟩⟩,⟨⟨Z811,Z3613,Z811,Z811⟩,⟨(R u32 Z1501 32),(R (R Z4997 u15 15) u79 79),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2220,Z5947,Z2220,Z2220⟩,⟨(R u117 Z2786 117),Z7279,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z1013 68),Z3784,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1761 u66 66),Z5167,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u42 Z2360 42),Z6222,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u121 Z2940 121),Z7619,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z3209,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨Z1180,(R (R Z4787 u14 14) u78 78),Z1180,Z1180⟩,⟨Z1965,Z5535,Z1965,Z1965⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6542,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z3428,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u91 Z1373 91),(R (R Z4892 u14 14) u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2070,Z5740,Z2070,Z2070⟩,⟨Z2714,Z6967,Z2714,Z2714⟩⟩,⟨⟨(R Z885 u2 2),Z3649,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5023 u15 15) u79 79),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u42 Z2243 42),Z6014,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u117 Z2833 117),Z7428,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u117 Z1059 117),Z3829,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1805,Z5251,Z1805,Z1805⟩,⟨Z2404,Z6294,Z2404,Z2404⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7665,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R u121 (R u91 Z3038 91) 121),Z7728,(R u4 Z153 4)⟩,⟨Z1104,Z3876,Z1104,Z1104⟩,⟨(R u68 Z1851 68),Z5332,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2444,Z6374,Z2444,Z2444⟩⟩,⟨⟨(R u4 Z353 4),(R u128 Z3298 128),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1232 u96 96),(R (R Z4824 u14 14) u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2005,Z5657,Z2005,Z2005⟩,⟨Z2634,Z6622,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z590 68),Z3503,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1424 91),(R (R Z4925 u15 15) u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2131 u106 106),Z5809,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2740 117),Z7076,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z3718,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨(R u32 Z1617 32),(R (R Z5047 u15 15) u79 79),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2302,Z6106,Z2302,Z2302⟩,⟨(R u128 Z2893 128),Z7466,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3087,Z7812,(R u1 Z181 1)⟩,⟨Z1124,(R (R (R (R Z4740 u14 14) u15 15) u78 78) u79 79),Z1124,Z1124⟩,⟨(R u53 Z1885 53),Z5384,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2472,Z6430,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z398 1),Z3337,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R (R Z4855 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2026,Z5691,Z2026,Z2026⟩,⟨Z2670,Z6690,Z2670,Z2670⟩⟩,⟨⟨(R Z650 u78 78),Z3563,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1475,(R (R Z4968 u15 15) u79 79),Z1475,Z1475⟩,⟨Z2196,Z5841,Z2196,Z2196⟩,⟨(R u53 Z2758 53),Z7159,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z984 4),Z3757,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1698 65),Z5106,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2344,Z6178,Z2344,Z2344⟩,⟨(R u57 Z2928 57),Z7518,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R u121 (R u117 Z3149 117) 121),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1160,(R (R Z4762 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1937,Z5410,Z1937,Z1937⟩,⟨(R u128 Z2494 128),Z6486,(R u128 Z2494 128),(R u128 Z2494 128)⟩⟩,⟨⟨(R (R Z487 u66 66) u78 78),Z3384,(R (R Z487 u66 66) u78 78),(R (R Z487 u66 66) u78 78)⟩,⟨Z1330,(R (R Z4880 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2053,Z5725,Z2053,Z2053⟩,⟨Z2692,Z6835,Z2692,Z2692⟩⟩,⟨⟨(R u1 Z825 1),Z3620,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1507,(R (R Z5001 u15 15) u79 79),Z1507,Z1507⟩,⟨Z2225,Z5966,Z2225,Z2225⟩,⟨Z2805,Z7347,Z2805,Z2805⟩⟩,⟨⟨Z1023,Z3793,Z1023,Z1023⟩,⟨Z1765,Z5199,Z1765,Z1765⟩,⟨Z2377,Z6242,Z2377,Z2377⟩,⟨(R u121 Z2944 121),Z7639,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨Z323,(R Z3232 u64 64),Z323,Z323⟩,⟨Z1186,(R (R Z4792 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1971,Z5540,Z1971,Z1971⟩,⟨Z2560,Z6552,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z554 4),Z3445,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1378 91),(R (R Z4896 u14 14) u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2076,Z5750,Z2076,Z2076⟩,⟨Z2718,Z6988,Z2718,Z2718⟩⟩,⟨⟨Z895,Z3675,Z895,Z895⟩,⟨Z1553,(R (R Z5027 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u42 Z2254 42),Z6034,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u117 Z2843 117),Z7434,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u117 Z1067 117),Z3835,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1815 u67 67),Z5261,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2412,Z6306,Z2412,Z2412⟩,⟨(R u121 Z2977 121),Z7676,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3001 57),Z7691,(R u1 Z15 1)⟩,⟨Z1082,Z3858,Z1082,Z1082⟩,⟨(R u4 Z1825 4),Z5283,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2425 u15 15),Z6326,(R Z2425 u15 15),(R Z2425 u15 15)⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),(R u128 Z3243 128),(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨(R u32 Z1200 32),(R (R Z4797 u14 14) u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1976,Z5558,Z1976,Z1976⟩,⟨Z2582,Z6578,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z563 4),Z3472,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1390 91),(R (R Z4902 u14 14) u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2081,Z5793,Z2081,Z2081⟩,⟨(R u53 Z2725 53),Z7024,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z905,Z3690,Z905,Z905⟩,⟨(R u91 Z1590 91),(R (R Z5034 u15 15) u79 79),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2274,Z6054,Z2274,Z2274⟩,⟨(R u117 Z2848 117),Z7447,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3060,Z7745,(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1113,Z3881,Z1113,Z1113⟩,⟨(R u68 Z1860 68),Z5339,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2452 u79 79),Z6390,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u68 Z371 68),(R u128 Z3311 128),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1253 57),(R (R Z4843 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2011,Z5674,Z2011,Z2011⟩,⟨Z2648,Z6646,Z2648,Z2648⟩⟩,⟨⟨Z619,Z3527,Z619,Z619⟩,⟨(R Z1446 u96 96),(R (R Z4932 u15 15) u79 79),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u42 Z2147 42),Z5818,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u117 Z2745 117),Z7089,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u91 Z954 91),Z3732,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5056 u15 15) u79 79),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2320,Z6126,Z2320,Z2320⟩,⟨(R u128 Z2905 128),Z7477,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),(R u128 Z3096 128),Z7838,(R u65 Z206 65)⟩,⟨Z1129,(R (R (R (R Z4746 u14 14) u15 15) u78 78) u79 79),Z1129,Z1129⟩,⟨(R u117 Z1905 117),Z5397,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u128 Z2483 128),Z6450,(R u128 Z2483 128),(R u128 Z2483 128)⟩⟩,⟨⟨(R u65 Z421 65),Z3353,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,(R (R Z4869 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2032,Z5699,Z2032,Z2032⟩,⟨Z2675,Z6745,Z2675,Z2675⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z3585,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1487,(R (R Z4974 u15 15) u79 79),Z1487,Z1487⟩,⟨Z2211,Z5855,Z2211,Z2211⟩,⟨(R u53 Z2763 53),Z7197,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z999 68),Z3762,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u42 Z1720 42),Z5127,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u42 Z2349 42),Z6202,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u121 Z2933 121),Z7554,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨Z270,(R Z3182 u64 64),Z270,Z270⟩,⟨Z1166,(R (R Z4776 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1948,Z5524,Z1948,Z1948⟩,⟨(R u128 Z2499 128),Z6510,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z493,Z3415,Z493,Z493⟩,⟨Z1338,(R (R Z4885 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2059,Z5731,Z2059,Z2059⟩,⟨Z2700,Z6878,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z849 65),Z3637,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1518,(R (R Z5007 u15 15) u79 79),Z1518,Z1518⟩,⟨Z2236,Z5986,Z2236,Z2236⟩,⟨(R u53 Z2810 53),Z7406,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u53 Z1039 53),Z3801,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R Z1788 u3 3),Z5227,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6262,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7647,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u57 Z3013 57),Z7702,(R u65 Z29 65)⟩,⟨Z1093,Z3862,Z1093,Z1093⟩,⟨(R u4 Z1833 4),Z5296,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2430,Z6342,Z2430,Z2430⟩⟩,⟨⟨(R u4 Z340 4),(R u128 Z3247 128),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1211,(R (R Z4817 u14 14) u78 78),Z1211,Z1211⟩,⟨Z1984,Z5564,Z1984,Z1984⟩,⟨Z2607,Z6602,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z577 68),Z3491,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R (R Z4912 u15 15) u79 79),Z1394,Z1394⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5801,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u53 Z2731 53),Z7047,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z914 u66 66),Z3696,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z5039 u15 15) u79 79),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2290 u106 106),Z6074,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z2878,Z7455,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z3073 u64 64),Z7764,(R u68 Z171 68)⟩,⟨Z1117,Z3885,Z1117,Z1117⟩,⟨Z1865,Z5357,Z1865,Z1865⟩,⟨Z2458,Z6406,Z2458,Z2458⟩⟩,⟨⟨(R u68 Z378 68),(R u128 (R Z3315 u96 96) 128),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),(R (R Z4847 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2016,Z5679,Z2016,Z2016⟩,⟨Z2661,Z6662,Z2661,Z2661⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3539,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1464,(R (R Z4938 u15 15) u79 79),Z1464,Z1464⟩,⟨(R u42 Z2154 42),Z5826,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u117 Z2750 117),Z7123,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z966 u67 67),Z3738,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1659,Z5068,Z1659,Z1659⟩,⟨Z2326,Z6142,Z2326,Z2326⟩,⟨(R u57 Z2917 57),Z7483,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),(R u57 (R u53 Z3110 53) 57),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,(R (R (R (R Z4750 u14 14) u15 15) u78 78) u79 79),Z1146,Z1146⟩,⟨(R u117 Z1913 117),Z5402,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2487,Z6462,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z428 65),Z3372,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1313,(R (R Z4873 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2040,Z5718,Z2040,Z2040⟩,⟨Z2680,Z6789,Z2680,Z2680⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z3593,(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1498,(R (R Z4994 u15 15) u79 79),Z1498,Z1498⟩,⟨Z2216,Z5866,Z2216,Z2216⟩,⟨(R u117 Z2783 117),Z7242,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z1008 68),Z3778,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1744,Z5159,Z1744,Z1744⟩,⟨(R u42 Z2354 42),Z6212,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u121 Z2937 121),Z7576,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R (R Z280 u66 66) u78 78),(R u128 Z3198 128),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1177,(R (R Z4780 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1961,Z5528,Z1961,Z1961⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6526,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z523,Z3424,Z523,Z523⟩,⟨(R u91 Z1369 91),(R (R Z4889 u14 14) u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2066,Z5737,Z2066,Z2066⟩,⟨Z2709,Z6940,Z2709,Z2709⟩⟩,⟨⟨Z873,Z3644,Z873,Z873⟩,⟨Z1544,(R (R Z5011 u15 15) u79 79),Z1544,Z1544⟩,⟨Z2240,Z6002,Z2240,Z2240⟩,⟨(R u53 Z2820 53),Z7423,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u117 Z1053 117),Z3826,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1797,Z5233,Z1797,Z1797⟩,⟨Z2401,Z6278,Z2401,Z2401⟩,⟨(R u57 Z2953 57),Z7656,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 (R u91 Z3029 91) 121),Z7719,(R u65 Z33 65)⟩,⟨Z1101,Z3873,Z1101,Z1101⟩,⟨(R u4 Z1838 4),Z5328,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2438,Z6362,Z2438,Z2438⟩⟩,⟨⟨(R u4 Z347 4),(R u128 Z3293 128),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1224,(R (R Z4821 u14 14) u78 78),Z1224,Z1224⟩,⟨Z2000,Z5572,Z2000,Z2000⟩,⟨Z2611,Z6614,Z2611,Z2611⟩⟩,⟨⟨(R u68 Z586 68),Z3498,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1413 32),(R (R Z4918 u15 15) u79 79),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u121 Z2125 121),Z5806,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2737 117),Z7070,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z924,Z3712,Z924,Z924⟩,⟨(R u32 Z1611 32),(R (R Z5044 u15 15) u79 79),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2294 u106 106),Z6090,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z2884 u64 64),Z7462,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨Z175,(R u128 Z3083 128),Z7804,Z175⟩,⟨Z1121,(R (R (R (R Z4735 u14 14) u15 15) u78 78) u79 79),Z1121,Z1121⟩,⟨(R u53 Z1879 53),Z5366,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2465,Z6418,Z2465,Z2465⟩⟩,⟨⟨(R u1 Z389 1),Z3323,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4852 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2023,Z5687,Z2023,Z2023⟩,⟨Z2667,Z6678,Z2667,Z2667⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3557,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1472,(R (R Z4947 u15 15) u79 79),Z1472,Z1472⟩,⟨(R u42 Z2162 42),Z5837,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u53 Z2755 53),Z7132,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z978 4),Z3753,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1689 65),Z5087,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2334,Z6158,Z2334,Z2334⟩,⟨(R u57 Z2922 57),Z7506,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨Z225,(R u121 (R u117 Z3136 117) 121),Z225,Z225⟩,⟨Z1154,(R (R Z4759 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1926,Z5407,Z1926,Z1926⟩,⟨Z2491,Z6476,Z2491,Z2491⟩⟩,⟨⟨Z440,Z3378,Z440,Z440⟩,⟨Z1326,(R (R Z4877 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2050,Z5722,Z2050,Z2050⟩,⟨Z2689,Z6825,Z2689,Z2689⟩⟩,⟨⟨(R u1 Z814 1),Z3614,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1502 32),(R (R Z4998 u15 15) u79 79),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2221,Z5954,Z2221,Z2221⟩,⟨(R u117 Z2787 117),Z7299,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z1015 68),Z3786,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z1762 u66 66) u106 106),Z5190,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2362,Z6226,Z2362,Z2362⟩,⟨(R u121 Z2941 121),Z7633,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R (R Z306 u3 3) u15 15),Z3211,(R (R Z306 u3 3) u15 15),(R (R Z306 u3 3) u15 15)⟩,⟨Z1181,(R (R Z4788 u14 14) u78 78),Z1181,Z1181⟩,⟨Z1966,Z5536,Z1966,Z1966⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6546,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z546,Z3430,Z546,Z546⟩,⟨(R u91 Z1374 91),(R (R Z4893 u14 14) u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2071,Z5743,Z2071,Z2071⟩,⟨Z2715,Z6976,Z2715,Z2715⟩⟩,⟨⟨(R Z887 u2 2),Z3651,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5024 u15 15) u79 79),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u42 Z2245 42),Z6018,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u117 Z2834 117),Z7429,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u117 Z1062 117),Z3830,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1808,Z5253,Z1808,Z1808⟩,⟨Z2406,Z6298,Z2406,Z2406⟩,⟨(R u121 Z2973 121),Z7667,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R u121 Z3039 121),Z7730,(R u4 Z154 4)⟩,⟨Z1105,Z3877,Z1105,Z1105⟩,⟨(R u68 Z1853 68),Z5333,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2448,Z6378,Z2448,Z2448⟩⟩,⟨⟨(R u68 Z361 68),(R u128 Z3301 128),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1233 u96 96),(R (R Z4838 u14 14) u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2007,Z5658,Z2007,Z2007⟩,⟨Z2635,Z6630,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z592 68),Z3505,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1429 91),(R (R Z4926 u15 15) u79 79),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u42 Z2138 42),Z5811,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u117 Z2741 117),Z7077,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z942 u3 3) u27 27),Z3719,(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨(R u32 Z1618 32),(R (R Z5048 u15 15) u79 79),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2310,Z6110,Z2310,Z2310⟩,⟨Z2897,Z7468,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R u128 Z3089 128),Z7824,(R u1 Z186 1)⟩,⟨Z1125,(R (R (R (R Z4742 u14 14) u15 15) u78 78) u79 79),Z1125,Z1125⟩,⟨(R u53 Z1887 53),Z5388,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R Z2475 u64 64),Z6432,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z3339,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1288,(R (R Z4856 u14 14) u78 78),Z1288,Z1288⟩,⟨Z2027,Z5693,Z2027,Z2027⟩,⟨Z2671,Z6694,Z2671,Z2671⟩⟩,⟨⟨(R Z651 u79 79),Z3564,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1476,(R (R Z4970 u15 15) u79 79),Z1476,Z1476⟩,⟨Z2198,Z5843,Z2198,Z2198⟩,⟨(R u53 Z2759 53),Z7160,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z986 4),Z3758,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1700 65),Z5107,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2345,Z6182,Z2345,Z2345⟩,⟨(R u57 Z2929 57),Z7520,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R Z251 u2 2),Z3158,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1161,(R (R Z4763 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1939,Z5412,Z1939,Z1939⟩,⟨Z2495,Z6494,Z2495,Z2495⟩⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z3385,(R (R (R Z488 u66 66) u78 78) u106 106),(R (R (R Z488 u66 66) u78 78) u106 106)⟩,⟨Z1331,(R (R Z4881 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2054,Z5727,Z2054,Z2054⟩,⟨Z2693,Z6836,Z2693,Z2693⟩⟩,⟨⟨(R u1 Z828 1),Z3621,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1509,(R (R Z5003 u15 15) u79 79),Z1509,Z1509⟩,⟨Z2226,Z5970,Z2226,Z2226⟩,⟨Z2806,Z7398,Z2806,Z2806⟩⟩,⟨⟨(R u53 Z1027 53),Z3794,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1768,Z5200,Z1768,Z1768⟩,⟨Z2382,Z6246,Z2382,Z2382⟩,⟨(R u121 Z2945 121),Z7640,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R Z3233 u64 64),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨(R u32 Z1190 32),(R (R Z4793 u14 14) u78 78),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1972,Z5551,Z1972,Z1972⟩,⟨Z2575,Z6554,Z2575,Z2575⟩⟩,⟨⟨(R u4 Z555 4),Z3446,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1379 91),(R (R Z4897 u14 14) u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2077,Z5751,Z2077,Z2077⟩,⟨(R u53 Z2721 53),Z6995,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z897,Z3683,Z897,Z897⟩,⟨(R u32 Z1555 32),(R (R Z5028 u15 15) u79 79),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u42 Z2256 42),Z6038,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u117 Z2844 117),Z7438,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u117 Z1069 117),Z3837,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1816 u67 67),Z5263,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2413,Z6310,Z2413,Z2413⟩,⟨(R u121 Z2979 121),Z7678,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43785 ok43785)
