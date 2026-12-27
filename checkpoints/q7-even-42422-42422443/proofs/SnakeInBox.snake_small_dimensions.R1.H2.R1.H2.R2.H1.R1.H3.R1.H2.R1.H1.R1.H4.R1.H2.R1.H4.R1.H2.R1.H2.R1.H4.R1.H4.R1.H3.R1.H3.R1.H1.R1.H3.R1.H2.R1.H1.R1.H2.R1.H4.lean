import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s17087 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 9297942734051098345516) (lf 155659) (lf 155659)) (node (lf 91277957943850287122169870) (lf 120960238452816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 52232775721031) (lf 3359035)) (node (node (lf 7453250302387237781643) (lf 131949449314388) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 104466222637226) (lf 12986944728738600517664) (lf 3473789)) (node (node (lf 5972893717) (lf 6936669407425293664276) (lf 5972893717) (lf 5972893717)) (lf 1026932878448541828) (lf 7584194661) (lf 1135006071070359604)) (node (node (lf 8412526037914533249156) (lf 7969849211738563002400) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1695823) (lf 1693419988130136120) (lf 12482936890))) (node (node (node (lf 7158066364012550996100) (lf 1008900882987483180) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3288719405) (lf 103972048137830297584074776) (lf 3178833)) (node (node (lf 7600842263877932630150) (lf 8117234002149041668108) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 499757) (lf 1013430876934635680) (lf 13691297868)) (node (node (lf 1270046982567772170) (lf 7969840197942238478356) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 5436416069) (lf 15906676909) (lf 8926314580)) (node (node (lf 3825606697) (lf 104464745218086) (lf 3825606697) (lf 3825606697)) (lf 122609439694991) (lf 69826438225983) (lf 13691191372))) (node (node (node (lf 1630343) (lf 7600977391653600460852) (lf 1630343) (lf 1630343)) (lf 29140480991253) (lf 53332555767885) (lf 3514795)) (node (node (lf 11879456911) (lf 7969840193544191967244) (lf 11879456911) (lf 11879456911)) (lf 4228341807) (lf 13208364209366475784230) (lf 16107217008)) (node (node (lf 6241394709) (lf 101165136543766) (lf 6241394709) (lf 6241394709)) (lf 5302231115) (lf 16040714415) (lf 112161729380396)) (node (node (lf 11745468587) (lf 104465953177656) (lf 11745468587) (lf 11745468587)) (lf 101553901283135817486237712) (lf 3162383) (lf 16107044948))) (node (node (node (lf 1646737) (lf 8855364999165921312826) (lf 1646737) (lf 1646737)) (lf 1564839) (lf 69825498701903) (lf 3482023)) (node (node (lf 5704687637) (lf 91268994875406) (lf 5704687637) (lf 5704687637)) (lf 1441185969646010416) (lf 909421) (lf 918828890909671468)) (node (node (lf 15033704600) (lf 118757591285786) (lf 15033704600) (lf 15033704600)) (lf 100344827939109294114947084) (lf 958563) (lf 123156980039726)) (node (node (lf 103915728511117) (lf 108864402407486) (lf 103915728511117) (lf 103915728511117)) (lf 8855378520966094717072) (lf 3195163) (lf 15301656676)))) (node (node (node (node (lf 548899) (lf 8855247897879028072492) (lf 548899) (lf 548899)) (node (lf 131403519221927) (lf 122060286967896) (lf 131403519221927) (lf 131403519221927)) (lf 12617996333166656897094) (lf 3350935)) (node (node (lf 112711552835723) (lf 1135030259721961558) (lf 112711552835723) (lf 112711552835723)) (lf 104466155389082) (lf 123710025212065) (lf 3383707)) (node (node (lf 10268893333) (lf 6493974571253223391252) (lf 10268893333) (lf 10268893333)) (lf 98530627489893313900199942) (lf 8389501029) (lf 1026922978548154426)) (node (node (lf 88859811084653856798556166) (lf 118757993938976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 52232238784527) (lf 2072701) (lf 12483084346))) (node (node (node (lf 565253) (lf 8264952088618760306734) (lf 565253) (lf 565253)) (lf 7583703057) (lf 14564262040) (lf 3342673)) (node (node (lf 1140973581) (lf 6493947545257412608012) (lf 1140973581) (lf 1140973581)) (lf 68723570810925) (lf 57731139018789) (lf 13825064967)) (node (node (lf 2214813717) (lf 8191237155624174780436) (lf 2214813717) (lf 2214813717)) (lf 7047094345) (lf 9298240007367613317292) (lf 8926314582)) (node (node (lf 11879653543) (lf 7969849220534656024624) (lf 11879653543) (lf 11879653543)) (lf 8781587041621250719886) (lf 14093884496544365527102) (lf 13825130574))) (node (node (node (lf 598057) (lf 8855364995867386429492) (lf 598057) (lf 598057)) (lf 93091568025196665124454420) (lf 8389402717) (lf 3457381)) (node (node (lf 14026940557) (lf 107761535320076) (lf 14026940557) (lf 14026940557)) (lf 12819325103) (lf 66528037642343) (lf 983047)) (node (node (lf 4093812749) (lf 6936696432321592819738) (lf 4093812749) (lf 4093812749)) (lf 13758980235) (lf 13577312605488510992464) (lf 123156845821996)) (node (node (lf 11745452171) (lf 120958627840056) (lf 11745452171) (lf 11745452171)) (lf 132505178595533) (lf 3293455) (lf 15033172054))) (node (node (node (lf 7379454317793767374980) (lf 1008908579568877626) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 8120639541) (lf 15034212558) (lf 3375481)) (node (node (lf 810731505810817156) (lf 101164599672846) (lf 810731505810817156) (lf 810731505810817156)) (lf 4765294659) (lf 909355) (lf 1080958477495304236)) (node (node (lf 1335331) (lf 90170691190816) (lf 1335331) (lf 1335331)) (lf 121510062301381) (lf 13651140117477859147826) (lf 138550143057966)) (node (node (lf 6936768500368374268044) (lf 122058542137406) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5839167571) (lf 3162407) (lf 15301853284)))) (node (node (node (node (lf 1138823) (lf 8265060173910305767468) (lf 1138823) (lf 1138823)) (lf 7010555477762724118670) (lf 53332287348821) (lf 3195205)) (node (node (lf 918828891447050372) (lf 12348842040) (lf 918828891447050372) (lf 918828891447050372)) (lf 499771) (lf 123709890961617) (lf 3539327)) (node (node (lf 10805780629) (lf 8117306064141126238228) (lf 10805780629) (lf 10805780629)) (lf 927851487757353094) (lf 8389500973) (lf 1026932874152804428)) (node (node (lf 1384489) (lf 96768029491236) (lf 1384489) (lf 1384489)) (lf 114912858300559) (lf 14020088513050138345532) (lf 12483280954))) (node (node (node (lf 1613957) (lf 1026916379398012974) (lf 1613957) (lf 1613957)) (lf 797232803100295312) (lf 14967087259) (lf 3178841)) (node (node (lf 2214731789) (lf 6936696424625011425292) (lf 2214731789) (lf 2214731789)) (lf 139100906021045) (lf 128108474179749) (lf 1089622)) (node (node (lf 1812111373) (lf 120956211920916) (lf 1812111373) (lf 1812111373)) (lf 14564270279) (lf 7584211023) (lf 1135032459349426276)) (node (node (lf 15637749925) (lf 108863462883376) (lf 15637749925) (lf 15637749925)) (lf 1712209) (lf 3547567) (lf 131955220676686))) (node (node (node (lf 1384583) (lf 1008905279423381556) (lf 1384583) (lf 1384583)) (lf 103366442524836) (lf 8389369933) (lf 3457383)) (node (node (lf 1204243) (lf 122055186694156) (lf 1204243) (lf 1204243)) (lf 4228358177) (lf 66528037642281) (lf 16912539772)) (node (node (lf 10478164998020239933460) (lf 8117360110635189665818) (lf 10478164998020239933460) (lf 10478164998020239933460)) (lf 1663171) (lf 132507057856721) (lf 11543707692)) (node (node (lf 26941055082509) (lf 107764756545596) (lf 26941055082509) (lf 26941055082509)) (lf 123709085573265) (lf 3227925) (lf 983126))) (node (node (node (lf 9597722763) (lf 1008918473160163404) (lf 9597722763) (lf 9597722763)) (lf 1531963) (lf 53332690018385) (lf 3473785)) (node (node (lf 10256777027746147745798) (lf 107761669537806) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1613893) (lf 1958125) (lf 1080959577141149742)) (node (node (lf 1351717) (lf 7969786161343779700768) (lf 1351717) (lf 1351717)) (lf 121509793800333) (lf 8121131061) (lf 123157382692916)) (node (node (lf 8707709974640019669132) (lf 114362363281476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 51133264076821) (lf 3375405) (lf 1032294)))) (node (node (node (node (lf 1335435) (lf 94566456393772) (lf 1335435) (lf 1335435)) (lf 8781505959783715618958) (lf 66526426882073) (lf 3342663)) (node (node (lf 81605370723237347941498886) (lf 5903624713299868942348) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 8389107771) (lf 1013431976714764496) (lf 12080021509)) (node (node (lf 14563942553) (lf 8117360107336654782484) (lf 14563942553) (lf 14563942553)) (lf 4899528773) (lf 16175177933) (lf 1135019265209892940)) (node (node (lf 7046766631) (lf 96768163708966) (lf 7046766631) (lf 7046766631)) (lf 122609573945487) (lf 16980476092) (lf 123158993305676))) (node (node (node (lf 581639) (lf 95665565515822) (lf 581639) (lf 581639)) (lf 1080961229026295952) (lf 122060556288154) (lf 3318163)) (node (node (lf 5436088337) (lf 6936768482219049484300) (lf 5436088337) (lf 5436088337)) (lf 138551150198964) (lf 129757741613220) (lf 15301910628)) (node (node (lf 6241345549) (lf 6789122477532624715798) (lf 6241345549) (lf 6241345549)) (lf 15638012101) (lf 8523735119) (lf 138547391594616)) (node (node (lf 1400875) (lf 122057602613296) (lf 1400875) (lf 1400875)) (lf 53331750395977) (lf 3260681) (lf 704596))) (node (node (node (lf 1384581) (lf 7600977394952135344186) (lf 1384581) (lf 1384581)) (lf 12819308711) (lf 139103322218701) (lf 3375473)) (node (node (lf 10403094675) (lf 84671925010446) (lf 10403094675) (lf 10403094675)) (lf 4094107697) (lf 1080992018976014504) (lf 1106046)) (node (node (lf 6509830169) (lf 8117414153830718210074) (lf 6509830169) (lf 6509830169)) (lf 51132727140365) (lf 1085498367919587504) (lf 102266258800686)) (node (node (lf 97318390292621) (lf 120958896275516) (lf 97318390292621) (lf 97318390292621)) (lf 132506252353737) (lf 3227927) (lf 131956428636256))) (node (node (node (lf 10403045515) (lf 1080976069211586636) (lf 10403045515) (lf 10403045515)) (lf 105016045559979) (lf 53332555800609) (lf 3375485)) (node (node (lf 2214797335) (lf 122055320911886) (lf 2214797335) (lf 2214797335)) (lf 97926681115943860034904068) (lf 1958059) (lf 1008905281503756340)) (node (node (lf 125905692598437) (lf 101165807632416) (lf 125905692598437) (lf 125905692598437)) (lf 8707800064226900869260) (lf 7852564565) (lf 138550545711156)) (node (node (lf 26941189316623) (lf 8191345269503022563398) (lf 26941189316623) (lf 26941189316623)) (lf 102762974726248130400632852) (lf 3309873) (lf 16912449656))))) (node (node (node (node (node (lf 286731) (lf 783720901618548780) (lf 286731) (lf 286731)) (node (lf 97318524510375) (lf 122059750096976) (lf 97318524510375) (lf 97318524510375)) (lf 52232775720983) (lf 3391803)) (node (node (lf 1155085) (lf 1026943867054456918) (lf 1155085) (lf 1155085)) (lf 104466222637210) (lf 12986944728738600452128) (lf 3506557)) (node (node (lf 3825475609) (lf 7231817312605183361044) (lf 3825475609) (lf 3825475609)) (lf 1026932878649892996) (lf 8389533805) (lf 918836587491065914)) (node (node (lf 8412526040113757855876) (lf 104464342564896) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 44535523139599) (lf 1024123) (lf 12482953274))) (node (node (node (lf 106501) (lf 9298239971626505338924) (lf 106501) (lf 106501)) (lf 62125695688749) (lf 15034163400) (lf 3211601)) (node (node (lf 927837190414786694) (lf 81373255860236) (lf 927837190414786694) (lf 927837190414786694)) (lf 8389107757) (lf 827491) (lf 13691314252)) (node (node (lf 12550627475) (lf 8117414150532183326740) (lf 12550627475) (lf 12550627475)) (lf 5973286981) (lf 16980484301) (lf 131950321729620)) (node (node (lf 7046832169) (lf 7969822198936891752496) (lf 7046832169) (lf 7046832169)) (lf 131406606491791) (lf 1720444884832075870) (lf 138552156323916))) (node (node (node (lf 139269) (lf 8265060178308352278580) (lf 139269) (lf 139269)) (lf 33538930286613) (lf 68725987057749) (lf 3375461)) (node (node (lf 14026940559) (lf 103363488743436) (lf 14026940559) (lf 14026940559)) (lf 8523341883) (lf 1908841) (lf 16107233392)) (node (node (lf 4093911053) (lf 103364159832086) (lf 4093911053) (lf 4093911053)) (lf 13893214411) (lf 131957436039342) (lf 113261241024556)) (node (node (lf 12550774955) (lf 107764488110136) (lf 12550774955) (lf 12550774955)) (lf 101553901350691461298454544) (lf 3211535) (lf 983124))) (node (node (node (lf 1384601) (lf 1008908577555529786) (lf 1384601) (lf 1384601)) (lf 1368215) (lf 69825364418639) (lf 3359091)) (node (node (lf 83418980840614172431630340) (lf 7969786151448175050766) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1441185969646010400) (lf 893027) (lf 94566926155820)) (node (node (lf 15033704592) (lf 120956614574106) (lf 15033704592) (lf 15033704592)) (lf 100344827939107644646129676) (lf 958515) (lf 11677777966)) (node (node (lf 130304007577741) (lf 114361960628286) (lf 130304007577741) (lf 130304007577741)) (lf 8855446076609906966672) (lf 3490077) (lf 131956697071716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9297969755648862617644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131404458762415) (lf 127557845188696) (lf 131404458762415) (lf 131404458762415)) (lf 12617996333166656897046) (lf 3375425)) (node (node (lf 774698310208405636) (lf 123153758814294) (lf 774698310208405636) (lf 774698310208405636)) (lf 1548349) (lf 123710025179345) (lf 3408255)) (node (node (lf 10805780631) (lf 6936696429023057936404) (lf 10805780631) (lf 10805780631)) (lf 98531217821732469624815622) (lf 7315693645) (lf 1080966174076698682)) (node (node (lf 10847144907794660253702) (lf 120957017227296) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 52232104501263) (lf 14020088513050675347548) (lf 131953878499386))) (node (node (node (lf 1155205) (lf 8264979110216524578862) (lf 1155205) (lf 1155205)) (lf 91882494582086001678942224) (lf 123159866572952) (lf 3424597)) (node (node (lf 2214731791) (lf 6936669403027247153164) (lf 2214731791) (lf 2214731791)) (lf 8389107765) (lf 107598678076773038304280644) (lf 13825531982)) (node (node (lf 2214813709) (lf 107762072190996) (lf 2214813709) (lf 2214813709)) (lf 7047159881) (lf 1957999) (lf 125353251881060)) (node (node (lf 12416524455) (lf 8117423173124600873008) (lf 12416524455) (lf 12416524455)) (lf 8781650092566125297806) (lf 3195139) (lf 123159127523406))) (node (node (node (lf 79791760605869320014184452) (lf 98964100251700) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 103916265447573) (lf 68725718556749) (lf 3506533)) (node (node (lf 11879587985) (lf 114358605185036) (lf 11879587985) (lf 11879587985)) (lf 12819316910) (lf 66527500754985) (lf 1106040)) (node (node (lf 6241296397) (lf 8117288053041151606810) (lf 6241296397) (lf 6241296397)) (lf 13893198019) (lf 13577312605488510992432) (lf 125355869110316)) (node (node (lf 12550758563) (lf 122058139484216) (lf 12550758563) (lf 12550758563)) (lf 123709085573321) (lf 3326223) (lf 15301640278))) (node (node (node (lf 1006739467) (lf 927853679062138956) (lf 1006739467) (lf 1006739467)) (lf 11511308765289616048152) (lf 1843297) (lf 3408249)) (node (node (lf 98966046916740) (lf 103363622961166) (lf 98966046916740) (lf 98966046916740)) (lf 13356277955) (lf 811051) (lf 94566926450732)) (node (node (lf 2617548835) (lf 7969741125347505913888) (lf 2617548835) (lf 2617548835)) (lf 114912724033677) (lf 8389599349) (lf 11677974574)) (node (node (lf 8707709976289488486564) (lf 127556100358206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 48933972369429) (lf 3227943) (lf 16107044966)))) (node (node (node (node (lf 1204359) (lf 918828890037256236) (lf 1204359) (lf 1204359)) (lf 8781505959783715651750) (lf 66526426882133) (lf 3227973)) (node (node (lf 918828891648401540) (lf 14496325720) (lf 918828891648401540) (lf 918828891648401540)) (lf 8389107771) (lf 123709890961569) (lf 11543830572)) (node (node (lf 12416393365) (lf 90169885884436) (lf 12416393365) (lf 12416393365)) (lf 109964519030918) (lf 7315497005) (lf 112159112347724)) (node (node (lf 2751782949) (lf 101166076067876) (lf 2751782949) (lf 2751782949)) (lf 122609573945543) (lf 114852565098911132447113276) (lf 113263388508236))) (node (node (node (lf 122887) (lf 8855464071760653877294) (lf 122887) (lf 122887)) (lf 1080961229026328744) (lf 14832722075) (lf 3227993)) (node (node (lf 3288473613) (lf 87970325725196) (lf 3288473613) (lf 3288473613)) (lf 139100906021037) (lf 129757943210180) (lf 1106006)) (node (node (lf 4093861909) (lf 122055723565076) (lf 4093861909) (lf 4093861909)) (lf 15638012103) (lf 7584210991) (lf 131950321729638)) (node (node (lf 12416589993) (lf 114361021104176) (lf 12416589993) (lf 12416589993)) (lf 53331750412365) (lf 3383707) (lf 13825409102))) (node (node (node (lf 1646727) (lf 8855446060660679245876) (lf 1646727) (lf 1646727)) (lf 103366442524820) (lf 15101305037) (lf 3309929)) (node (node (lf 1543675923) (lf 127552744914956) (lf 1543675923) (lf 1543675923)) (lf 4228325425) (lf 108807751488355205353373736) (lf 1032197)) (node (node (lf 10478164998020239933452) (lf 96767358402586) (lf 10478164998020239933452) (lf 10478164998020239933452)) (lf 1679437) (lf 132507057660081) (lf 138550008840236)) (node (node (lf 90673421238059478307651596) (lf 108864268189756) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 132505178595473) (lf 3277077) (lf 16912449622))) (node (node (node (lf 10403029131) (lf 112158239785036) (lf 10403029131) (lf 10403029131)) (lf 94905178124558541550665770) (lf 53332690018337) (lf 3506553)) (node (node (lf 83573018345606) (lf 108861181181966) (lf 83573018345606) (lf 83573018345606)) (lf 55531042086981) (lf 1941707) (lf 837768495663366196)) (node (node (lf 55528894308389) (lf 8117360113933724549152) (lf 55528894308389) (lf 55528894308389)) (lf 130306960629901) (lf 8389566565) (lf 12080431156)) (node (node (lf 8707709976289488437388) (lf 118760409858116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 48933972254741) (lf 3440941) (lf 16107110512)))) (node (node (node (node (lf 1597579) (lf 1008900880974135340) (lf 1597579) (lf 1597579)) (lf 8781505959233624260750) (lf 66526963769429) (lf 3440973)) (node (node (lf 9961593105863934074886) (lf 6493920523659648335884) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094074925) (lf 1013431976714764448) (lf 12080701492)) (node (node (lf 14564139161) (lf 96766955749396) (lf 14564139161) (lf 14564139161)) (lf 5436416071) (lf 16175177901) (lf 113258623975502)) (node (node (lf 3288670245) (lf 101166210285606) (lf 3288670245) (lf 3288670245)) (lf 131405666967695) (lf 16980345020) (lf 125358016593996))) (node (node (node (lf 1171591) (lf 9298239972726016966702) (lf 1171591) (lf 1171591)) (lf 1080961228892078224) (lf 14765605018) (lf 3342687)) (node (node (lf 5436219409) (lf 8117360102938608271372) (lf 5436219409) (lf 5436219409)) (lf 138551150198956) (lf 57731273252903) (lf 15301927012)) (node (node (lf 6241624091) (lf 7969714098252183502870) (lf 6241624091) (lf 6241624091)) (lf 14564335817) (lf 8523735087) (lf 95669054717996)) (node (node (lf 3154485291) (lf 127555160834096) (lf 3154485291) (lf 3154485291)) (lf 62127843418185) (lf 3293449) (lf 15033172052))) (node (node (node (lf 1646725) (lf 8265060181606887161914) (lf 1646725) (lf 1646725)) (lf 1564857) (lf 138553499295948) (lf 3408241)) (node (node (lf 10403111059) (lf 7969714093854136991758) (lf 10403111059) (lf 10403111059)) (lf 4094107681) (lf 128108407095464) (lf 783720902222528556)) (node (node (lf 794657) (lf 103364428267546) (lf 794657) (lf 794657)) (lf 51132458639373) (lf 1085498367919390896) (lf 113261375242286)) (node (node (lf 103915460059277) (lf 122058407919676) (lf 103915460059277) (lf 103915460059277)) (lf 132506252353681) (lf 3277079) (lf 15033368672))) (node (node (node (lf 11476787339) (lf 1008919574685155406) (lf 11476787339) (lf 11476787339)) (lf 105016045559963) (lf 53332555735073) (lf 3391869)) (node (node (lf 3825410071) (lf 82473304375316) (lf 3825410071) (lf 3825410071)) (lf 918844288368394372) (lf 1663147) (lf 1026919680013271092)) (node (node (lf 125906229502117) (lf 7969840204539308245024) (lf 125906229502117) (lf 125906229502117)) (lf 8707854109071898132620) (lf 66527500640313) (lf 12080627764)) (node (node (lf 34637904994319) (lf 122059079008326) (lf 34637904994319) (lf 34637904994319)) (lf 102762974726246480931749908) (lf 3424565) (lf 1032312))))) (node (node (node (node (node (lf 548875) (lf 6862999537914772619308) (lf 548875) (lf 548875)) (node (lf 97318524510351) (lf 8191345279398627213400) (lf 97318524510351) (lf 97318524510351)) (lf 48934106488855) (lf 3440955)) (node (node (lf 5167751181) (lf 123152148201558) (lf 5167751181) (lf 5167751181)) (lf 855787295844155546) (lf 123710025212121) (lf 3539325)) (node (node (lf 5972959257) (lf 8117261028144852451348) (lf 5972959257) (lf 5972959257)) (lf 1630279) (lf 7584194637) (lf 927843786745823290)) (node (node (lf 1368103) (lf 107762877497376) (lf 1368103) (lf 1368103)) (lf 52232238784583) (lf 1040507) (lf 123157785346106))) (node (node (node (lf 172037) (lf 1080958477025542188) (lf 172037) (lf 172037)) (lf 7583703087) (lf 123159866572952) (lf 3244369)) (node (node (lf 927837190347636870) (lf 82472767504396) (lf 927837190347636870) (lf 927837190347636870)) (lf 1024061) (lf 843875) (lf 13825064965)) (node (node (lf 12550627467) (lf 103364025614356) (lf 12550627467) (lf 12550627467)) (lf 7047028805) (lf 16980484269) (lf 8926462036)) (node (node (lf 7046897705) (lf 101166881374256) (lf 7046897705) (lf 7046897705)) (lf 8781650092566125297862) (lf 1720444884832075838) (lf 13691240524))) (node (node (node (lf 335889) (lf 8855355988668131672116) (lf 335889) (lf 335889)) (lf 31339638464533) (lf 6510321749) (lf 3391845)) (node (node (lf 10805715085) (lf 104463000387596) (lf 10805715085) (lf 10805715085)) (lf 8523341871) (lf 62129454243941) (lf 983045)) (node (node (lf 6241394701) (lf 8560172038198548529174) (lf 6241394701) (lf 6241394701)) (lf 13758980291) (lf 1974385) (lf 11543412780)) (node (node (lf 11611234443) (lf 114361557975096) (lf 11611234443) (lf 11611234443)) (lf 101553901350691461164236816) (lf 3244303) (lf 16912449620))) (node (node (node (lf 1646745) (lf 8855446063959214129210) (lf 1646745) (lf 1646745)) (lf 104465954029718) (lf 1576312652513853518) (lf 3424627)) (node (node (lf 810731505810817156) (lf 8117360104038119899150) (lf 810731505810817156) (lf 810731505810817156)) (lf 1441185969645944864) (lf 892971) (lf 1026915281966759980)) (node (node (lf 123156108083344) (lf 122056126218266) (lf 123156108083344) (lf 123156108083344)) (lf 114912724082885) (lf 811091) (lf 131953073193006)) (node (node (lf 103915460010125) (lf 118760007204926) (lf 103915460010125) (lf 103915460010125)) (lf 8855446076609906933904) (lf 3178789) (lf 15301804132)))) (node (node (node (node (lf 1204357) (lf 837764094328520748) (lf 1204357) (lf 1204357)) (node (lf 131403519221903) (lf 127558113624156) (lf 131403519221903) (lf 131403519221903)) (lf 12617969311018801217558) (lf 3522881)) (node (node (lf 918813498284261508) (lf 1080987064327864416) (lf 918813498284261508) (lf 918813498284261508)) (lf 4094124085) (lf 123710025179297) (lf 3441023)) (node (node (lf 12416393367) (lf 8117288049742616723476) (lf 12416393367) (lf 12416393367)) (lf 98531217821735768226848774) (lf 7315693613) (lf 102263507845178)) (node (node (lf 11745419427) (lf 122056528871456) (lf 11745419427) (lf 11745419427)) (lf 100949364644900102929465414) (lf 14020088513050675347516) (lf 12483231802))) (node (node (node (lf 1220741) (lf 9297996778346138517550) (lf 1220741) (lf 1220741)) (lf 132503030849709) (lf 123159866572952) (lf 3490133)) (node (node (lf 3288473615) (lf 84671790792716) (lf 3288473615) (lf 3288473615)) (lf 8389107757) (lf 107598678076773038304280612) (lf 1089620)) (node (node (lf 4093911067) (lf 114359142055956) (lf 4093911067) (lf 4093911067)) (lf 13490512069) (lf 7584211047) (lf 1080989263820882020)) (node (node (lf 15637749927) (lf 104465416306736) (lf 15637749927) (lf 15637749927)) (lf 8781650092566125265038) (lf 3416479) (lf 125358150811726))) (node (node (node (lf 1187975) (lf 1008905279020646452) (lf 1187975) (lf 1187975)) (lf 101716973625493) (lf 6241820749) (lf 3359079)) (node (node (lf 14027071633) (lf 118756651761676) (lf 14027071633) (lf 14027071633)) (lf 4228358201) (lf 66528037642341) (lf 16912449541)) (node (node (lf 6241624085) (lf 87971265249306) (lf 6241624085) (lf 6241624085)) (lf 1695947) (lf 13577312605488510795824) (lf 11543560236)) (node (node (lf 12550758539) (lf 127555697705016) (lf 12550758539) (lf 12550758539)) (lf 132505178595529) (lf 3178773) (lf 835670))) (node (node (node (lf 1812045835) (lf 927853681478058060) (lf 1812045835) (lf 1812045835)) (lf 12416622745) (lf 53332690051161) (lf 3424633)) (node (node (lf 98966248267908) (lf 8117423154432903200782) (lf 98966248267908) (lf 98966248267908)) (lf 13624713411) (lf 614443) (lf 1135001673023848492)) (node (node (lf 3422871587) (lf 91270202834976) (lf 3422871587) (lf 3422871587)) (lf 121510062301325) (lf 8121131109) (lf 112162266251316)) (node (node (lf 8707655931444491223180) (lf 8560181070686570725444) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 46734814781461) (lf 3260711) (lf 983142)))) (node (node (node (node (lf 1597575) (lf 1080958476085788716) (lf 1597575) (lf 1597575)) (lf 8781442908838841073806) (lf 48934106603545) (lf 3227975)) (node (node (lf 9961448974183116652550) (lf 78074720927756) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 68723570860085) (lf 123709890896033) (lf 11678031918)) (node (node (lf 14563877013) (lf 91269397528596) (lf 14563877013) (lf 14563877013)) (lf 113263121064070) (lf 16175177957) (lf 1080976069681348684)) (node (node (lf 3288670247) (lf 103365099356196) (lf 3288670247) (lf 3288670247)) (lf 114912858267791) (lf 139104127525053) (lf 13690896460))) (node (node (node (lf 188423) (lf 1026916380605972526) (lf 188423) (lf 188423)) (lf 8855234388183685070992) (lf 14899970250) (lf 3277145)) (node (node (lf 5435957261) (lf 90169349013516) (lf 5435957261) (lf 5435957261)) (lf 139100905971885) (lf 129757943210148) (lf 15033475168)) (node (node (lf 6241345557) (lf 127553281785876) (lf 6241345557) (lf 6241345557)) (lf 14027399365) (lf 8523735143) (lf 8926462054)) (node (node (lf 15637815465) (lf 118759067680816) (lf 15637815465) (lf 15637815465)) (lf 62127843434573) (lf 3178761) (lf 138552290541646))) (node (node (node (lf 1187973) (lf 9298167918430513791028) (lf 1187973) (lf 1187973)) (lf 101167217803412) (lf 16980386013) (lf 3457387)) (node (node (lf 1812127763) (lf 81373390077966) (lf 1812127763) (lf 1812127763)) (lf 4228325409) (lf 131957033566408) (lf 1089662)) (node (node (lf 10478164998019837231116) (lf 101165404979226) (lf 10478164998019837231116) (lf 10478164998019837231116)) (lf 51132727140421) (lf 132506789224625) (lf 11543756844)) (node (node (lf 90673421238057828838834188) (lf 114361826410556) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 132506252353741) (lf 3162391) (lf 1032278))) (node (node (node (lf 11476770955) (lf 9298167931624653324364) (lf 11476770955) (lf 11476770955)) (lf 94905178124558541550665754) (lf 53332689952801) (lf 3187075)) (node (node (lf 1253401) (lf 114358739402766) (lf 1253401) (lf 1253401)) (lf 97926090784102505085681668) (lf 1941675) (lf 918833288956182580)) (node (node (lf 55528894341157) (lf 96767761055776) (lf 55528894341157) (lf 55528894341157)) (lf 8707854109071898132676) (lf 8389566549) (lf 131953475846196)) (node (node (lf 1433647) (lf 120959433146436) (lf 1433647) (lf 1433647)) (lf 51132995510293) (lf 3457325) (lf 138554572243056)))) (node (node (node (node (lf 1335443) (lf 94566456410156) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 66526426865737) (lf 3457357)) (node (node (lf 783705509597364358) (lf 6936642381429482881036) (lf 783705509597364358) (lf 783705509597364358)) (lf 499765) (lf 1013431976714698912) (lf 12483354682)) (node (node (lf 7969822190145161576596) (lf 8560117993903508357140) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 5973286983) (lf 16980484325) (lf 123154228576340)) (node (node (lf 3825541157) (lf 103365233573926) (lf 3825541157) (lf 3825541157)) (lf 122609439695047) (lf 139104060407996) (lf 13691043916))) (node (node (node (lf 1237127) (lf 1080959576537169966) (lf 1237127) (lf 1237127)) (lf 3959857203) (lf 14899822746) (lf 3375457)) (node (node (lf 9731956877) (lf 96766418878476) (lf 9731956877) (lf 9731956877)) (lf 138551150149804) (lf 13208364209916567371846) (lf 1089638)) (node (node (lf 2214764557) (lf 87970996813846) (lf 2214764557) (lf 2214764557)) (lf 15638077641) (lf 16175194319) (lf 98967589650476)) (node (node (lf 3959791659) (lf 103366441533496) (lf 3959791659) (lf 3959791659)) (lf 62128917192781) (lf 3326217) (lf 15301640276))) (node (node (node (lf 1253521) (lf 8855355991966666555450) (lf 1253521) (lf 1253521)) (lf 1515687) (lf 1826911) (lf 3441009)) (node (node (lf 1220629) (lf 87970459942926) (lf 1220629) (lf 1220629)) (lf 4094042145) (lf 131957033337000) (lf 810742499852582956)) (node (node (lf 10805772432) (lf 104463939911706) (lf 10805772432) (lf 10805772432)) (lf 100344827939109294114947140) (lf 1085498367650955440) (lf 11677630510)) (node (node (lf 97318390243469) (lf 127555966140476) (lf 97318390243469) (lf 97318390243469)) (lf 8855446076609906966728) (lf 3293463) (lf 138553498501216))) (node (node (node (lf 13624270987) (lf 113258154213454) (lf 13624270987) (lf 13624270987)) (lf 103916399583387) (lf 53332287299617) (lf 3416479)) (node (node (lf 5972893719) (lf 5903651739295679725588) (lf 5972893719) (lf 5972893719)) (lf 8412634141899923931268) (lf 130857723052202) (lf 1080962875541815348)) (node (node (lf 6641602578041397330052) (lf 8117414157129253093408) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8707854107422429315212) (lf 1693419988130267224) (lf 112162668904506)) (node (node (lf 34637770711055) (lf 118761215164496) (lf 34637770711055) (lf 34637770711055)) (lf 102762974726248130400518164) (lf 3522869) (lf 16912466044))))) (node (node (node (node (node (lf 286739) (lf 8264952087519248678956) (lf 286739) (lf 286739)) (node (lf 97318524477583) (lf 120960775323736) (lf 97318524477583) (lf 97318524477583)) (lf 52232641372183) (lf 3473723)) (node (node (lf 81000834017446539126980612) (lf 1080987063388209238) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 103366643761306) (lf 123710025212113) (lf 3359103)) (node (node (lf 5973155865) (lf 84672327663636) (lf 5973155865) (lf 5973155865)) (lf 56630687948871) (lf 7584194605) (lf 102263507550266)) (node (node (lf 10846892702916925472774) (lf 114359947362336) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 44535523106831) (lf 1007675) (lf 125356808634426))) (node (node (node (lf 303109) (lf 94566456688684) (lf 303109) (lf 303109)) (lf 7583703085) (lf 15034163352) (lf 3260753)) (node (node (lf 1187857) (lf 5903651734897633214476) (lf 1187857) (lf 1187857)) (lf 4094074925) (lf 1876069) (lf 13825515598)) (node (node (lf 102264984453258) (lf 104463537258516) (lf 102264984453258) (lf 102264984453258)) (lf 5973352521) (lf 15906480301) (lf 138547391594580)) (node (node (lf 11342766245) (lf 103365904662576) (lf 11342766245) (lf 11342766245)) (lf 8191291231262545068174) (lf 1720444884831944766) (lf 13825114190))) (node (node (node (lf 598033) (lf 8265069185507607035956) (lf 598033) (lf 598033)) (lf 93091568025198314593337364) (lf 6510321741) (lf 3424613)) (node (node (lf 11879456909) (lf 8117450174931155845132) (lf 11879456909) (lf 11879456909)) (lf 69823216705583) (lf 66527500755045) (lf 1089656)) (node (node (lf 6241624097) (lf 6493974574551758274586) (lf 6241624097) (lf 6241624097)) (lf 1679563) (lf 62129454063665) (lf 11543429164)) (node (node (lf 12550791339) (lf 118759604551736) (lf 12550791339) (lf 12550791339)) (lf 123709085573325) (lf 3260687) (lf 1032276))) (node (node (node (lf 1646761) (lf 9298167921729048674362) (lf 1646761) (lf 1646761)) (lf 1515577) (lf 15101321423) (lf 3252619)) (node (node (lf 83572884127876) (lf 96766553096206) (lf 83572884127876) (lf 83572884127876)) (lf 1441184869865881632) (lf 909411) (lf 94566926303276)) (node (node (lf 123156108083344) (lf 127553684439066) (lf 123156108083344) (lf 123156108083344)) (lf 114912724082829) (lf 811059) (lf 11677925422)) (node (node (lf 130304812884109) (lf 120959030493246) (lf 130304812884109) (lf 130304812884109)) (lf 8855446076609772716176) (lf 3309861) (lf 138553766936676)))) (node (node (node (node (lf 1597573) (lf 8264979109117012951084) (lf 1597573) (lf 1597573)) (node (lf 105015105904783) (lf 127558247841886) (lf 105015105904783) (lf 105015105904783)) (lf 1777753) (lf 3547567)) (node (node (lf 7527046280383705464964) (lf 1135030259856408672) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4094124077) (lf 123710025113761) (lf 3473791)) (node (node (lf 14563877015) (lf 87970862596116) (lf 14563877015) (lf 14563877015)) (lf 927851487757353094) (lf 8389501005) (lf 1135009369605242938)) (node (node (lf 783718705347707014) (lf 127554087092256) (lf 783718705347707014) (lf 783718705347707014)) (lf 122609573945547) (lf 14020088513050675216444) (lf 138550948364346))) (node (node (node (lf 1351813) (lf 7600977388355065577518) (lf 1351813) (lf 1351813)) (lf 132503030833297) (lf 14967087307) (lf 3424599)) (node (node (lf 5435957263) (lf 6493974566855176880140) (lf 5435957263) (lf 5435957263)) (lf 103916399665325) (lf 107598678076771388835266596) (lf 1106004)) (node (node (lf 6241394715) (lf 118757188632596) (lf 6241394715) (lf 6241394715)) (lf 14027399367) (lf 8523751535) (lf 125353252028516)) (node (node (lf 11879653541) (lf 107763951239216) (lf 11879653541) (lf 11879653541)) (lf 8781650092016033906830) (lf 3449251) (lf 13825261646))) (node (node (node (lf 1253511) (lf 8412724202890844700724) (lf 1253511) (lf 1253511)) (lf 103915996881045) (lf 8389369941) (lf 3424615)) (node (node (lf 14027202705) (lf 120955675049996) (lf 14027202705) (lf 14027202705)) (lf 4228358193) (lf 66528037642313) (lf 16912523388)) (node (node (lf 6241624077) (lf 91269800181786) (lf 6241624077) (lf 6241624077)) (lf 13893197963) (lf 132507191877809) (lf 131952938975276)) (node (node (lf 1417261) (lf 104466221613116) (lf 1417261) (lf 1417261)) (lf 132506252353743) (lf 3195157) (lf 16107044950))) (node (node (node (lf 1812062219) (lf 927853681880711244) (lf 1812062219) (lf 1812062219)) (lf 101716906541208) (lf 53332690051105) (lf 3449251)) (node (node (lf 1252013892092182534) (lf 104463134605326) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 13624729795) (lf 109412288176133264657432618) (lf 837765197128482862)) (node (node (lf 11208532131) (lf 6936768493214165762080) (lf 11208532131) (lf 11208532131)) (lf 130306155323533) (lf 8121131093) (lf 12080300084)) (node (node (lf 8707709976289488486540) (lf 8117504248913009967172) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 51133264076869) (lf 3309863) (lf 16912449638)))) (node (node (node (node (lf 1204363) (lf 94566053740588) (lf 1204363) (lf 1204363)) (lf 8781505959783715651726) (lf 66526963769431) (lf 3260743)) (node (node (lf 9961593089371192508422) (lf 5682263784414951669772) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 68723570860077) (lf 123709622460577) (lf 11678048302)) (node (node (lf 12416458905) (lf 6936768486617095995412) (lf 12416458905) (lf 12416458905)) (lf 113263053914246) (lf 16980517101) (lf 112159112495180)) (node (node (lf 3825541159) (lf 8117360117232259432486) (lf 3825541159) (lf 3825541159)) (lf 131406606508239) (lf 16980476124) (lf 13690912844))) (node (node (node (lf 319495) (lf 1080959575597563950) (lf 319495) (lf 319495)) (lf 1080961229026328720) (lf 14899970202) (lf 3342681)) (node (node (lf 3288604689) (lf 91268860657676) (lf 3288604689) (lf 3288604689)) (lf 103916332548268) (lf 1062977070777794724) (lf 15033491552)) (node (node (lf 4093861901) (lf 84672461881366) (lf 4093861901) (lf 4093861901)) (lf 14564270277) (lf 7449927759) (lf 1135039056419192944)) (node (node (lf 15637881001) (lf 120958090969136) (lf 15637881001) (lf 15637881001)) (lf 62128917192783) (lf 3227913) (lf 13825458254))) (node (node (node (lf 1253509) (lf 1008905281033994292) (lf 1253509) (lf 1253509)) (lf 103366241058964) (lf 16980353229) (lf 3285391)) (node (node (lf 10134659219) (lf 82472901722126) (lf 10134659219) (lf 10134659219)) (lf 4228259873) (lf 131957033566376) (lf 1032199)) (node (node (lf 1318945) (lf 7969840201240773361690) (lf 1318945) (lf 1318945)) (lf 44535388872717) (lf 1085498367919587536) (lf 98967723868206)) (node (node (lf 97318390292645) (lf 118759872987196) (lf 97318390292645) (lf 97318390292645)) (lf 123709085556881) (lf 3211543) (lf 125359358771296))) (node (node (node (lf 13624254603) (lf 1008918475173527628) (lf 13624254603) (lf 13624254603)) (lf 94905178124558541550600218) (lf 53332555800657) (lf 3219847)) (node (node (lf 1677910037) (lf 8191345238716696985614) (lf 1677910037) (lf 1677910037)) (lf 97926681079912863791333380) (lf 1958091) (lf 98964972666932)) (node (node (lf 88255274378863047984037892) (lf 7969822190140798730272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8117504253868195217548) (lf 8389566517) (lf 12080578612)) (node (node (lf 34637904994343) (lf 114362497499206) (lf 34637904994343) (lf 34637904994343)) (lf 102762974726248130400632900) (lf 3457327) (lf 16107159664)))) (node (node (node (node (lf 1597587) (lf 9298167914032467279916) (lf 1597587) (lf 1597587)) (lf 26941189365801) (lf 103971162662587912732344344) (lf 3457359)) (node (node (lf 927820697673220230) (lf 7231790286609372577804) (lf 927820697673220230) (lf 927820697673220230)) (lf 8389107765) (lf 1013431976446263456) (lf 13690830853)) (node (node (lf 1269787) (lf 101165002326036) (lf 1269787) (lf 1269787)) (lf 7047028807) (lf 15906676941) (lf 125353251864660)) (node (node (lf 7046766629) (lf 8117423167627042734118) (lf 7046766629) (lf 7046766629)) (lf 113813078204559) (lf 139104060407996) (lf 131955086458956))) (node (node (node (lf 1368199) (lf 9297996781644673400884) (lf 1368199) (lf 1368199)) (lf 1482805) (lf 1810525) (lf 3408225)) (node (node (lf 10805715087) (lf 101164465455116) (lf 10805715087) (lf 10805715087)) (lf 1564735) (lf 13208364209916567371814) (lf 1106022)) (node (node (lf 4093911061) (lf 96767089967126) (lf 4093911061) (lf 4093911061)) (lf 15638143177) (lf 16175194287) (lf 102266124582956)) (node (node (lf 3959808043) (lf 7969849224932702535736) (lf 3959808043) (lf 3959808043)) (lf 101553310987325458780586000) (lf 3195149) (lf 835668))) (node (node (node (lf 1384593) (lf 8265069188806141919290) (lf 1384593) (lf 1384593)) (lf 12819161239) (lf 69825498701911) (lf 3457393)) (node (node (lf 5704458261) (lf 8117315068041846112270) (lf 5704458261) (lf 5704458261)) (lf 3825606689) (lf 1080992018976014504) (lf 837764097616855084)) (node (node (lf 123156108083344) (lf 114359544709146) (lf 123156108083344) (lf 123156108083344)) (lf 100344827885064449117683724) (lf 1085497268139327664) (lf 11677646894)) (node (node (lf 130304007577765) (lf 107764890763326) (lf 130304007577765) (lf 130304007577765)) (lf 8265082710607389065360) (lf 3326231) (lf 15033417824))) (node (node (node (lf 13624369291) (lf 1080977168723214414) (lf 13624369291) (lf 13624369291)) (lf 105015911211163) (lf 12986944728738600517712) (lf 3441021)) (node (node (lf 3825410069) (lf 6493947549655459119124) (lf 3825410069) (lf 3825410069)) (lf 1026930679425286276) (lf 1941613) (lf 98964972961844)) (node (node (lf 8412490009117514285188) (lf 103364830920736) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8707854109071898083468) (lf 1693419988130267192) (lf 113262180548666)) (node (node (lf 91277957943850287122169894) (lf 8191345275000580702288) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 48934106587207) (lf 3309881) (lf 8264925065921484406828))))))
set_option maxRecDepth 524288 in
private def p17087 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbda17ac02905e9021e011808681e300d407840ef806a03ba071c02501c502560198094813300cc04c40978066025a04dc0330135062601b8188830f00dc0c342f980520be20c5c03703150c2e01c830a861300e4184430d80720c322d3c5850b4d12fe25284be8c7719f432245698d1215a2313c6890c9917b632b85ec8b8f195c2e346178cae189a30ac6570c2d184e33386128bd7199c2f545d98cce17622e8c6670ba1183e33386148bfb183c2fe462d8c8218b22f1c6410bc513be33084ee8c73198432f46378cde19b22fdc66f0bf518ae337862a8c13182431d46298c1218da30cc6090c51184630486188bf318e432945ef8c7217e22f4c6390bdd179e31c85e6801719dc00545e18cee18422dec6770bc116ee33a85e88ad3198c2b4404b8b7a012a2dac5bb009516ae2da804a801716ac00542738b0e09ca13ac58704e9162e2c1858a8b27160c2c945918b061642256c4a3095912be25184ae854f144c1534abd80762af2117c51b045d29fe01d8a7e95670f245594a838a322a0a554c5191551085e0e08216948306a4520431180820c4252ec1c314b9295e29c8a568727069c1c94a3b805a28ea072c02d01c9063e01f818e86270104189431780820c5a187c041061d0c56020831482ff00bc0bf4a2588ae2892048c02b01210236015808c81d700b407540e7805a039a050c03b0141029601d80a48c3700b430d40f3807a03ca051c03b0145027601d809c813f00ec04f408f8056023a049c02b012503a601680e881db00b4076417d805e05f20c1c02f03050606017818085fb00c417e42fb80620bea180c03106010bfe01882fe860700c418142a98b060aa2550c03b157d20ee28d8aa080fb027403d807d09f9208e4dd89b50af62692400c823044a089c4004823907608844114ac392fe275423e89d6958325fc4de82df134d2afe0618391157b01f404f4215807600fc10a4abb8f6a118c3e9422f845e0f4a55cc9cb05be26324d0c8ef03f2268255bc953025622f255ac91f02522552559c53d06860eaa558c15b0fb92a0e29e83c90ab50f4e29e83d30ab519ee541867a955f14ec521c58314852ab62b985090b1b160c2c645f58cc217d2555c995124a09144de4aa9805600c41ea837e82cb12340b24aa7928e242409888ae94232844171458f8b06163a50cc1bf14312a9648788b3026225324b4c53d079e156a45ac02d005600bc4b48913027a22d2521c58d0d0f290c343461f8cc2187a377c2c505861bba551c901121604ac44e48b1915622c40988948915704a409e88aa94c3160c530858c954300ac017822d038207b254fc53f038e0b2410d4a9d80aa01641184a9b805600bc2ac84f903d92a66515860a8c93198432445c1806619d42e08096952f14d425e45b78cce16dc0254a9587862a2e545804a8c8f191c337867e8c6318c42eac6750ba92a3608b8a8c8b9f19dc2e74a9381a603c2416c2c51059202e14e82a11015199633786650ad12a4633a85c08b7f19dc2df4a8f82322a3606580688c6b033403445b9809616e431a4a8b951616da319c6331517199c3124a8994220b82543c11b00d1085e116853f042d18be337862e8ca3198432846878d0e2932542c0cf07ce019c11d4a838cfa18fa260c4a509812a0629a85a294ff030404f4a7d860e12f253dc4c50a9529e611082e494ef0ce40344a7394e60a1a53ac5b9009529ce27d843a8bff18e42ff4a718a32155a32ac52f0b4513be32a84ee94df146c536c34d069529ae22a859a8b5b16b433d4a69838e13f22d4c5850b51299e0e68125050d2996030806502bd109e0b0898c884714f451e440b8822102a11bc42300ca109a119c23700be08ca1a7c51b05790d2e29e84fc80430d3c1a5802094c716142c58a61948e16962c285350b4929461a18a50909715d4425407f80fe048c1a8802094bf0d241a2802094bb0acc29281ea94b7089c2a54a598c9e1a3252bc4630b451876330861c94ab11645124a538cf619f432d465982c61962528c5271479293e2978a4d8b0a1692525c983124e04f44624a498a4228f2523ca430d0d193e337864e89830c1c2604a4587d210222d1c5850b45290e34486788bef19842fb45b98cae16e2188c2eb0621290601f8209031d28fe0658166873b00b40898068872705bc0bf42ef85de0e7418a831307260bac1ba439d865a0cbc1ba42ef873a0bba51ec1c309f9039606c80e49477036408980e4947307042938a37868e13f251ac11702b928ce020833300d128c64c78547130d28be0f2808a943f09ec0934601818a0572045c02b011516be08b8164854f05d415385ae8b6714742cc44e5867a01a2271c4e30b2619e42d986010cc609cc275856889c7138c272856904e6199433786048c37035c07545f388ce287a2d7c44d05e615e404284a3095e191c2d785f30c3607542768362945b15041d74a2b8d1218021f1ca2308fd0f761ee806107c528a61a0836083ab144c0ea4a27868e10ea512c5230b3d183634882e50b6316c43064a2382c618f2510c59109ca09ca50fc34d086928761a6843c855315dc28882a90b19286e34586038cfa180a0eac08503a9286611e8272942f071c1404a158ae209a42c04a13844214ec16282e10b4a284630581638d121a1a0b0c16100ba058a177c2ef062d135e02e80630475135626a806709ad) (ReplayFast.packedGroup 6 0x2325f4c2eb065a0bea5f3c1b700d10c3e198830e97cb01c405e808c97c7101c1844be1836228ca5efc6d90daa01a25e3c0d9178d0036006801300d12f7618d8385077d2f6e17682fc97b30dc417d4a3b849628ea03ac07500ee13f259ac0d316692f5e25882fc96930ce45a44b97834e2e5a5eac387012d2f4e0fc809497a301ac1ab8086979f043c06d4bcd817a022a5e5c02b018a01a21c8c391073613f232bc28d0582195a5aec56b0b19083615a8b5c840b081410684fc969b0ce45a64bc98912057a588c06501d1009e01380fd006a0cac5884bc7822a039a272c0cf09c92276014832314e9225e03780948cbf197c44b812d113907ae0f581f1018e023259bc0ab166d2f1607b80d301dd2f0e017802b03e12d7e08a842c821304245af4bc1822203140b3460f85d2183a5dfc36d0119044e0898b4a977b005c0734bbb802201340464bb9974e039a050c07101412ede2ed80f0976b017c02e826e97670194033826e96e714045b94bb1822203b25d7c0fd08062eb60788631083d183e200860e975702a453a4ba981b203aa5d3c01701192e9607c80f09747023400b80e897430cd417e4b9f822603b25b3c0c916cd235e06483de8f571f2423187aa806f00d401b88d68b7316e420f460f864e11c41c283090c1e0efa5cec33108512e6e17582fe97330d341d54037806e098c4704b9782de05f25cac0c701152e4e25c81b109652df629381f0944715b45be44818836288c2404b91817e01e25c7c5530a9e13f256dc4fb0879157e56d85a28abb157c278855c94fb129453e4b8d821603ca5c5c58b17132b242be4acd8a6212942648acc8c4f189c33c4b878d0218e42a44b858a4207ba5bdc4cd0af917ee1a683a487d72dec2be4273949a13a413942478bf618dc332824707d616025c1c57f170318dc32e4a5b8a0e296a30fc57b07ed0e361838a5708c61a3c30f838c95332a641704b738a5e13345b98a4c95970afc52644ad8d1e1a343248637095a15fc0b88aca96ef2ddc347425184ae094408980e696ff140c15285908c7718ec32d4b3396661a325bec4cd09552dee31d866a96f3046433e4b778c72152a511ca230b452dd632c85a295eb148457a4b738cb215225b8c44316df15d42c54b6380e202f4045808d013e0274308c3430a822d8a2e5c6110b952db606980e286ff0dfc279837696d704440734189897606225b4c023016a16aa253c117017e29da0c1c5bf0bc2021c17c81cf094e060a1d6c6110bbd0e9e1d383ac96cf0db41f34b0f80c62c3a003c0ef000e061a199c33306292d9627884f706f52d8e2938afc96c311ac0b045bb8b76061a2e0c06f0b812d7e06b80e6853f140c2bb829f0b192d76292859e96b70d9c1b784fc96b30dbc28d83e096af0674013803501f629d25aac40501e12d4e1ca80a084471d843ec82230e912d4659a8624969f12442124b4d8962137a5a5c0d901cd2d2625882fe968f01cc04645e58b7617925a2c5bf0b852d0e17582fa813301ac04c4b27964e17125a0c7610eb611843b5409f80e202f404f460b8c162cfe0b18a4c967b159c59dca4d1437286c1394b39819616ba59bc0f9165203542e28b358bb203c253bc03114ed2cce31b857e9663203c1518866965f15a43344b2d81aa03ba595c113049609ba594c06f012d2c9e2ec80ee831706540c545b5815e16d42fc84d295b315dc56c466d865a19b2592c6370d19120e2d48a2309052c8e14e82e2964314442c84b1f822a03b2142c1c305092c76523859096370b644bc4b19948e163a58bc0c501252c562e785d6962702f40494b11833e29d2285c56b0b1d12be28584ae84eb08f41468274961f017411c4b0d85922c2e0e3828896131494159859890c3143c2c8485d90c20ecc42e4b0780ba039a582c0dd04ce094a581c53b0b512c062ba858e95ff07040f74afd838213f2257c2f3095d05ee0bd8256909321141d988488043008427e4afb8b16291c2d34af98a3e12ca569c57715a52bde20983f695eb05ec25a4af3855615dc2c748818ad615d44404af18b6e1712205c3e908152bbe02f806302bd2b461f48ad095db05ec29084b895d70a3c0de82769517150427e457387d20fda215c33708550f0619481a515160f02052c5090ae6162a03dc07b01492ba60e1828095cf01d40454677868e19da572c3c708a61272571c575082218f42404ae18a220a8c2c64adf948e168a31fc4170901183e30786248c7b18fc31e85ad02c62b762c584e189c2168a56dca470b192b6607082ab07f6164c56bc62d0d052b5622c8a8c81b7036c0794ad38556164a568c41308112b3e28e8596959b29f42be86270cd12b2e133825080f301e404e4ac98b5a19aa563c11b08592b162b684c70afd2afe03c80a48ceb142c33a4a0f82f60942337c66f141d2a5e17989f4952703c42ea85aa951b148c2cb4a2180f2027a50fc3c706860e92325c3f70c5a192a50cc50f0b15284e29184570b2d22ae2098a088d130d3422a84348cfb03340af467788a610d233ac2f309550e9e27b83a68cdf272c2bd8a088cdb0bac1894667882615f2271c58309c5198e2c18a2080fb00ec03e46618b0a284a177c04105dd197e09f88aa8caf161c50c4653806a2a4a326c4a5152d19160d98a8c8c8301cc50f42778b0e09da255c4a3095512f625284bc82ef009c0bb42f78052)) (q (ReplayFast.packedGroup 6 0x8f4447c893165d1d8629d8a4c8cd7284c11b87611566223c2738c910f9231f43ee8771038e104c3358c950b5a305c14f87d8911f15bc445888f10ae09a441e8c970cd52ace3b082bf046e15bc27387c90fba2ba4209874915c2058433f89890c6e0b5441e4761956608dc3ef81610f92104c4f2898905922ac464c8a4d0a761d8264cc56f192e1a2a64ac4690f562822559c2370fbe2acc16589e51913104c3e44ab39932322452785a708ba1f642a08ab299133264644868b0b5a1a3431b85410ade14641e48a830aae08b42618667192932660b0856f08d21eac2d3898d0d162ac464bc5ad0c0932564448ae11035324e2978503148532262b784e7191219e40b18a4f0fb12c8e1348b2299131f74302c44f054a163a275c53f1471139e644878484e70a6c330424785861614134823d051a139c12386050d1a09ca273c4eb09cd31ee0708930905731ec43482c5105532461628760991f14bc5214c8d8a5e0222645c293051a2152644c2c30fbd2c6629d82c5054a2c645264a698a7e29a2643c9d713a20fcc492408780d602a40434c0f8a7e303a642c98b13920b7c4db4ab395662a0a40fc293051e207a641c41313ad32064c58931027a233a63bcc77051131fe13e84fc98fb1dc463a87c898f70b043b0437987920d0c1bc4c6f8ade09a407083f90c5a19cc2c0480785420a7440348a78292229a57ec52515f92e4e1128b9294b714b42648a5a98d308946344aff84d22bfa634c5330a992ece018802f0971192e2b782f30c9631ba563cbb3158d06361f48c6880ff29fc0c6807e8ccb114c1a3837a895715f41f784aa8c3f19d4179861e894b129433246218826199c31083f68bfb17f43424c598376088462c4c7980ea024263bc1c305790bde25482f6987f15041d5462189860bc425945c1815e0efc2e0862086532ca40818328986706f41138aeb186630fa2f6c1870bda176a2ddc16d0b7630aa628c52d18a131d6134883c98e705bc0c744bf8a5a132425f4c058a4212da5c0c4c90afd2bc62648c0486530ca45784439869a119c21c4277858206fc13b4b2f965e20f2333c56f0ccd296e5c08a5a907b15bc41e4af787d22bda638c541069a13f2637c2f3144531b62a083a498d7019403184de98d3104c1fc42478ade091a633c33705f507a6017802b03d1319600d801f024d318e5768af518c30ce417d4c5f8a66296a62ec78f051e1d4a51bc519146d316e5da8a3498b3021428981d28463018c02e8230811f031c0474c578fea08943b44c55853a1de2629c1c3055e0a1a574c2af15d13146264854a95b72b6c1434b45968a0262627c075011907c60e1828683d707ac03981f08c7714042668a230c76152a624c0c70125246627884f706e90bb61768300904b209448c814118912e4e299854a8c330b2450b44b5972612d417d404b809618641df4c4d80c2312e032815c9893246409a8946988f1fec134877a923323fc0978908907b104c2c0482592e624640948950900720f44018824988b135c621c0cb02b920f611382211079268e4d182d305aa25c24d1c9a305ae25da401c225100529fe1098a7f04353106214810f0236099225acb9300ce0ce40be84b4987f141c0e94b81970215f20d5c0630356039c12a4acd8ade2b3261ecadb05112e4e25c8b9302f930ee03980909873146c2ad4c37844a2dda61ac50d0442074c619c12b05c930162998c0498632ddc16c8c20985f14f423383aa98431334599cb33149d2dde2978501149e13345bb4c0f8382146c27e4a7b844a29ea211c51b069a108a306c53b044a18342d44b839706152a59ac0f716692a661468a9898170c9c61045738aea15ca602c503181d2cf60378bd2871b14e41c644e789ce2cf231ac03d0c692f560578bd496ab03f45aa4bd1815e2f425acc3511815129e0db84a6831306640c44ae581922d620d8c46715c906060d8818086930ac46024081869202025a6c1b116992f5e19c8bd697b30cdc5ec4a238a02288a53ec53714f9026605480988d13119c344465381ee194a613c0bd184d2f360388bcc985b04445a54037806600da5cdc32d1735028605e80a086230cb41884393805e0e4a57fc28d044a2a661608a990cad2a1e1168afe836706cc5434c2b864e02ec2d54c298192024a613c071013e150404e4177833212a40b58176984b14f411c4c238a820ea20c0c4b1030130862388389077d307e0638c06983b03241b68b4698370bb417d44e5836a139260cc35317d12fe60648bf8982f14f41a1851909f918d60858634956714641a18ab3182b0814609c0c100f915ce225857286bb0d041ae4c1194a61532607c2250a952c9e088815c84332ca406a8b268423086427c8210840314cc100459f8a3a167a602c28109ea167a28fcc0506e90dde1bb837b0a3e2e6a606c0bf1441302e00d801f024e10ea604c0c5180f01cc0454acd88262b32044c56b0abd020604481c5010121c6228844f10e13016293808b06fd2f8e19082e9070a2f8a601c66d074d300617d8be905da0e92004c00902ed2ffe0b5818697fb00a41908a7497ab01bc5ea4bfb86a60efa5fcc36b01192fde235815e977f03245df4bf58926057a0f9c5db01dd07a60f484f503e52fb65f685aa9693007c5a4401d803a063a5f9c01701152fc6062837101192fbe19f842897db17540774beb818a) (ReplayFast.packedGroup 6 0x113c1f48575023e32242c986810cfe1a0c324862b0bc605540b880dd02f505c63cf87c1089e16243f184af02e2095c13e82af191614a4638417b8f82047c2ba844f0f3e143c2c9867f0d06178c33c81630c6e1a042fa812302f61d3c61d808502a606e413d88c505aa20f43f941b984a205c40ea81b909d22b2c140417b855e05ea0aac3fb02aa0bc4179808510aa1f8a569c7c1089e1dd40708c9108a61e7c569867f0c5606343f94c9199120d3422e8434991f1fdc6448439087e2c34645c7c10eca15d458c4c898f9e118c3d84c8388a60f1c1bf4c7d811a024c28d807485af0b7416b89ce821b043406d45678a76286a2b2c4610f65158610e821089c715942b0856709c518162ba860498df06f414b82c31437290c5268563143514de281858c8397072c1444231846203b2260c537098131660d6826495a711442878ad2986f058c5274a0f855e314c0bd8113141d30c6017802d04a930be113873a8357069c0d54c258a0a31a22c5c44f0b15304e1528b5c950f146c54343d788a60d1c605837d07ae301a605c34708a60dd2323c6470ce92f9e263864c975b0b1c3b44573882615ca5c5c2930586290a2b9c2f310e22b5c2b9463b8a1214bc2668b85014a2ab431d82cf18612e1629786810cfe19e431c863702c6152c2bf82d3149d191e323887096f718e416c854a8837106c0e444ab8a12131c540868f0d1a1a2c32486370b5a12ac0524b7196321d7a592c40f07621282444c34d1111211e32a8b25108d2cf60b18b3a96070b145814b3b8586169a2d4ca470b512cbe0638b46960b136c2ae43f787d210441fb4afd8b0a14e41a084ef0d1e16a2564c4c50fd92ace04288c8955f196460b4a978a5e16a2530ca61143128de29f8a368d0f140c5b841eb8a760b1c34381ea87fb009401483fc95172b244384a7188a6289a32ec50309922e2a313c503097e189c2c5463b8a0213342a5863b0cba0fbc31b884694cf0cc41894a6194a631a2514c50f08a21642511c33d17cd15c613485710afd26fe2268a96930b117c32a497b82b626224abc163182d001e2ec85eb000d01ae03580949257078460f40c18182304c61280a2924326d448d83f3135d23064c2898907e6243a072c11101c9209616b89c08ba7174c07142878122024c61d8c49162e005c02e80e9104907360488c3b039a0a1a449c3c90a7a29c2445c1c71515181e31c860690eb146443a41eb8aea07aa192c2a118b10bde19282f691130f3c6174887858a30da442c0af181515e60568b3c895f15e425748718aea21c21bcc51906f119d62bc8674894f00ec25344ad8ada12b2441c05f09bd21d61ea855a90af019442b440d807200d420648698c5618dc310451d8a3a2eca431c3ef1255215e02e83e090ab2bb43a748538fde13243fa485185d60bf2010c53d0041213e07e8bac830305bc0c0484d869a119c21e48478ada2dea420c3bd1081210e0428513145120a62648a7c903709c415b41df924a243c0968143120e2d1c45141d783ae077c27e47d7826e22ca3e4c4c30ab91e660e18b848c4315bc31047858a822bf21f5c56f05e60faa0c6c56f03191dc6281858a84af095c06c82508e9328645238a5687d713341f58a228c430fa4310407380e62faa335c129125d187e163853b037e2cea259c515096507ae22781ea8b3f144404443f98cfe18ac1fc44e788262792204c51b03dd07ae14c858e839315bc20481c90386139c15987c90ee209a441e86710c92104c1f4866b0a4a0a1c0f581710f3212bc3eb859f087e31ba2c3c749108510263c2823710a610241238587111510260e4852510c6206c42b884d05860fa42098409105214ec526868f0d1a19243158637107a199c261844d0ade0fdc30f82f10966213a204c1c118e2211c2318a570d1a18bc204830710a1214e431881b039215bc4498c8b0586091c429885510d2146c225850f038231c43d58afa8ee3206c3b8487188962862429c85510ae214c2878c8e90d320a442a8aaf10ad218e40d866b10ee091c421482184d21dc240dc1c90b32139e33584e68b33149415a85989023275c4ee857b137901e6061807883930724559844d0f920fa42098c6f0ee11d2642983b5108d0a3e61d88b2839319ac14781c90562139e22d8237102107263ef828f0576206c2ca8749046e139c33587c908261e644f28c95059631c40e48091103f0214466481b846e19ac408c7c908261e642268a06901f145c2cb427384d209ca403c9a3137d1ffe19a83a48be321c42268874851f0a3c335856f0c3217c415088110ffe206c226880707d2104c410853b058a2934346862b0c6e0fe4582883c8be31d24147866b14ce02445598237010a322446045b382c617c2147c28f101e0a84147866b046e218c209880f10b602144608093012230ec58b805d002e255c4bd80e702522482147c2910e920a3c161881f10d216cc11b89d70826221c597888290d32cc440f4867805e00b412b481f903e21a4335885b10ce112c63e48698e920a3c40f856f0cd60b0c3cc8513046e275c209888914c22212147c86910420a3c11b8c83111531f622d89d8982f0b143b04b318a2e1662597c22716ed2abe2878aae956719ac3cc488f9262281c1f989f4903f207c5984587847a161c134841307d215bc4474893846e15bc445885710d20fa420982690b0e))) (q (q (ReplayFast.packedGroup 6 0x1634145861910ce0a5a0b3c00f039e131407986c70ad6015c02a802d0062016402d8ae10cfe19e431b8163001a195454085a702ce130c2bf857d05a60bdc207872b02ea08ec49041758a2a2eca0b3c02f00621ccc3958515096d003e07986c7098a003c0b381d509921b9a0b3c00f005e00c40b3817509721b920bac00f054e131407986c70ad6015c02a805900b6003425586e682cf003c37482a701e61b1c28a851902ce1b8432384c70dcd003e15380f30d8e20ec0ba800f0a4e148438a81670c8e131c399400f907605d426280f303820a9c363856b0b0a015c02a805900b62f0c145800f02ce2ab433c8163001a2a04399400f80ae00b4017803100b212dc57684c304de1bf4134891f0afe22444e189930482003a0bac1c1098a03cc363805700aa016402d852f0a060fb45e1828b02e90fb615384c501e61b1c2b585210c76131407986c70d720752153c6c701e6131401780310dc620ec39181d509861334602871e82eb003404441678d4e1b92079c2a702ea10b4153816702ea0fb407986e106fa05d21f6c1750a3a0a9c0b383ed08b216bc134805900ae09bc016805b0e121b7c383883b0e16137c26680e1123916be26282470b5e1c7a22cc51d098a00ac01786fb0dba1bd40e0883b0a4e07b407986fd043a074437943ed82ea14740b382a710ce0ac415a86df0dc61b8422c86e482eb059c15384c5005600bc01887390e321bb40e0883b16fa149c0f68737043a05d43808aed055e1cc438781d185862dda0bac7390e4e015c02a805900b608fc134826f001a0fb20b3c6cf054e0744324805900ae059c11f826f02ea00bc13489928c93059c0ba802d005e1974392416782ce10b638b837d8a4600ac018837c82cf059c4338a250de9059e262805700aa016402d81670dea0ac438182c3001a169c618868d04ce18dc562871282cf015c02a805b0e221c8435a86f3161a1bfc216864902ce106c4bd46ff8a46073c01883d68d6b0ac42b684c500ae0154015803100b2016c00686ff1862211c133870b0b020de456a86690e0a19240b186b48e431bdc15887068e23073c40d85af08b330c413384c50586116237fcad50835116602c805700aa016c006856d098a169c610868d0c6e1604562841b08b22aa439941d18a3a0a9c262805700aa016402d871f0e5e1c442b786ff0df6219c14582b10e1200341618c310b4e099c346868b0d2218dc30185b10b022bac17182e1083604a4097845903a11bfe28e872f0e3e015c02c823f04d209bc01680e1123d0df61a3845706f90a9e36782a70d5916be262805900ae015402d800d05ee0b0c2d3868d0c6e0fce5628720854f0a9c22683f2854f016402b805500b6003428e8353005a00ac017803108aa23e421685af11421cbc37f82f301c20a9c494889f0dd610c40e0883b0fe614940f6890307ce0ef451f812b130d2286016841b125e147401880e10df60bcc4f945af80ae016c22a842d11f201540168031186216bc0ad88c0852f0aa42c682970de51b061338c308d7b00d454946b989921caa35ac46104a11ac623085390abd1a9e41d872c8d43140c2c841d1805a00ac01788a103a224422b4c08509b30bcc46444c580ae015402c805b17bd0fce02b802d0062016c214888e87db015c016803100b6247c4e189cb07ea0fcc4e489c7090a10b21d2c30714890c4e384851d0e1d0bde133826918621bda079c2b31921003e33483ed0ad1003617b806908ba00345ef86a70a820d3435680f30d62117c35a8c830d42251435c82f30d721ac4007803108ba0c4c35e83a5079e1b0426c84c4928b15044a286bc93db2a2c33349458a3a1b3c225800f0a6a0c4c1d283b1079e1b042fe86c68d4f1a9c23186b0898b13144f684071289320e0158031190532460e08525178513ee5238b0085ef0bdc5ef421b807e00ec27d84f704350bde17b8a2d8d66118c35542f7808200ec22e834d14590026254800905ed323e0618c8e90a30cb44284c8f865e0e541f04bab804600cc5d54bfd815e2ff2645c111179131de17483088bdb17b40774be1863e29d2319c327077e18cc20f439d836e0e725dec04d02cd2e160888b84970f17a42e44b85891e19f25c1c10b01b52dee1b6845a96f30db46144b33977a022a569c1110cf928d60628a349597065c0c34a53898e13143f9454b8a96294c29b4a9980c60572125c24b173d280e1348a9893ff045c621487d892e2de2298c52d0a6221f24fdc49302c127e626487f092af255c4a681391165255e0978145115923de47b890f028a228a47bc14111ed244e2b58b1891f307243ed48f7829622ca47ac51116b921564c58a0708fa2802407cc7705051c762c988ce8cbb0384489464983921c7223dc47b08f227f2306c9570cd117f6287856b09922e1c50c4593931604f409589311696258a294c3e10922203a274c9ff11ee0e1c4fc44af91ea0e2c4fb43fb8ad61972167ca0313f60e1c47c42cd9196257c098892c84a314e42d1424986620cec1d241d58ad6140c29781d504920b341678b82849307542b585030a5e293c5998b7b0d1d0756281856b170a2d720dcc29d02b618320bdc2ab15e617f41244171805e2f820aac1550fee1fd4644868902e105563fb815502e31f3c22f87d882ab1e2c3fb8c89069a11743e784350fee323c5698453054a1fdc3cf850f0f82) (ReplayFast.packedGroup 6 0x50c32f46318fe60ef41db886c826f04cc09b8898888322c4551400183f200021c5c12b0252228a1adc38b08810d6618d83850881086607e821886ab0d6c1ac88cf06aa23221acc35706b227d21adc9f111960d6c50045f791ce0e1c4d845ed859e0e241c288f28b7306740d08990805b00b445e4533866a0f9a277c98b029e22ca271c98b026a243a25ec2b314a90df608b80cd06f9090e0e0852109f9038e07d80d30486038a0bcc36b01920cd40888bf918522eec034801b02f22e82258c0cf0aaa0cf41f0433982de290401f833909620e4c0eb85b917b50e361c6854700411296208898508be0f8a210c03d007e09920d6c03f035a01a21ffc8510ffe0c0a1e5c3d1079601a21e0c4f309e200ec02083ae8707100c03f405b80b62174432405b80b6216c1db88588653254c4af854712cd0b863d5846108be1ea2107c20f154213f213bc53d1731086e3278637094a12f41ff857c840304fc45941ff86d60bea081c023016629d203fc0fd084218c40794007817216042be81030781000e0e38b0d0592086c03f4001832a001c2e280950002000c2f641c98fb607243dd41a7834e31ca0dfc4e3037e160c2818533044a164434086790d0a17dc31c84ef145616c410081ff18d22e4c13b82e505c202bc1c18199065118d657a862706e22be2313c0910126005c583417b8aee05ea30fc503163a2612306c33507c1158e14982c3149a1a2c30185ad0b1e158c331460b88aa2b3a1afc02300520d0428283b506bd008653e8a5914ad003e00780208bf7003c31a41b3801e06ca272c00f09c917d600786448b73003c52f45af801e28ca034c00f00d1161613d82b883730b140dc457f8a1e2982004c19f0011159e0198bfc8a77042c5e4451f8ade2bda28ec56b0c4d13a622f84e88a1b0c6463b42a3854623d20c9c19317fd01ae054806a89d3110c57144df889e2b620dac00f067e06d454744ab83ba307a220c0f701a6101c1848bb687ef317414982a30e7d01fe007812509ee0d3403f437588821b64020803b069a0ea429e8c230956013400886b70d661a5c36189850d1e1a2c31c85ad09be1a8c1bd84e90da20dd42b18a250516187c34e82b301150dd6020803b069a0ea429e86c3130a1a3c61186970c72137c35184ab06ea0bc4346862b0d5e11141fb44e98d0e1aba26fc3bd184912ae27884f30751110636c84ab0d6e005402986ab0d76137c35182fd07661abc22082f313dd137e1a384ab009a004400a805305fe147a255c6ab0d6e118426f86af088611a425544df959e1b42262c4511431040e08281030b0112de0278bbc8957010401d84e887470f1c50f83a7184e2d921d0c3a3074213f222cc255057910b6216841b0fb610443e8442d8f761ee420b87c286fb003c51143138af62332184c5c70c2a025c0028308856b008c05485aa853703f423685b8852f30a404681e300e90a36030805f09b909062b58577109508f60fd81f9133d088647288df03ee23b20f4c925027a230a0e9c1d313060b4c4bc41d385be20920ddc0c316a503ce07e80f080b70ef41da885e80b326dc62488ce80af071c10940558c62194a018c13d025222a2017c5970a4a0ada007c00f0da900ae29e83cf08ce17ea007c0570a3a00ac07982970d1e1a2c34885f50c0616c416281d30e5a003c018870b085a219c0df86e9051608f2007c1d300b6003c02a8059005608e402b80f3005e2974374827303761bf20e9c05b001e015402c802b0472015c28e80f3048200bc44381d306262974372827303761bea0e9c0f300b6221c16282970d2216c434586030d1e17d402b851d00562bfc37d842d10ce1b941458c3280b700ac02b851d01e61fcc397805b0e6906ee158886680b71404162853b14f619642d24031805603cc38581e90df900b60988952805700c4079824100b600ac380886705161b04330402b81e60b140188c170d2216c4345860300b6073c0078a9d04420904016802b0a3a06ec37d886705620a2c18982e5051a2bac094889a837700c415080f3058a00c460b868f0a1a06ec11086910b6217d40e7800f153a0b940e9802d051b04f448d423d986a2baa02dc0f300620a6c0e7800f153a08841628661182e1a442d884ab05c900c601880f304822cc402d41e9847a0a3430f405b8dda1ce40f4851b043a2f0c43381c30e02280c38740318062015e12086ce80630ad401882b3051603cc02d821d00ae1c343798269058a2a243b04057843a03cc25b80f30a760b1c3058057005a00ac172815702b623dc37c84550e39016e28b851d01e614ec54d84c308b20b1c59f8643098a1bec1be805b0ded131607984b7847a187a255c02d02ae0b7c45a82451235116607982410e1a0c4c379856d04d218342bf40318dd603cc1208031056a1b741348c170d1a18dc22c42b581e614ec120800f056a0ac401886ef167e19a461886eb04ce116656286e6885b003c02a8059056a08e40f443f3986e19e21f6c0e103190bde16381bf0acd090612086ac854f117c2d14297982e03ca120c0f302eb0b14302867902cf058c3b040f3801e1a5202dc6750de900c6376851d0dc9003e01881670d8e003c33f863705ee0fca018c167098a03cc363856b00ae0154015803100b2016c006800f095619e40b1865504a21ccc38d83790e2615cc394400f81e6003c28886c70ad6)) (q (ReplayFast.packedGroup 6 0xe24594405b80b60b0c1d941078186201a082c105020d201e1ca88068e230a9440543b387661c42148c29d05211a7e26484cd1061161e34f8586900f0cbc1f2469f88d61a7c4244805923e255409888be85230a44152883e88430144027826f08411ffe09889608fc3112439747598252262238ccbb10de512d6048809318521b3c00d801900c2017c2ae84b509b51c363868719028a04bc454471992a204ac45d470d928e25cc09c88ae8e132d1c38c8429093d1a4638489b885cb305c34885b1058a1c341728759044a1fcc134880889bf0fa426f47bb854a142a3d5c2a514511d86116853f10e91d661628a788e7f2c84285886110251ce605a804a83bf2ea45a381de87d7104c1f546078c0e31a2100c97f118604ac4ad41df83be08040f44737919e27640a4893087ff23144f3814b124d0bb617683fe8e6b15ac2be4733961e03b2398c30715a11cbe1288a470a15162e2ba858a85832b5c0c641bf858206fa326c22700b1157e4eb89430806276a284c46315f9100655685090d0219fc2af86510c6e131c2008be68a9713242a545378a0615ac29785370abe1a0433f86510c6e1932396c56b0a0614bc5c5464d89921934200c4010af91cae2b58b890a151ca600e826484030524100471d8a7e08b461c471b924a25fc094895a8b672adc4ba428585660a12192cb030b660c9236cc8c30e3a276227bc0e10db10c7e35d897481330c7c38d89d8806700cc04c44f389e613dc2ab46dd8dba26b2393c4f309ee0d1c6274725832e06844cc47238d422c043e04721866a306a036c06d00de22522a9caa10aa6153c60a42d7900e268c4c082df13510b4616b89a705a226b238fc0d3109d12b626684ac8e3b05144bf40cf819e1c7a083c0fd020d1c5e064871d1851041e08389388d6f1c5c4b888db12ee24ec35b896a8e3f0a5c353871d95ce2d6a184c405061113be2778143028e233a38dc31f131604fc49842438a82090a38cc0c9168d0ede030888287670edc1d947178e2e02dc05588e28e2f25c405688da8e2b2eb441647138ad62bea388c3b711190f261e4885488f7144463744778a7215d42af43c988f6262423b89868697146c1a543a98a7a0f241d48a8287572f340488c2900ee0eaa387c93311a204f44c6470d858a284460b43b390f20ecc43f470b91aa07e448a433f867e2c12384c9e905a6272a1d7c53d075d10ae08a842a867f0cfc19d855c875330541d44707807601041d3470588922bca37fc2c3058a1d6237ccb17119d1b7e37c893c876f1b7c37f83b710dd1c0e2818c110d411b8e297852d0fe11b7e1de86fe83ef26840fb81fb11c100b6016891a86170ba418c830a8db7214c3fc43098ca60c242ed46bb8dc6246a257c6db095e2f1c36f44af895e1aea380c0f716d917b606285ec83ff0cd40ff429b806a0a6a294cad50a5117f629685fc8dff21ec1da88768dbb1b744f14591957226e2194c6bb065204ac36d43f98b2215d41fc46fd819a0f92372c1d30dca26b2000c97511ba02b400046d58dea1e8c22687c48d731b5436c814b0db51106499814b11a10dfe37e837f08822434096890488831ae409d88fc86ff1bf41bf813f08811bf637e890b0d72248a37ec37f12fa04a44ac46fb8a063232376cb750a991bae4ab898b119e04ac4b145ed974e2daa257c12b06510b3e2f684af059d0c7e18f86ed121d0c7e0a086ea817702bc05d88e682070c7c081420f841e01f2377c0b3016a26ca0f4c1e912fd1b7e37786ba87172a941c586df120d00be01782b88df3229409e88fa8def050c09f88a28deb114422787948de7258c4988131119d1bbe36d813d0db11bb60a389248dd705344bf46e991ee3202371c13d117900064ba88dd127a00044b645f18be21eea271c987119604f4496437f829a1ae409a894886f71b8c2718931025e241a1a2c37f0a462b3c1bd834505fd1b9e094813f12b51b1e07b80ff128100c60188aa684431aec194822102521b1a372c97505aa2692371c4e3025205044b144e389c62532370c1310266230a36fc13d11591b762a389ea85430a4414e82a110090b7605686b685b70b74560897505b6269236dc8bd11a6151c46546d9923624d42a3892c8dab28044db854714190fd64db891b07ea26ba367c1e118911b1e48d854712691b064c3892d0252257a11ec6c112e9088619486bb025224b20fec23d044207f44d546c1923604a44a946bb946225d235cc141028e04bc48046b58d721ad444d8143122d1ae64b788af0292242235bc0fb00011ad609e813f117118ee55e843c80631ad4018812b113507f60fe8996888304cc4a5406780ce1102214c06100ba10a2220c063085104de31d8441026e229c47e46b5806223fa356c291054a1e3a11ec23d0441093e12781ec8d4f07640f184fc862b0cc418a45318a5e14c2318c6310fb51a7e2a28587076e210234ac6950fca13243f04695899a2b221afc69f06be1a9215ac225185d026615a8a91013119d601f81a900d119a607f8101138d198e0b58aca8cc3239c5ea89b082ff05fc12a454b8a0615ac2a5465f81f623ea16ec21d15820b7458d465d86d62f5a32cc041065a01a2327c0d5175d192611382250db500e601c8be08b9717545e2450d870e2f542e5850c811f07740474645933606544d2430d880a2d541d6830c8c8702143a8463b8882) (ReplayFast.packedGroup 6 0x104c4fe402f8a5e10fc01785a30d1616b43508771014a04b42b586350fc901762978adf16fd00be07680eb173e017400b808d065200bc096866b075208742bd87f905ba1c0a1c7c413076a27f20f8c1f10fe610fc24f845d0862119c37387f70fea1ec4145872e852710fc24f845d086210bc373838b05160af4403852b0fee0a4c2d14373851a0d964fc87fa83e3079c0f8430d8f121efc0f5876285070d3461f41f1893e10c411086e70d9e0e2a0f3c1e7061a127c218845d098610fc14181f109860a0c36382bb15da13520f8c62715da0edc63581f0850703b4075805d002e0234146812d05060a4c32a430d893e0b96218845d098610fc1728c530c4e0d94186828c86cb0a2414181c7056a08cc2d9430d825a117421f82bf0b4e1a2c2d6873f059208cc40085b285cb03b4075805d002e0234407812d057e0a4c1418a9705190b763d083b50f650a6e3ab875f07da1d72149c68d0d1618ac2d687230ef21f4c3fc83ed0f890a363fd87a50ffa1f544f687c6850b1d1c231874285071fcc3e787f50f8227b43cf41cd98a607320f3c49f08ce10bc21886e707160a0c15d81e703ca12e2141c38b0506314c146809285070e2c37382bd100e2c342a142798f6a0ed43d14273854a3152132c48f0df90986133858684ab0d94390423188060a6a0dfc293037d08be19d852884470c7418641f188a62ee20edc053009a0f9a0e2c53f181e31e20a1c013009e039a082c8cd0ffe24ba02dc05b04c902460b08237085a25ec0e44081971e1b9203bcb150e01016e6398254805f1adc4c4400180ee016c00081c5005e016c0f88077805e0204159800102b202045098001005e0204159810516f2058402d81db0d82165414586cf0126024411e806100be2ed403b882d0286222c401822309ba08843b2815b05c9076e5098595096904160b0805b06f502060b0808100b6000401786e703e20562064c7250c890206082805b000200bc0ed808101920af40f0843f161a0d3c58f836d01da10b40328063136a137435e41db80b600040b0808101920db43608105051611740ed823708f9041601780010102032415e81c306e60a12064c45b0103020402d8a73005d020602d82bd000200bc5b180c9010207840b0828b08ba11a41bd822f14a20e5c48c842b07910326000805b057a07840b0837b0cda2cac2f88c8480b710c4000805b005e21040b0827b12560acc6038bb50dc9016e218884100b6058439b8001005e0af40f386d908d1016e000892b005e09ec0b08ac70dc9000600080c900b600bc407828305662c3411981610b66200c15a87f30e9e1dd413987648003058402d86c7005e09e402d88470c3605843758b1f173e19ac4108105161216541188261000211a2082c02f00b603244238b9f161a1ccc064802f00b62c340b08957069e0af413c81610192016c017866b1042211c3758b1f0c360984234842f071e13542908001874216cc33582dd020a00021c7c3a906521a541cb8a48869f1fcc3fa87f712261d920e5c8a5126e04c447d40c98396016c064428594da11a20e5c46902c2016c1c581cb09fa00bc1a7828504610d3e21182bc84632c3411841cb80b600bc27e81cb02c21bac1c5834f0c3611a429e838f07a6156c2ac81c7079a10841ce8c590df513f6234816100b61bac1a7802f04f229b21a7c595069d0e3e29e84fd071e156a16ec8090fae0b744a7812b116d016e218805a8db30e3c1cb8c7e89df13bc36c43c98792076a02dc16100b51bee0c782648be317c422384490f45076e3ed87d90fba1bec3ef405b97521ba2017c02f00b60adc38d81c582c20564373405b805e0adc02d400f8032004400b81c5001d016e0b0871b0d8d00be02d80eb002e03b402e8b1f005e1c6c0ed8727011a10ec512836d05220584318cac30391076e38d802f01930584363405b805e1c6c0b086e6805f00bc02d861b057210bc07680eb173e11a4031878505961ca202dc02f0572115c15c8525005e076c42480c90e3610bc02d44b9851a135404684b90036318202dc2b902c21b04318805b028620ec12d882c8c6305843c28237059620ec23e882a81930db40644143828618c20edc84903b629bc23448498e36211e0b0838a908305845d480988e372ea438d482190421f6a38dc1610e36204e21880988e3710c401746e78e361b9c409890e8eb31d644b043dd8ed21cec3b5859f0ecd032606483dd072e313a41fc72f0f6120ee4c189270252257223ec47d085a26221eec36d07b920c61b688d68dfb0e5c37e417d803205f23ebc8d90256225239bc3c9039119b602f806317450ea6469898f0256259a1bcc379068619b41d446c7825a0802117c22f1506023235ec6bd13f9197e0cc80388b0f1b1c32f414384d2161a096c12d0fae2532096c12d028622b2335c97912aa04ac45f414f9392247c0a588be829b1cdc41d814f029a228a09dc8310cd604ec0a689069077230c0a589249063256c492813513b11d865e68be50ec22a0c050482d956a25e2412cc1d10351b9e37381331299206e0f486f78dee22cc0a4890e902704b448346bd8a8e282a335c93112c604cc4ec40fb81f61af223ec47d0cd62582405c91b028325d40a089b6901324dc09588a48d6f258409588cc8bb31764079415981da03ac02e8bf2820b04140ac86b6900f076c0f384fc8767)))) (q (q (q (ReplayFast.packedGroup 6 0x133441c405d906a1a7c4194019803200bc24884850b1210fc229842900ce01f40518239013a01741a740a380fa114c00c802f090a162421f832901462c345e387090e1d028e2c486ad03ce017433c8b3d0f1501f600c802f00ce10a42298491090a103c2c4843f00fa08e404e80a304e205540608bc70e1216241d08b7f063e138c33f85470c6e1cd2060cc3d057e0472051c589069e1bfc08e409d80b60a340e687f712ea130c06e86bb0e12088203ec019005e10a42298491090a162421f807d013a09c458682c902aa2f1c5e7870916fe1b7c34080350c3a18e40518315144209e41af82cf0435028e033828305f60cc426e8c41040e12ba04ec40f021a027453382fa813b162413c8c890a620fec0d3407d88a60ca202dc76b044a1fda00cc02f092212142c4805b08a60714060801915b61c2440d4019838a10a42c48019014606ac18a82ce8033019c214853d111200ac211809d00fa2e7415e80190a2a09b40bf40c1838a019c214853f0e3a000c1648619161a071c63f81250a2a0cfc0608a2114fe0e4c1ee40c18a7e222412482071881016e24884850a8a16242358453038a036c0868c6700b61ab44ea89db12fe24944a189d101722f1419085db0c2e18541e18be307020c3c4e9405b838a019c2c482bb0572146c38e8c6305960cfc02d80c1023609dc5ce82cf035706ac3db41d3890a00ba09eca67074d036e08780db0279071608a8b4b027b2fbc279843c825b067c4ca412b8e3a303c5508216805f11540174081904a1b9a03cc1ef06a100be0958079005e121c21f8453025a1f143e9827901021ed2096c3b1087e0f3c1a687a30f8a1f4c3fa87f907d2104c29785050c9604b43f3824318ae1da4557854c825b2de440f8752825701e43fe410d98ca0b92040c41308c6282203cc02f00f20f541e783d907b6121c21f8081079204340958727087904ae1c5824b0d8d043613c856b03a604343938c2915ca07140d5846316e1043613c856b071619ac09680dd0b1e2c6413482dd0ede0f34127875e810300bc03c83d5079e121c1d8843f183a10cc09e82790ad60204133810d022604ac36f86f70b1e2c64340867f0c3a18dc2c084030f521d7c3cb8341181e143c1428360810309e42b581df0516163c33c816301020aec607830c810309ec13e808083bf0a9416d84b11021074e33785550b2106ae3d3812382ea1d6a03cc453005e121c1d8843f065201e41b982790a0614bc5bf811d0d0219fc15f86390c6e15342a4821d0992048a0d3c5630f11048e21f82790f7e0b5c3e6407980f2213208ec3f316fd01e621f802f07620ca41a683d1090e307408e8241054a2ea40ef82930e1e0ae415e85850d0219fc138827d149618e431581550b42140c3818549043a1a54121852100f20e8414d81ed034e07da08ec3b103a6206c37b870f023a1e7c44087eb02aa143c1618a62823b1c8c33c81630d0218e41d885030a5e1c0c2a48a4f043a130c34a82bf15ea0ad415d85410246071c109826304ba06ac08e83ca83a703740e987cf0f3e1fcc16087c083a7140c2978b7f0d0219e431c81630a9a293415f811303a50dce3e787f3191222ac3e0432986e61fda09ec39d0652262409e88cc8257263438788d1139604ac0898964805f114c017430d861a1bfc2d2438f89ea13e42ab421b8f5e1e4c10d87a886a3200435a42938ee213143cf4285810a0a1213cc3b507a508062b58400805f127c21f845d0862080401782790a361c74233842f0d5a0f241d483d284f3117421f84670d5a0f241e982930d8209e402e883e852703741c7805d0fde1f143e98acd0f69073619487fc805f0804218845d039a0bc421f8c53005e146c38e827308ce10bc1a8839707a500be629845d05e210fc01784670d820d4413c805d05250d463d287fd0faa1f1c3bd850f09bd09e613c87f4840310c422e843f08ce08041e442b5856a0d3a017c467087e0374017838f0fed0b961a8843c81d703ac076801f05c90f7654f861904ba116217dc34d18d90b9603282fa805f0b9401741e78a162c044308872839b07340f343d38ff21f0c27d80a4879b1ea43a387970fa614e4287856b08f6290c3c182bf18790ed615287f885af104c41e826705ad073621f849f08ba10c4233842f0792080428d8c0f07420ea414586ad039a09ca1d4c39705960ea43e9871509ce1f121cbcc53147a14ac2d183970d1a1f4c3e287790c6e31d21d0c7f90f8605d43b3420184020a2c1da83f684030e8415d82010c4e1b9a1d0c3cd07421ed43a987a30a720c9458683dc87431cbc2b583a116320afc585875a879b1fe43a887b30f86144423b43c98f8e1f543fe87a5073a0fa428782a50eb20fe21cbc0890e5e143c1cb43b5839a1c421cec39d0ff50ea639787a70eb607ac3bf43a18e5e1c4c3a185130f250e763e384130fa9093e28d81c1045a093c543439790d605d4417421b95e215ac3b8867f0c6e1a0431c85030b0614b426483fb0a3a17f46288b81043610640cb85ba83e314bc2d486a0839b073436341e783e2079c3fb849f01ba10fc233838f8fe61fd43e0879f0f9e0b7443841e783ce07c4017849e86531e943fd87d50f8e0b06160887085bb19e40b1867f0c56063452b87a6814b1f4452b87b2805f11742188467005e1e943fd87d50f6e0e3c3e3402f805e1fe43e287d304f2) (ReplayFast.packedGroup 6 0x6ac00681f08117022c0d6413780222efc0c3408b809e004c04580e7026d022e0a386c3009a0044028820d011608ec34982270e1906b6027801301d20dec09bc011177e0e2a032c13706fe0db45dd40318762051c027804d0026014403280e90d3606b40188b09047500c65848030835b051c36186d1053e140c340863918d22c3434b4031828e1b0c026801101161a4c113803080cb051c361804d00a2314c349823b00c9018e0318696802b2b3c0a3804d002a014c25082ff07c2148c25e83d68357113c35741a78d26314c34d4147828e00fc01d8a9f034e013c026805100a62f7c34b81750d5d051e0d3804f009a01440298bdf0d7e1a743658535053206ac34b8147001a167c34941ab83d61aba0d3c6d10a2e060c048418782860e2a0c1c4550b2d05fe29786ec82fb1124368417387c6168a0a3c1c1045a14fc10a4145893601342cb83c1045d05062338706827f15d453140638a8a013402881f5044a018a099c505077a181c32b4117869a222429e8c1512d1041e24481d282030d5c39c40e386e217b205dc15b0391025e22781be812708cc032c2270009018e11c8004807b09345cb400f977e003c00b8b10800b0014048400980e20d9c0838c0f03750016002893f0012019201cc33d0359002600489b7000a24fc09a8953170600240a0402d834a00e2004c009136a124c002893f02122f3c11e4009800a24fc01e840f005e12544d98327091226e42358009018a2d8c01b88e701760e245c1895300de170404b83530b8a2fac049801716d6246c51a80250202269409989a703ca16e42db4009800a24fc01e840f005e00245c1802c8013038c002c005022e00244d98487092226e44da84030d6600ba004c0630012001408b8143005d018e03188e7001200144ba8117090a2f1c08a89b912a60e2459b8407173a26c2031cb630076002400281170b662f1c0174009800a25d435d891b000a25d400489b502522d8c4a98005022e12144dc8063080e26c40208975076204fc4d3813d0032114c61d81e5055e29743bc80e10f8904f6632813d061d018e0028117090a26e423586530bbe18245b188e707121192004c91b000a25d405c8117081e0c9c5b1802f11ce01040c3400588d605144d9800512a603540318489092626e44da8403064e213c07985db0b8e002448d8921026222f45f8837100e22fa4330400980c6124c4da84891372100c002895301aa03cc2ed85c708d605144d981110286002445e86ef028e02fc1d988e6828f0c9c07e8035080603cc2ea8b690322176c30b807f028e0d5c4d7865914ee26c44dd83850996088a0a3c19117ba0f144d884d10b5e26ea004c063092626d4235800512a6035424489b9080605144d98327022203b45b5801701e6176c30b85d70bc217742f3807f018a2fac5f88b3306a626bc57681cf110a239c3b084d51376208c004824d1321018e031891b022226dc00289530272180445e4063800a254c09a89b6800b0014616891a800b018c4db817d017e2d8c45e8b271236052c4db8145136600144d8831b017e2c9c48d80d3028e11ac2448493137226d4203884e800b2d8c606839f000a26bc196814500c60ddc5f44147800a26bc0a28c2d1236018c4db83f1136a123419b814716c62e44606854118020d0c1bb83a2828f30b448d8063136e0fc44da848d137205144d988e701760d644d88005135e30b448d8063136e0fc44da848d028a0bac601830e80c730b448d8005135e05144d9846b0912124c4dc89b508060c9c03188e701760d6c32989b10bb62fa430b83531109018e4dc8c2d123626cc05f8b631722303445e854107021bbc031835318963002031c3270806034c07b8b51077d00161788c2d000a248424983f4800b30b448d80f7028a26cc0a3846b034e00145b188bd0dde052c4db8489092626e40bf89b4800b05144d98c2d123603dc0d38147064200a401a846b01760efc02586250c4606442e886130e020be417a823f02e600144c8818300c5069e1c08c0d11ce0e244dc8489136e05f60a58063917a018c300414786a60d5c0be414588d6123c0668497092a26e44da89b7028e26bc191814482fb01cc45e4147892a26dc0a3891b026a254c0be814b1179051e0a382eb092a26dc6168953027207fc45e417d86d601ca0a3c0cd091e26e42358497136a12544db89b1063a05160a28b271235051620183f10e3d045e4ba89b702ae202c0a3812f028a269c4a988bd02ae28ec06c86410dc9038e084893e80cb042448d400f977e2de45b388310a36003a031c117134a042c49f8119136a044448d8063018a01944d98495091e26dc4dc83f1080601dc32982450bae26442e780e280cb0194031810b127e04644da81111236045c07a80c511ce02ec193817d030f26c42fb830882fb26d448d817d07e224844db8371168505f619380bb134a24fc0c3899101c6172c2e640e38e02038c11f89a7145e07940be418781a62d5c12285d282ff100c3194125836e16ba08ec68f0d1a18e431b8549164a15f203ac519068614f454180750d4e2e5208dc04f009a057206ec3f1083d036e017849a80ef01dc329405b80b6119c3e38a6b15b61ff4152844f134e27645878c4308a62d2c59781e8818314b42a540a3844e1d0204ec56b192501f60fc8187170e01aa033c5110b19017602e8a53106e)) (q (ReplayFast.packedGroup 6 0xc9c0588017003a230c5b485d51916157c079401d802e003c05889d700d2250c07e803d12b6035407189d116c623ac2b381f2802f02c44eb800f02220644022801d1186038c4e8803b06a6005c4ee85af13a6183c64589da802f069400b89bc807717b4007401d8322003c088801d06a60d5c4e880eb01b200ec126812d13b9007602280b113ae0c9c0348943007a256c06a800f003a02dc64583c50abe176431240b7801e04445fb401d801e04445fb80450162275c1938069128600f44ad80d5001e044464589db0abe036c07984d10bb62dac4ee8617003a04945ee89d2816302c446189d9007a04e44ad40b1807a003c5e08a710bd902ae0888493084900f6616800e803f30b44ad40178346067c0cc89a7132a26740ee803c801f005c4bf800f1752044c4de801f00b613bc12b84ab028d007e007801f13ae005c4bf843113b211e40e4400f803e25fc4ad86c7025e276401780ab16f62de42cc800e815725fc09789d9005e18c200fc01712fe045406b89d9090a02ea00bc97f13b6005c235847508e627544eb833b16bd005e05589db022a01a44a1897f01ce2f1c00f801701a2299c4e9840701ae1b1c5d289d9177e176c5ec89d50c2a2f8c4e840ab80a60722034c109015602c403480f50062127c0e440b180d225fc07a89db08ea11bc23989d513b2275c087811a80e302e403889d4815701a45e780bc814302c40a288c280e302dc05880ab0142269c46188eb078e01c2050c0b7016202ac4d388c311d62f94050836706de0812034c0f5170601a40af8495086d057e034846b02be275c0848925171a005c5c1895b01ea276c4ea832702de23ac1c485c106a62fac370416f821224945c1895b16c61b82034c15f13ae03d44ed806913aa11c40e4416b990e095419a83690a660f7c5f483ae82bf058424980f5170610da00ec9bd032e06840d2819d01b226744d389dd132a00744e840f582be2e0c07a415f81ea0424492895b02761b84062853a828f0b7c0024081839e020206cc9bd033a03644ca40f5821203d2081c19d137903d640986e6817b042437340b381aa00d405c8bec80cb12540a6402d819a0f9c5f288c300460e544e9839913b6101c1cd803501aa03c42ed80bd137a154c00280f50166273c01680650aa2277207ac2d3000902f6028801513ba00140d18102811f03d4577801280e32c4c0e78071017a023c0ec81e3132a0e4405084b103ea08b410389dd0c1a323c4ce89d113a605ac0bb85e50311051605c80b7015627544d388eb17ca2f34293836703b20e4410280a0828711bc23a89d9183a275206cc9bd032e06840d2899d134e27745a4833881af04bc5a5895a809f0c7419189d305d6274200ec01d028609744de401d809e275c06581af0222035c06c8171007e250c4ad801d13a6275410384050a1a23aa0a1c26702de29041298b9703ba075c461892502620534219895a82830ba418c82f4827f0dac5f2412796aa0eb40934137892a2b4a093c4050615046e19d8b4e820f2d1404340e982b60b0c24140db81aa0e0a061c5010959024e24a802e811b2c7c5d8802e8117021432640818a8a024a03cc2c30f1901d60b080bb130501762a2822500b901a6085867c800300040ad842680cb030c107406393ce0b4c4e4400d801a041a02dc00d03a5014e00680da8033003400c402f801a00ba028c00d06f9013e00681b4809b00340d94041801a2f2a01fc00d09c900ee0068a76802b00342fa4013801a01a2008c07506f1003601d8041001a00441d386ab00220034020803b059d004600a804f009a004c0af800d00220dd42188457028602341c540158da2005400981c908921acc0a386c3009e0134028805317be187c218829905560ab40d3869c802b004c00683748027013c026805100a62f7c00986ab001a0502009c6b3028e1b0c22e86cb0caa1a3c32888290d7d0036027804d02ba016c006803f028a004c0088063024e016c006803f0916119c00a406380b6003401f8147009a014c21c8ad507c1016e0068455007d00360a3803f03b6115c0a381db009a014c1f28343007e148c02d888b0d2e1acc361804f00a22f7c0e4845f001a0d240dc869a80b7051c027804d03b6057c0098011024e04dc513403f807e016c34b403f801a00fc01d80650421016e03186d1076206ac02d86a30d5e15d42bf405b8da206ac02d800d007e00ec22981fd00cb08740278051009a014c5ef80630a5e1b44281805b076215340bf865b145a16b41e386a310e21aba031c1470d85016e0a386c3009a014c02d800d0762013c01f803b00a21b445ef869d0356140c297829905ee1c0c2b0869680b701340a3800d007e00ec028806315d208ec108805a80c7051c026805307ca01940ed82bd0d8618440314065828e0034027804d007e004c01d8051096e00c40748ae9142e08d402dc00503ee1924378403181020262006c1470062076c0268053001a0ec40278013002201443618127039209ec5ef8a2502fa1abc25286b28063046c006804f00260044093827b0062121c0738098806300340098011024e09ec13f81470d86046c15f804d00a2014c018808d07c21a8c1e08c7100b614140a186af0d121afc11c8079089e04fa018c45302860262006c04f009a05740a180650062022c14582bf028e013c026805100a61b0c36882cb17be) (ReplayFast.packedGroup 6 0x7e4035404380da010c09888d50e160252021c89517a622da01fc6c504d21a62017c711005e0a4201ec00b04dd00ee1508008807317cc60640318fe613dc3bb402f8f32070c20484d503861024002800900621e64138802f05b2272c30c805d02a900d600488bf0292247a018c1c304b60a02017c00505b22732016c02f005a223a017ca07125e052c09a88cd18122582016c3f110c500a600c849c804f162415c82a50011004628c8010803f006c50987948037006c292859680370d4c00b801b02ae007c00d81570dd2006c0ab86eb002e2ea200fcc3b02b20dea00ec017163e128200dc01b06a60074042801f004e0a3c1bd4027802e0564459401f802e2ec4042844d06a62c5c5678161189a0c0c005844706aa228c464887d091e17ec4668441114a0c8c201871e803b006c22687448037006c041898b003a005c38c401d9316006c042801701ca1d1463d873c80370d4c37c898a802f166c15885970a2e005c3c5801b002e165c28b87f68037005c2cb8517151a1e7c00b85970a2e166c1588a8d041a2b3c00d874b16b20c044df88148037005c2cb8517159e1f8c25181bd010a024416180170b2e145c27f84f1151a083456787cf0a121f043d8844d05e6119c17683ab118d005e00d85970a2e2a34106859b002e2a342cd82b101222d6456783010b2e0074297801b09fe08343a589bf102e2034266856d0586293c5b9811d07622c5c1aa401d841a2b3c00e874b0036209c40e83eb1031007600d85970a2e166c546820d002f089c00b808b000a30ec26b8c43169623da00dca8d041a028c2cd82b1159e1e943d0877d03a21e6a00bc00509ae1b3c62186ea802b065403e40138922024a007c0f90165002e02f8a988013003c00480a112fd002600780a7002623ac05780a9015a275446189a70012123c005801514ca099200ac717052e07645ad400b8a9e31f41b380ce8013003c00988eb015a269c05488c3015e275402380a70016275c03489430012249406980f713b6157c07985df0c5200544ec8b79092a077459c816b155601da00ac46d01b9004e5b1800f118602d44ea800900ca0582007c00b001e004c5b08ac2802700240188b61001f00240348943001e002c2af801313ae10144e981c9001a04ec0a680731812149c17740138012026402d81c8801f002c4eb80691286002449280d30026213c00b80150026003c312800b13ae01a44a18009124a034c64383f113b201fc20d802f001a12544ed89d5003a006c475401d8016275c004892500d2250c1ad88851832274a00dc4a713ba27fc0d18004802f004c00589d700d2250c004892501a603dc01280350b5617540794015802601a44a18009124a034c01289bd01f6002c4eb80691286002449280f701b2321c02a841e8027002c4eb80691286002449280d301ee012419383230656013c4ea89d113ba00c402889bd01e217742eb85ff0b9e004c5558701083a09aa009cbd70cba0da40a6400f80d2250c0048b351249002e005801513a5002e00580130012026400689db006227540f4800f009225fc038846b00d2250c49280d301ee0e14203835901e223ac2ed8be50c2e2fea00ac00900261b9c0f4800f0662005425580c7009a040c4ca4015801e004c4bf800505a20b6c0ca82591339003e005801312fe01c423580691286002449280f7004a00d400788eb006207a404c86e713aa003400a89db0b6e0e242e2804b152a026c1a98225165e269a00ac31b0642274c4e882eb002600240f48bd90131003e00780138016124c08c80090c020532007c00916c607a2005c1610016256c4bf800903d2026421889db02860722005c97f001204a44924009801e007c034894301aa003c00b89d5019a002400584970676023c077400b801e005c4ea80691286275c0798b850abd002600489d7001e005c43e89d48013003c00b89d5001204dc4ec40098bae01a44a180fd001623ac00989d106460fbc004801713aa003c034894308d6123c32789da8013178400b89d50272230c5e68be500120d4c0a089d28027005c4ea813f1186004c09c89d88027005c4ea8335001e03340348943092a0da401683de801701a44a180d5001e005c4ea80cd022201bc00e8045008e010c05480ad1186269c01f800b13a20cd41b58bf900262c5c336801b15ea0bf2005c01713aa003c088803f13ba103c2ee85f90bce17a42eb80cd00d2250c005899d004e274c1978013002a06bc4de8811132a198c254817703ea020426940278976049a005c00f002e2754066811100d2250c01a867503520cbc4e982e9001605a40c7820904062d6c14b401d80de01a44a180fd0bb6171c2eb80d5001e005c4ea80cd022200d444b81f5003a269c01f89dd004e26540d78013066a0cbc4e889d300520ba432f800b133a05a40c7401d80d2250c07e85c7001e005c4ea80cd022200d42bc899d0072277419581a3004e22745d5899513a205e44614017801e01a44a1803d12b6005c05380cb017e031400288eb118600744eb80fd064e00ec1c0838713a60c444e880610bae176c2df85c717562f4410f889680c300f44ad801d13ae01a44a180fd165900ee0348219128500760078017018a230c030803d12b604e405589d8802f005c0078111003a059401e8436803b04445fa401780d2250c01e895b01aa003c01a89d701fa))) (q (q (ReplayFast.packedGroup 6 0x2063e5874b0f7a199c41e808506250156010801500aa0d4c444811700562d8c28d8515009a2fa401e85690075015602d80550095019e1838ad10099008600a80210096010428c811700b60156003801714ae1a34317804d0e62011a010c0150042015428c83d508a60d1c3328117000e0a940048067125610ea033c7d507aa157426187f114fa1944338839d0e6901563d280218042045c01584ff0a3214543ca83050b161e6c340865117ce1e72010c021000e015433c816314ae1e5a02ac021054a01942854021800e14e41ea85190cca027c6058311059e11742d1868b0b5a15ac152800900ce01543a287b90f7e07843e4802080ab113c28540158a8a013c36486c500aa1e8428c83d50cca302c08b87fb002a1f4404f8311000e0294231868f0d1a1a2c328862f0b5a2ab43f687c3004213041d2830703320cac20a88f30b6a27da02ac04f0ff61eac33c8163014a222408b802b16c6146c28a87c31736190c26c87e4806f0ec41e78843000d0056152804e800f1edc02a80830392001c3d386870cf20b840404007810e020c0e486a90d4a01543d487a7088610443db846905c213a431e801508fe18dc3d98237000e28141a98036810f021c02a408380aa0a9404187b10f6e1ebc3d485370f65021e2ba87a681071e9c3d9805501060f543c9808b0f51020e3db87b30f4e01543d4808309860e3c04387930117112c2b988710f5a19fc28a8868810f015451b81228107104c02a82a5089e1caa040c16315021eba01cc2c30072075203fc2a50a161a0c2f1867f0c6e18bc31586810c7215ac281852f013a075426784d1057e132461e87bf023e1f342098a570a3e0fa40c6883d081a0ff406f82d305aa1534080815280fb1d543a882a5005a1d1c03e873b00061d3429a853704021d3c3a5851514d101f60ba874480f700bc004407982c202ec4c540578ca218e425f8c51030a087402b407785521dda039c2c702cd01c601887f280d301a455f828880df19fc34684e116b901b623087e080d7056c224898a80d3071c03d4017802e2aea032c0170da9018600b86da80bf005c558405d802e1b3202dc0170fa5015600b87b480a3005c3b4404f802e1fe2026c0170f89012e00b87fc8093005c3c74047802e1fba022c0170fe9010e00b87788083005c3d1403d802e1d4a01dc0170fcd00de00b845a805f005c15e402d802e010200fc0370391005e00b8090803b271c4e483f1123d006e15b803a802f005c28b8182802f010c509802f08aa005c00f801b007a03b400e846710ad006e22a801b0f3e115400d801701460a1c374401f805e182c5098455189a005c5d88303002e007c0058119005900be5098455002e00bc00d876c805f1154509801f08aa14942ce82b3005e091c00d877c8087115400d8a130f4900e62648788806713243b9403180661fe401887db0ff61124152861f0fa100ce0198751044e00c43ed8a130f420ef42a2800509ae2a1451f80bb130d00ce01980390f1a284c3d080310fb6111c29283bd02661d9c0e087fb0a5e03a4638856480730acc2cc8777053a0022019c5990eed00c601980310eee1fec02187f9054a002415785450ea2089c0028c4500722dfc33c8163003217cc0524039889e1f0a019c78d0ff614bc018877700861fe42b1843f08a22d643d087fb0a5e00c43bb80430ff2140c3c68299006601e450d84ed05ee1d9c01c8a390fa21ecc18b87ed060e0e344f0820b000900ce018877700861fe43c682990065010e22a8016806300c422a801b14261e82018c23f0ff2010c3c682950061010e3fc87fb053e19e40b1804308ce0292021c7f9053e1a0c2f187fb055615dc281852f0fa2290c3e182bf089e0fa40708c3d07f2047c207815102ae014a01cc3c708a610e40d8846700720e8c09e849880830fdc019403f817e303431d403d963e02345d8849a806f111c2228794806b11240ad863f0cf61eea019c2bb001100c615c8008805f006c3d0402388ce19da00ac67f0d1a2b72005c03d188631340b0800b02ba01040768015004611540668c4d068a2b3c00d83b70f2a1ae4018884504d2053a011c01502ba0334626800b02c2310c2ae860b09b50056076815d189a002c020803d1886033405f8161000a0054011814f123e00d44e288e9117e00344fd8669057a16144e589c7039e27041c4832703f6041c01983570192068c0cd89c3139a06044c94023802a00140b08023006e003401785850d2100de0a6858505a60ffa011c0bf0086001422e802f0572161413e802305a623ba011c45d005e0af400280cd00460b4c4f14023800a068405f8037019a0584235838905a6249c07f802307fe0c9c4fd89e48047008c0538a950202151436e803f13bd010e0028045008600be0178008808b0584006814d0087161416988c4802b001406680bf014e0b3400a8804807f0edc5a6852103d900560d0803704e600fc00482b9057a09c458681cf101e005412f82610396010c48388ad178a052c2ea86f3185627ec082404381aa01b407785d70b7a048200ac1a1006e010c2e285c90b862a442f585ef0b7e011400a8895114622dc09a80ff03f2062c615876704560fec3b44015827204c446a89150e1600540c987570ed205b40bd4045834200dc48388d9115a253c07f808703f216dc1dd822a8087010c46c88ad129e) (ReplayFast.packedGroup 5 0x9c40164011805e1862007c003047e0152001c04b000614d40234003808e012c02d8003000e295c346862f002e019c02740038006016c025804f00ba0044020804d0826008c0e4801f08be0a9c0b984810d1a0ee43178637081620f433381a5001d008e001811f1099004602d804b009e013401181c9054e1a3431b866709860184040400380060124032868b0c06012c00882c304e90046032868d0c6e016c0278043011e0194001804700921a2c301804f0096130c263803b15ea00f41618aea800701943468637011a000c008868d0c6e013c03085710086283c157806e802301f400a846902c2017c4c6400380ca1a3431b808d008e18bc347805b009e00f402b8093098e00ec03d80150006072402884170022001c1d2804c8023012c00883250081024e0278637011f199c0264057808e18e4328804f10520184283800718be0144164854100ad023602d804f0096117c0e4804d01260052032c04b011a01240328a81008d0196025805b14ae001c027845f0392013400a856f0826293c01182bf00ca023c02183ed0c5a19cc049c0610ccd023e0278ae9007a296c023408d811a2cec025408d8096016c22f81c90586293c00a406f818600ea01bc54500dd000e0018036802b005401b4011802200da045c5451889021e0958036810b29bc01b4083869600da030c54500c100ae01580368103224c01b407f89d600da03ec423006d01ee28a803680ef151426b4073869a090c02a4071854601da037c051006e140c22e876b00621d7c22f875d089e2dbc33c816300fd0156152807a808b0054038403f854a01ba01bc7c1008a1fdc302867902c600dc0aa82c30b4a1faa01bc16315021faa014c307000d00863718503018202243f8401b80fa00f2001c00314d1005602a8021002a00a40038081010600a4003802100aa143c00a856b089621c4340867f0cf21a0c0b185e3010e1f5429c8251006e293422e823f057e00fc3c180730ebe04ac00d403f847e30f408f8ba901c20aac0a8893102ae006201bc0070c3a0214207876f04a21174029803f01160bc42598aed06661d1c01b82ce811711741ae83b107120b3c18888f0810b1dbc31b83410afa130c2598af505e21d1c0428362810f21c433f86370c56112c28a86208107020c0148007002a01542b580210f961ef422587490fd1020e0108055002a020c2b98647098e1f32041c029000e008402a801501031ee42b5835300ca1d243e34029802a01542b5802106a60f3c444811708ce00ac0328b630a3614540148be9098a055c1aa867f0d06124c31b85e30102020c3a28085055a054c08f8a1c810715cc1798ab30e8d)) (q (ReplayFast.packedGroup 4 0x14001801b00e219e40b1877b182e1d5c0088008801b01f4003400b8006002c3e38005089e1dec070829f0cfe18ac3ea818d0061002e29780030a0600141528031013a075404482bf001a00cc00185030062304c34285b10cfe18dc22e84cf09a20a940028269142a103c029815705ce08a42a38c5b00162714088810b0026247c4a08063003a0094118400d80060a94281852f00620224004809d058a00dc0ea800504820724358800700e61a52004c003004e001600b80050f22000c0048005002e0a943c680390139002600481c9002e00143c68791001a1e0c3c0801908c617cc0034019802e000c01f862f15a20c143c4802b005100260018017000a1e343c8878308be00d2002c00d000600140e4816100d500160028347001a000c1528045002a0024157801b044e10d422e8020800b003400182a50032005437a8009055e006c113802300b2001403b85928033003400f8078801b000c1528091001a114c0048019005a0abc00d8023002900b600b80030f06043401687810efa318c3c385730f19008e113808b0009005e0488015002e000c022872d0dae1b4c3b580970f8d005e00a8003002e1cb40184017802e000c3d28451008a0e741fd87f0802f005c00d800300fe140c0228c130cfe18dc39687c70faa0d943334017839e) (q (ReplayFast.packedGroup 2 0x2c004800f00021ddc00381c90ef601b4006400780160052000c00b002a002400781c30016001400182a5039202ec38280010d0a16c400382bf05c62c8c62380850ac9001e0018161039201ac00280010176002400781c300160a94043828900ea10cc0418007168201a423088dd188e07ec173400f801e) (ReplayFast.packedGroup 0 0x182a5000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17087 : (runProg 6 (evenMask 217) (s17087,get4 s17087 0) p17087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h91 h96 h106 h109 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have good : Claims4 f s17087 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z5071,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1153,(R (R Z7839 u64 64) u128 128),Z1153,Z1153⟩,Z2194,Z3589⟩,⟨⟨Z225,(R (R Z5783 u106 106) u124 124),Z225,Z225⟩,(R (R Z1495 u89 89) u125 125),(R Z2477 u64 64),Z3877⟩,⟨⟨(R u4 Z561 4),Z7058,(R u4 Z561 4),(R u4 Z561 4)⟩,(R Z1763 u106 106),(R u53 Z2754 53),Z4306⟩,⟨⟨Z914,Z7456,Z914,Z914⟩,Z1977,(R (R Z3075 u59 59) u64 64),(R (R (R Z4969 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5177 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u32 Z1184 32),Z2267,Z3689⟩,⟨⟨Z330,Z6744,Z330,Z330⟩,(R u32 (R u14 Z1514 14) 32),(R Z2506 u128 128),(R (R Z4074 u15 15) u79 79)⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z7132,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,(R u4 Z1831 4),(R u117 Z2786 117),(R (R Z4570 u106 106) u115 115)⟩,⟨⟨(R u4 Z987 4),(R (R Z7604 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2018,Z3231,(R (R (R Z4999 u15 15) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5352,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,Z1296,Z2359,Z3763⟩,⟨⟨(R u68 Z366 68),Z6843,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u32 Z1555 32),(R Z2639 u59 59),(R (R Z4106 u15 15) u79 79)⟩,⟨⟨(R u14 Z665 14),(R (R Z7247 u64 64) u128 128),(R u14 Z665 14),(R u14 Z665 14)⟩,(R u53 Z1874 53),(R u117 Z2848 117),(R (R Z4909 u15 15) u79 79)⟩,⟨⟨(R u117 Z1053 117),(R (R Z7704 u64 64) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2053,Z3382,(R (R (R Z5017 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5538,(R u68 Z170 68),(R u68 Z170 68)⟩,(R u123 (R u91 Z1385 91) 123),Z2409,Z3830⟩,⟨⟨(R u14 Z459 14),(R (R Z6970 u64 64) u128 128),(R u14 Z459 14),(R u14 Z459 14)⟩,(R (R u32 Z1628 32) u64 64),(R u53 Z2721 53),Z4142⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z7391 u64 64) u128 128),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,Z1948,(R u57 Z2916 57),(R (R Z4930 u15 15) u79 79)⟩,⟨⟨Z1116,(R (R Z7781 u64 64) u128 128),Z1116,Z1116⟩,Z2079,Z3443,(R (R (R Z5042 u15 15) u79 79) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5084,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1162,(R (R Z7847 u64 64) u128 128),Z1162,Z1162⟩,(R Z2210 u59 59),Z3613⟩,⟨⟨Z264,(R Z5800 u107 107),Z264,Z264⟩,(R (R Z1499 u89 89) u125 125),Z2484,Z3881⟩,⟨⟨(R u68 Z574 68),Z7070,(R u68 Z574 68),(R u68 Z574 68)⟩,Z1787,(R u53 Z2758 53),Z4398⟩,⟨⟨Z940,(R (R Z7482 u64 64) u128 128),Z940,Z940⟩,Z1986,Z3158,(R (R (R Z4974 u15 15) u79 79) u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5201,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u32 Z1202 32),(R (R (R Z2292 u106 106) u107 107) u124 124),Z3696⟩,⟨⟨(R u4 Z335 4),Z6767,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1518,Z2576,(R (R Z4079 u15 15) u79 79)⟩,⟨⟨(R u14 Z653 14),Z7149,(R u14 Z653 14),(R u14 Z653 14)⟩,(R u4 Z1837 4),Z2805,(R (R Z4602 u107 107) u115 115)⟩,⟨⟨(R u68 Z1002 68),Z7655,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2026,(R Z3235 u64 64),(R (R (R Z5003 u15 15) u79 79) u107 107)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z5369,(R u4 Z157 4),(R u4 Z157 4)⟩,Z1313,(R u14 Z2364 14),Z3780⟩,⟨⟨(R u68 Z373 68),(R (R Z6862 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u91 Z1590 91),Z2671,(R (R (R Z4111 u15 15) u79 79) u124 124)⟩,⟨⟨(R u14 Z669 14),Z7297,(R u14 Z669 14),(R u14 Z669 14)⟩,(R u117 Z1907 117),(R Z2880 u64 64),(R (R Z4914 u15 15) u79 79)⟩,⟨⟨(R u117 Z1065 117),(R (R Z7729 u64 64) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2059,Z3388,(R (R (R Z5022 u15 15) u79 79) u107 107)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5571 u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,(R u32 Z1407 32),(R (R (R Z2452 u79 79) u107 107) u127 127),Z3858⟩,⟨⟨(R Z490 u106 106),(R (R Z6991 u64 64) u128 128),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u1 Z1663 1),(R u53 Z2729 53),Z4174⟩,⟨⟨Z811,(R (R Z7410 u64 64) u128 128),Z811,Z811⟩,Z1961,(R (R u57 Z2929 57) u59 59),(R (R Z4935 u15 15) u79 79)⟩,⟨⟨Z1123,(R (R Z7795 u64 64) u128 128),Z1123,Z1123⟩,(R u57 Z2086 57),Z3498,(R (R (R Z5046 u15 15) u79 79) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5131,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1176,Z2243,Z3633⟩,⟨⟨(R Z279 u78 78),(R (R Z6529 u64 64) u128 128),(R Z279 u78 78),(R Z279 u78 78)⟩,(R u32 (R u14 Z1503 14) 32),Z2491,Z3886⟩,⟨⟨(R u68 Z583 68),Z7091,(R u68 Z583 68),(R u68 Z583 68)⟩,(R Z1814 u115 115),(R u53 Z2762 53),Z4490⟩,⟨⟨Z970,(R (R Z7511 u64 64) u128 128),Z970,Z970⟩,Z2007,(R Z3182 u64 64),(R (R (R Z4978 u15 15) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5298 u115 115),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R Z1229 u96 96),(R u109 Z2325 109),Z3725⟩,⟨⟨(R u4 Z345 4),Z6783,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1533,Z2602,(R (R (R Z4086 u15 15) u79 79) u107 107)⟩,⟨⟨(R u14 Z657 14),(R (R Z7169 u64 64) u128 128),(R u14 Z657 14),(R u14 Z657 14)⟩,(R u68 Z1853 68),(R u53 Z2809 53),Z4686⟩,⟨⟨(R u68 Z1012 68),(R (R Z7672 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2030,Z3339,(R (R Z5008 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5398 u115 115),(R u68 Z162 68),(R u68 Z162 68)⟩,(R (R Z1336 u89 89) u122 122),(R u14 Z2368 14),Z3789⟩,⟨⟨Z387,(R (R Z6882 u64 64) u128 128),Z387,Z387⟩,(R u32 Z1609 32),Z2684,(R (R Z4116 u15 15) u79 79)⟩,⟨⟨(R u14 Z675 14),Z7339,(R u14 Z675 14),(R u14 Z675 14)⟩,(R u117 (R u109 Z1914 109) 117),Z2897,(R (R (R Z4918 u15 15) u79 79) u124 124)⟩,⟨⟨Z1088,(R (R Z7747 u64 64) u128 128),Z1088,Z1088⟩,Z2065,Z3415,(R (R (R (R Z5026 u15 15) u79 79) u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5665 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1447,Z2459,Z3862⟩,⟨⟨(R Z515 u15 15),(R (R Z7015 u64 64) u128 128),(R Z515 u15 15),(R Z515 u15 15)⟩,Z1712,(R u117 Z2737 117),Z4240⟩,⟨⟨Z864,Z7429,Z864,Z864⟩,Z1968,(R u57 Z2950 57),(R (R Z4945 u15 15) u79 79)⟩,⟨⟨Z1127,(R (R Z7807 u64 64) u128 128),Z1127,Z1127⟩,Z2149,Z3527,(R (R (R (R Z5050 u15 15) u79 79) u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5156 u106 106) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1180,Z2252,Z3651⟩,⟨⟨Z304,Z6733,Z304,Z304⟩,(R u14 Z1510 14),(R Z2501 u128 128),(R (R Z4057 u15 15) u79 79)⟩,⟨⟨(R u68 Z590 68),Z7114,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u4 Z1822 4),(R u117 Z2782 117),Z4506⟩,⟨⟨(R u4 Z980 4),(R (R Z7577 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2012,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R Z4995 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5304 u115 115) u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R Z1233 u96 96),(R (R u109 Z2345 109) u125 125),Z3756⟩,⟨⟨(R u4 Z352 4),Z6819,(R u4 Z352 4),(R u4 Z352 4)⟩,(R (R Z1549 u78 78) u96 96),(R (R Z2611 u113 113) u122 122),(R (R Z4098 u15 15) u79 79)⟩,⟨⟨(R u14 Z661 14),Z7191,(R u14 Z661 14),(R u14 Z661 14)⟩,(R u68 Z1860 68),(R u53 Z2820 53),(R Z4722 u124 124)⟩,⟨⟨Z1023,(R (R Z7686 u64 64) u128 128),Z1023,Z1023⟩,Z2041,Z3355,(R (R (R (R Z5012 u15 15) u79 79) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z5521,(R u68 Z166 68),(R u68 Z166 68)⟩,(R u91 Z1372 91),Z2388,Z3826⟩,⟨⟨(R u65 Z418 65),(R (R Z6931 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 Z1617 32),(R Z2715 u115 115),(R (R (R Z4120 u15 15) u79 79) u127 127)⟩,⟨⟨(R u14 Z771 14),Z7358,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1939,(R Z2907 u128 128),(R (R Z4923 u15 15) u79 79)⟩,⟨⟨Z1105,(R (R Z7765 u64 64) u128 128),Z1105,Z1105⟩,Z2073,Z3425,(R (R Z5038 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5704 u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1475,Z2467,Z3873⟩,⟨⟨(R u4 Z551 4),(R (R Z7035 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1738,(R u117 Z2745 117),Z4286⟩,⟨⟨Z903,(R (R Z7443 u64 64) u128 128),Z903,Z903⟩,Z1973,(R u57 Z2954 57),(R (R Z4950 u15 15) u79 79)⟩,⟨⟨Z1135,Z7827,Z1135,Z1135⟩,Z2159,Z3550,(R (R (R Z5054 u15 15) u79 79) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z5072 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1156,(R (R Z7841 u64 64) u128 128),Z1156,Z1156⟩,Z2196,Z3591⟩,⟨⟨Z228,(R Z5796 u107 107),Z228,Z228⟩,(R (R Z1496 u89 89) u125 125),(R Z2478 u64 64),Z3878⟩,⟨⟨(R u4 Z563 4),Z7060,(R u4 Z563 4),(R u4 Z563 4)⟩,(R Z1764 u106 106),(R u53 Z2755 53),Z4374⟩,⟨⟨Z916,(R (R Z7460 u64 64) u128 128),Z916,Z916⟩,Z1981,(R u57 (R u53 Z3110 53) 57),(R (R (R Z4970 u15 15) u79 79) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z5188,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1186,(R (R (R Z2289 u106 106) u107 107) u124 124),Z3690⟩,⟨⟨(R Z332 u79 79),(R (R Z6747 u64 64) u128 128),(R Z332 u79 79),(R Z332 u79 79)⟩,(R u32 Z1515 32),(R u57 (R u53 Z2512 53) 57),(R (R Z4076 u15 15) u79 79)⟩,⟨⟨(R u109 Z644 109),Z7133,(R u109 Z644 109),(R u109 Z644 109)⟩,(R u4 Z1833 4),(R u117 Z2787 117),(R Z4574 u106 106)⟩,⟨⟨(R u4 Z989 4),Z7638,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2023,(R (R Z3232 u59 59) u64 64),(R (R Z5000 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z5356,(R u4 Z148 4),(R u4 Z148 4)⟩,Z1300,Z2360,Z3775⟩,⟨⟨(R u68 Z367 68),(R (R Z6847 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u32 Z1557 32),Z2666,(R (R Z4108 u15 15) u79 79)⟩,⟨⟨(R u14 Z666 14),(R (R Z7256 u64 64) u128 128),(R u14 Z666 14),(R u14 Z666 14)⟩,(R u117 Z1900 117),(R (R Z2857 u115 115) u127 127),(R (R Z4910 u15 15) u79 79)⟩,⟨⟨(R u117 Z1058 117),(R (R Z7711 u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2055,Z3384,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5552 u107 107),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u123 (R u91 Z1387 91) 123),Z2418,Z3833⟩,⟨⟨Z464,Z6977,Z464,Z464⟩,(R (R u32 Z1629 32) u64 64),(R u53 Z2722 53),(R Z4150 u106 106)⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z7394 u64 64) u128 128),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,Z1949,(R u57 Z2918 57),(R (R (R Z4932 u15 15) u79 79) u115 115)⟩,⟨⟨Z1118,(R (R Z7786 u64 64) u128 128),Z1118,Z1118⟩,Z2080,Z3456,(R (R Z5043 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5086,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1164,(R (R Z7848 u64 64) u128 128),Z1164,Z1164⟩,(R Z2212 u59 59),Z3614⟩,⟨⟨(R Z275 u78 78),(R (R Z5801 u107 107) u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,Z1500,Z2485,Z3882⟩,⟨⟨(R u68 Z577 68),Z7072,(R u68 Z577 68),(R u68 Z577 68)⟩,Z1789,(R u53 Z2759 53),Z4406⟩,⟨⟨(R Z942 u27 27),(R (R Z7485 u64 64) u128 128),(R Z942 u27 27),(R Z942 u27 27)⟩,Z1995,(R Z3179 u64 64),(R (R Z4975 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5228,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1205,(R (R Z2293 u107 107) u124 124),Z3710⟩,⟨⟨(R u4 Z339 4),Z6769,(R u4 Z339 4),(R u4 Z339 4)⟩,(R u14 Z1519 14),Z2581,(R (R Z4080 u15 15) u79 79)⟩,⟨⟨(R u14 Z654 14),(R (R Z7151 u64 64) u128 128),(R u14 Z654 14),(R u14 Z654 14)⟩,(R u4 Z1838 4),Z2806,(R Z4674 u115 115)⟩,⟨⟨(R u68 Z1004 68),Z7656,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2027,Z3319,(R (R Z5005 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5379 u106 106) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1326,Z2365,Z3782⟩,⟨⟨(R u68 Z377 68),(R (R Z6873 u64 64) u128 128),(R u68 Z377 68),(R u68 Z377 68)⟩,(R (R (R Z1603 u79 79) u96 96) u127 127),Z2675,(R (R (R Z4112 u15 15) u79 79) u124 124)⟩,⟨⟨(R u14 Z670 14),Z7303,(R u14 Z670 14),(R u14 Z670 14)⟩,(R u117 Z1909 117),(R Z2881 u64 64),(R (R Z4915 u15 15) u79 79)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7731 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2061,Z3390,(R (R (R Z5023 u15 15) u79 79) u107 107)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5653 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,(R Z1418 u27 27),Z2454,Z3859⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z7000 u64 64) u128 128),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u65 Z1689 65),(R u53 Z2732 53),(R Z4178 u124 124)⟩,⟨⟨(R u1 Z814 1),Z7418,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1963,(R u57 Z2947 57),(R (R (R Z4936 u15 15) u79 79) u127 127)⟩,⟨⟨Z1124,(R (R Z7796 u64 64) u128 128),Z1124,Z1124⟩,Z2140,Z3501,(R (R (R Z5047 u15 15) u79 79) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5135 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1177,Z2245,Z3635⟩,⟨⟨(R Z280 u78 78),(R (R Z6685 u64 64) u128 128),(R Z280 u78 78),(R Z280 u78 78)⟩,(R u32 Z1504 32),Z2493,(R (R Z4052 u15 15) u79 79)⟩,⟨⟨(R u68 Z586 68),(R (R Z7094 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,(R (R Z1815 u107 107) u115 115),(R u53 Z2763 53),(R Z4494 u115 115)⟩,⟨⟨(R u4 Z973 4),(R (R Z7521 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2008,Z3183,(R (R Z4991 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5299,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R Z1230 u96 96),(R u109 Z2330 109),Z3727⟩,⟨⟨(R u4 Z346 4),(R (R Z6792 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1535,(R (R Z2607 u113 113) u122 122),(R (R (R Z4088 u15 15) u79 79) u107 107)⟩,⟨⟨(R u14 Z658 14),(R (R Z7171 u64 64) u128 128),(R u14 Z658 14),(R u14 Z658 14)⟩,(R u68 Z1854 68),(R u53 Z2810 53),(R Z4694 u115 115)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7677 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2032,Z3341,(R (R (R Z5009 u15 15) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5399,(R u68 Z163 68),(R u68 Z163 68)⟩,(R (R Z1337 u89 89) u122 122),(R u109 Z2376 109),Z3799⟩,⟨⟨(R u1 Z389 1),(R (R Z6883 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 Z1611 32),Z2692,(R (R (R Z4117 u15 15) u79 79) u127 127)⟩,⟨⟨(R u14 Z676 14),(R (R Z7342 u64 64) u128 128),(R u14 Z676 14),(R u14 Z676 14)⟩,Z1924,Z2901,(R (R Z4919 u15 15) u79 79)⟩,⟨⟨Z1100,(R (R Z7753 u64 64) u128 128),Z1100,Z1100⟩,Z2066,Z3417,(R (R (R Z5027 u15 15) u79 79) u107 107)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5669 u106 106) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1469,Z2461,Z3863⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R Z7021 u64 64) u128 128),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,Z1729,(R u117 Z2740 117),Z4258⟩,⟨⟨Z879,Z7430,Z879,Z879⟩,Z1970,(R u57 Z2951 57),(R (R (R Z4947 u15 15) u79 79) u115 115)⟩,⟨⟨Z1128,(R (R Z7811 u64 64) u128 128),Z1128,Z1128⟩,Z2151,Z3530,(R (R (R Z5051 u15 15) u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5158 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1181,Z2254,Z3674⟩,⟨⟨(R Z306 u15 15),Z6736,(R Z306 u15 15),(R Z306 u15 15)⟩,(R u32 Z1511 32),(R Z2503 u128 128),(R (R Z4060 u15 15) u79 79)⟩,⟨⟨(R u68 Z592 68),(R (R Z7117 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u4 Z1825 4),(R u117 Z2783 117),(R Z4534 u115 115)⟩,⟨⟨(R u4 Z982 4),(R (R Z7587 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2013,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z4996 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5308,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R Z1234 u96 96),(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3757⟩,⟨⟨(R u4 Z353 4),Z6825,(R u4 Z353 4),(R u4 Z353 4)⟩,(R (R Z1550 u78 78) u96 96),Z2623,(R (R Z4100 u15 15) u79 79)⟩,⟨⟨(R u14 Z662 14),Z7197,(R u14 Z662 14),(R u14 Z662 14)⟩,(R u68 Z1862 68),(R u53 Z2821 53),(R (R Z4904 u15 15) u79 79)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7687 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2042,Z3357,(R (R (R Z5014 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z5525,(R u68 Z167 68),(R u68 Z167 68)⟩,(R u123 (R u91 Z1374 91) 123),(R (R Z2400 u78 78) u106 106),Z3827⟩,⟨⟨(R u65 Z424 65),Z6941,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u32 Z1618 32),(R (R Z2716 u115 115) u124 124),Z4124⟩,⟨⟨(R u32 (R u14 Z774 14) 32),(R (R Z7361 u64 64) u128 128),(R u32 (R u14 Z774 14) 32),(R u32 (R u14 Z774 14) 32)⟩,Z1942,(R Z2909 u128 128),(R (R Z4926 u15 15) u79 79)⟩,⟨⟨Z1110,(R (R Z7767 u64 64) u128 128),Z1110,Z1110⟩,Z2076,Z3427,(R (R (R Z5039 u15 15) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5737 u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,Z1476,Z2469,Z3874⟩,⟨⟨(R u4 Z554 4),(R (R Z7052 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R Z1760 u106 106),(R u117 Z2751 117),Z4290⟩,⟨⟨Z908,Z7448,Z908,Z908⟩,Z1974,Z3072,(R (R (R Z4951 u15 15) u79 79) u127 127)⟩,⟨⟨Z1137,(R (R Z7831 u64 64) u128 128),Z1137,Z1137⟩,Z2161,Z3566,(R (R (R (R Z5055 u15 15) u79 79) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5074,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1158,Z7843,Z1158,Z1158⟩,Z2198,Z3593⟩,⟨⟨(R u14 Z248 14),(R (R Z5797 u107 107) u115 115),(R u14 Z248 14),(R u14 Z248 14)⟩,(R Z1497 u125 125),Z2481,Z3879⟩,⟨⟨(R u4 Z564 4),Z7064,(R u4 Z564 4),(R u4 Z564 4)⟩,Z1765,(R u53 Z2756 53),Z4378⟩,⟨⟨Z917,(R (R Z7467 u64 64) u128 128),Z917,Z917⟩,Z1982,(R u57 (R u53 Z3116 53) 57),(R (R Z4972 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5189 u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u32 Z1191 32),(R (R Z2290 u106 106) u107 107),Z3691⟩,⟨⟨(R Z333 u79 79),(R (R Z6763 u64 64) u128 128),(R Z333 u79 79),(R Z333 u79 79)⟩,(R u32 (R u14 Z1516 14) 32),(R u57 (R u53 Z2518 53) 57),(R (R Z4077 u15 15) u79 79)⟩,⟨⟨(R u109 Z645 109),(R (R Z7136 u64 64) u128 128),(R u109 Z645 109),(R u109 Z645 109)⟩,(R u4 Z1834 4),(R u117 Z2788 117),(R (R Z4578 u106 106) u124 124)⟩,⟨⟨(R u4 Z990 4),(R (R Z7642 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2024,(R (R Z3233 u59 59) u64 64),(R (R (R Z5001 u15 15) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z5359,(R u4 Z153 4),(R u4 Z153 4)⟩,Z1302,(R u14 Z2361 14),Z3776⟩,⟨⟨(R u68 Z371 68),(R (R Z6855 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u32 Z1562 32),Z2667,(R (R (R Z4109 u15 15) u79 79) u124 124)⟩,⟨⟨(R u14 Z667 14),Z7270,(R u14 Z667 14),(R u14 Z667 14)⟩,(R u117 Z1903 117),Z2859,(R (R (R Z4911 u15 15) u79 79) u106 106)⟩,⟨⟨(R u117 Z1059 117),(R (R Z7722 u64 64) u128 128),(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2056,Z3385,(R (R (R Z5019 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5568,(R u68 Z172 68),(R u68 Z172 68)⟩,(R u91 (R Z1388 u89 89) 91),(R (R Z2423 u15 15) u45 45),Z3837⟩,⟨⟨(R Z487 u78 78),Z6978,(R Z487 u78 78),(R Z487 u78 78)⟩,(R (R u32 Z1630 32) u64 64),(R u53 Z2725 53),Z4166⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z7396 u64 64) u128 128),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,Z1951,(R u57 Z2926 57),(R (R Z4933 u15 15) u79 79)⟩,⟨⟨Z1119,(R (R Z7790 u64 64) u128 128),Z1119,Z1119⟩,Z2081,Z3488,(R (R (R Z5044 u15 15) u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5105 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1165,(R (R Z7851 u64 64) u128 128),Z1165,Z1165⟩,(R Z2213 u59 59),Z3619⟩,⟨⟨(R Z276 u78 78),(R Z5849 u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,(R u32 Z1501 32),Z2487,Z3883⟩,⟨⟨(R u68 Z580 68),Z7078,(R u68 Z580 68),(R u68 Z580 68)⟩,Z1790,(R u53 Z2760 53),(R Z4410 u124 124)⟩,⟨⟨(R u91 Z954 91),(R (R Z7487 u64 64) u128 128),(R u91 Z954 91),(R u91 Z954 91)⟩,Z1998,(R Z3180 u64 64),(R (R (R Z4976 u15 15) u79 79) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5233,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1212,(R (R Z2294 u106 106) u124 124),Z3713⟩,⟨⟨(R u4 Z340 4),(R (R Z6778 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u14 Z1520 14),Z2582,(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨(R u14 Z655 14),(R (R Z7162 u64 64) u128 128),(R u14 Z655 14),(R u14 Z655 14)⟩,(R u68 Z1848 68),(R u53 Z2807 53),Z4678⟩,⟨⟨(R u68 Z1006 68),(R (R Z7659 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2028,Z3331,(R (R Z5006 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5383 u107 107),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1328,(R u14 Z2366 14),Z3784⟩,⟨⟨(R u68 Z378 68),(R (R Z6877 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u32 Z1607 32),Z2677,(R (R Z4113 u15 15) u79 79)⟩,⟨⟨(R u14 Z671 14),(R (R Z7306 u64 64) u128 128),(R u14 Z671 14),(R u14 Z671 14)⟩,(R u117 (R u109 Z1911 109) 117),(R Z2883 u64 64),(R (R (R Z4916 u15 15) u79 79) u115 115)⟩,⟨⟨(R u117 Z1069 117),(R (R Z7732 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2062,Z3412,(R (R (R (R Z5024 u15 15) u79 79) u107 107) u115 115)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5660 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u91 Z1423 91),Z2455,Z3860⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z7005,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u65 Z1692 65),(R u53 Z2735 53),Z4182⟩,⟨⟨(R u1 Z825 1),(R (R Z7422 u64 64) u128 128),(R u1 Z825 1),(R u1 Z825 1)⟩,Z1965,(R u57 Z2948 57),(R (R Z4940 u15 15) u79 79)⟩,⟨⟨Z1125,Z7801,Z1125,Z1125⟩,Z2145,Z3503,(R (R (R (R Z5048 u15 15) u79 79) u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5153 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1178,Z2246,Z3645⟩,⟨⟨(R Z302 u15 15),(R (R Z6730 u64 64) u128 128),(R Z302 u15 15),(R Z302 u15 15)⟩,Z1507,Z2495,(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R u68 Z587 68),(R (R Z7106 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,(R (R Z1816 u107 107) u115 115),(R u117 Z2780 117),Z4498⟩,⟨⟨(R u4 Z976 4),(R (R Z7530 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2010,Z3204,(R (R (R Z4992 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5300 u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1231,(R (R u109 (R Z2342 u105 105) 109) u125 125),Z3729⟩,⟨⟨(R u4 Z347 4),(R (R Z6805 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,Z1544,(R (R Z2608 u113 113) u122 122),(R (R Z4094 u15 15) u79 79)⟩,⟨⟨(R u14 Z659 14),(R (R Z7172 u64 64) u128 128),(R u14 Z659 14),(R u14 Z659 14)⟩,(R u68 Z1857 68),(R u53 Z2817 53),(R (R Z4698 u115 115) u124 124)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7681 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2033,Z3351,(R (R Z5010 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5401,(R u68 Z164 68),(R u68 Z164 68)⟩,(R (R Z1338 u89 89) u122 122),(R u109 Z2377 109),Z3806⟩,⟨⟨(R u1 Z398 1),(R (R Z6900 u64 64) u128 128),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u32 Z1612 32),(R (R Z2713 u115 115) u124 124),(R (R (R Z4118 u15 15) u79 79) u127 127)⟩,⟨⟨(R u14 Z677 14),(R (R Z7352 u64 64) u128 128),(R u14 Z677 14),(R u14 Z677 14)⟩,Z1935,Z2904,(R (R (R Z4920 u15 15) u79 79) u127 127)⟩,⟨⟨Z1101,(R (R Z7758 u64 64) u128 128),Z1101,Z1101⟩,Z2070,Z3422,(R (R (R (R Z5028 u15 15) u79 79) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5691,(R u65 Z207 65),(R u65 Z207 65)⟩,Z1470,Z2463,Z3866⟩,⟨⟨Z546,(R (R Z7026 u64 64) u128 128),Z546,Z546⟩,Z1734,(R u117 Z2741 117),Z4266⟩,⟨⟨Z882,(R (R Z7433 u64 64) u128 128),Z882,Z882⟩,Z1971,(R u57 Z2952 57),(R (R Z4948 u15 15) u79 79)⟩,⟨⟨Z1129,(R (R Z7814 u64 64) u128 128),Z1129,Z1129⟩,Z2154,Z3531,(R (R Z5052 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5164 u107 107) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,Z2256,Z3675⟩,⟨⟨(R Z328 u79 79),Z6738,(R Z328 u79 79),(R Z328 u79 79)⟩,(R u32 (R u14 Z1512 14) 32),(R Z2504 u128 128),(R (R Z4068 u15 15) u79 79)⟩,⟨⟨Z595,Z7126,Z595,Z595⟩,(R u4 Z1827 4),(R u117 Z2784 117),(R Z4562 u106 106)⟩,⟨⟨(R u4 Z984 4),(R (R Z7596 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2014,(R (R Z3208 u125 125) u128 128),(R (R (R Z4997 u15 15) u79 79) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5309 u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u57 Z1242 57),(R (R u109 (R Z2347 u105 105) 109) u125 125),Z3758⟩,⟨⟨(R u68 Z361 68),(R (R Z6828 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R (R Z1552 u78 78) u96 96),(R Z2634 u59 59),(R (R (R Z4102 u15 15) u79 79) u115 115)⟩,⟨⟨(R u14 Z663 14),(R (R Z7201 u64 64) u128 128),(R u14 Z663 14),(R u14 Z663 14)⟩,(R u68 Z1863 68),(R u117 Z2835 117),(R (R Z4905 u15 15) u79 79)⟩,⟨⟨(R u53 Z1032 53),(R (R Z7696 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2044,Z3359,(R (R (R Z5015 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5528,(R u68 Z168 68),(R u68 Z168 68)⟩,(R u123 (R u91 Z1376 91) 123),Z2401,Z3828⟩,⟨⟨Z440,(R (R Z6945 u64 64) u128 128),Z440,Z440⟩,(R u32 Z1620 32),(R (R Z2717 u115 115) u124 124),Z4126⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z7369 u64 64) u128 128),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,Z1945,(R Z2910 u128 128),(R (R (R Z4927 u15 15) u79 79) u106 106)⟩,⟨⟨Z1114,(R (R Z7768 u64 64) u128 128),Z1114,Z1114⟩,Z2077,Z3428,(R (R Z5040 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5746 u115 115) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,Z1481,Z2472,Z3875⟩,⟨⟨(R u4 Z555 4),Z7053,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1761,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4298⟩,⟨⟨Z911,Z7449,Z911,Z911⟩,Z1975,(R (R Z3073 u59 59) u64 64),(R (R Z4967 u15 15) u79 79)⟩,⟨⟨Z1146,(R (R Z7836 u64 64) u128 128),Z1146,Z1146⟩,Z2162,Z3570,(R (R (R Z5056 u15 15) u79 79) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5081,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1161,(R (R Z7845 u64 64) u128 128),Z1161,Z1161⟩,Z2207,Z3594⟩,⟨⟨Z251,(R Z5798 u107 107),Z251,Z251⟩,(R (R Z1498 u89 89) u125 125),Z2482,Z3880⟩,⟨⟨(R u4 Z566 4),(R (R Z7067 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1782,(R u53 Z2757 53),(R Z4382 u106 106)⟩,⟨⟨(R Z938 u27 27),(R (R Z7478 u64 64) u128 128),(R Z938 u27 27),(R Z938 u27 27)⟩,Z1984,(R u57 (R u53 Z3123 53) 57),(R (R Z4973 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5191 u124 124) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u32 Z1197 32),(R (R (R Z2291 u106 106) u107 107) u124 124),Z3692⟩,⟨⟨Z334,Z6764,Z334,Z334⟩,(R u14 Z1517 14),Z2560,(R (R Z4078 u15 15) u79 79)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z7144 u64 64) u128 128),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R u4 Z1836 4),(R u117 Z2789 117),(R Z4582 u106 106)⟩,⟨⟨(R u68 Z999 68),(R (R Z7651 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2025,(R (R Z3234 u59 59) u64 64),(R (R (R Z5002 u15 15) u79 79) u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5366,(R u4 Z154 4),(R u4 Z154 4)⟩,Z1311,(R u14 Z2363 14),Z3778⟩,⟨⟨(R u68 Z372 68),Z6859,(R u68 Z372 68),(R u68 Z372 68)⟩,Z1568,Z2668,(R (R (R Z4110 u15 15) u79 79) u124 124)⟩,⟨⟨(R u14 Z668 14),Z7295,(R u14 Z668 14),(R u14 Z668 14)⟩,(R u117 (R u109 Z1905 109) 117),Z2878,(R (R (R Z4912 u15 15) u79 79) u107 107)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7726 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2058,Z3386,(R (R (R (R Z5020 u15 15) u79 79) u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5570,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1394,(R u109 Z2429 109),Z3854⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z6981 u64 64) u128 128),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R (R u32 Z1632 32) u64 64),(R u53 Z2726 53),(R Z4170 u115 115)⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z7397 u64 64) u128 128),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,Z1954,(R u57 Z2927 57),(R (R (R Z4934 u15 15) u79 79) u124 124)⟩,⟨⟨Z1122,(R (R Z7793 u64 64) u128 128),Z1122,Z1122⟩,Z2082,Z3495,(R (R Z5045 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5108,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1169,(R (R Z7852 u64 64) u128 128),Z1169,Z1169⟩,Z2242,Z3620⟩,⟨⟨Z277,(R Z5852 u127 127),Z277,Z277⟩,(R u32 Z1502 32),Z2489,Z3884⟩,⟨⟨(R u68 Z581 68),(R (R Z7081 u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,(R Z1813 u107 107),(R u53 Z2761 53),Z4414⟩,⟨⟨(R Z966 u115 115),(R (R Z7488 u64 64) u128 128),(R Z966 u115 115),(R Z966 u115 115)⟩,Z2005,(R Z3181 u64 64),(R (R Z4977 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5247,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1224,(R u109 Z2323 109),Z3719⟩,⟨⟨(R u4 Z341 4),Z6781,(R u4 Z341 4),(R u4 Z341 4)⟩,Z1531,Z2585,(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨(R u14 Z656 14),(R (R Z7166 u64 64) u128 128),(R u14 Z656 14),(R u14 Z656 14)⟩,(R u68 Z1851 68),(R u53 Z2808 53),(R Z4682 u124 124)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7666 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2029,Z3333,(R (R (R Z5007 u15 15) u79 79) u115 115)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z5397,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1331,(R u14 Z2367 14),Z3787⟩,⟨⟨(R u68 Z379 68),(R (R Z6880 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,(R u32 Z1608 32),Z2683,(R (R Z4114 u15 15) u79 79)⟩,⟨⟨(R u14 Z672 14),(R (R Z7331 u64 64) u128 128),(R u14 Z672 14),(R u14 Z672 14)⟩,(R u117 Z1913 117),Z2895,(R (R Z4917 u15 15) u79 79)⟩,⟨⟨Z1076,(R (R Z7740 u64 64) u128 128),Z1076,Z1076⟩,Z2064,Z3413,(R (R (R Z5025 u15 15) u79 79) u107 107)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5662 u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,(R (R Z1446 u96 96) u124 124),Z2458,Z3861⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z7008 u64 64) u128 128),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,(R u65 Z1698 65),(R u53 Z2736 53),Z4198⟩,⟨⟨(R u65 Z840 65),Z7424,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1966,(R u57 Z2949 57),(R (R (R Z4943 u15 15) u79 79) u107 107)⟩,⟨⟨Z1126,Z7804,Z1126,Z1126⟩,Z2147,Z3505,(R (R (R Z5049 u15 15) u79 79) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5154 u106 106) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1179,Z2248,Z3647⟩,⟨⟨(R Z303 u15 15),Z6732,(R Z303 u15 15),(R Z303 u15 15)⟩,Z1509,Z2498,(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R u68 Z589 68),Z7108,(R u68 Z589 68),(R u68 Z589 68)⟩,(R (R Z1817 u107 107) u115 115),(R u117 Z2781 117),(R Z4502 u124 124)⟩,⟨⟨(R u4 Z978 4),Z7574,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2011,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z4993 u15 15) u79 79) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5303 u115 115),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R Z1232 u96 96),(R (R u109 (R Z2344 u105 105) 109) u125 125),Z3732⟩,⟨⟨(R u4 Z351 4),(R (R Z6817 u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R (R Z1547 u78 78) u96 96),(R Z2609 u113 113),(R (R Z4096 u15 15) u79 79)⟩,⟨⟨(R u14 Z660 14),(R (R Z7187 u64 64) u128 128),(R u14 Z660 14),(R u14 Z660 14)⟩,(R u68 Z1859 68),(R u53 Z2818 53),Z4714⟩,⟨⟨(R u68 Z1016 68),(R (R Z7684 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2038,Z3353,(R (R (R Z5011 u15 15) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5402 u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,(R (R Z1339 u89 89) u122 122),(R u109 Z2382 109),Z3823⟩,⟨⟨(R u65 Z415 65),(R (R Z6916 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u32 Z1614 32),(R (R Z2714 u115 115) u124 124),(R (R (R Z4119 u15 15) u79 79) u127 127)⟩,⟨⟨Z758,Z7357,Z758,Z758⟩,Z1937,(R Z2906 u128 128),(R (R Z4921 u15 15) u79 79)⟩,⟨⟨Z1103,(R (R Z7762 u64 64) u128 128),Z1103,Z1103⟩,Z2071,Z3424,(R (R Z5036 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5692 u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,Z1471,Z2465,Z3868⟩,⟨⟨(R u4 Z548 4),Z7031,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1735,(R u117 Z2744 117),(R Z4274 u106 106)⟩,⟨⟨Z887,Z7439,Z887,Z887⟩,Z1972,(R u57 Z2953 57),(R (R (R Z4949 u15 15) u79 79) u124 124)⟩,⟨⟨Z1134,(R (R Z7822 u64 64) u128 128),Z1134,Z1134⟩,Z2157,Z3540,(R (R (R Z5053 u15 15) u79 79) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5176,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1183,Z2264,Z3684⟩,⟨⟨(R Z329 u79 79),Z6740,(R Z329 u79 79),(R Z329 u79 79)⟩,(R u32 Z1513 32),(R Z2505 u128 128),(R (R Z4073 u15 15) u79 79)⟩,⟨⟨Z599,(R (R Z7127 u64 64) u128 128),Z599,Z599⟩,(R u4 Z1828 4),(R u117 Z2785 117),(R Z4566 u106 106)⟩,⟨⟨(R u4 Z986 4),Z7601,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2016,(R (R Z3209 u122 122) u125 125),(R (R Z4998 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5338,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,Z1288,Z2348,Z3759⟩,⟨⟨(R u68 Z365 68),(R (R Z6838 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1553,(R Z2635 u59 59),(R (R (R Z4104 u15 15) u79 79) u115 115)⟩,⟨⟨(R u14 Z664 14),(R (R Z7237 u64 64) u128 128),(R u14 Z664 14),(R u14 Z664 14)⟩,(R u68 Z1864 68),(R u117 Z2836 117),(R (R Z4907 u15 15) u79 79)⟩,⟨⟨(R u53 Z1038 53),Z7700,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2052,Z3373,(R (R (R (R Z5016 u15 15) u79 79) u106 106) u115 115)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5535,(R u68 Z169 68),(R u68 Z169 68)⟩,(R u91 Z1384 91),Z2407,Z3829⟩,⟨⟨(R u14 Z453 14),Z6967,(R u14 Z453 14),(R u14 Z453 14)⟩,(R u32 Z1623 32),(R Z2718 u124 124),Z4134⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z7387 u64 64) u128 128),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z1947,(R Z2911 u128 128),(R (R (R Z4928 u15 15) u79 79) u107 107)⟩,⟨⟨Z1115,(R (R Z7775 u64 64) u128 128),Z1115,Z1115⟩,Z2078,Z3430,(R (R (R Z5041 u15 15) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5749 u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1487,(R Z2475 u64 64),Z3876⟩,⟨⟨(R u4 Z560 4),Z7056,(R u4 Z560 4),(R u4 Z560 4)⟩,(R Z1762 u106 106),Z2753,(R Z4302 u124 124)⟩,⟨⟨Z913,(R (R Z7452 u64 64) u128 128),Z913,Z913⟩,Z1976,(R (R Z3074 u59 59) u64 64),(R (R Z4968 u15 15) u79 79)⟩,⟨⟨Z1151,Z7837,Z1151,Z1151⟩,Z2191,Z3586,Z5066⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17087 ok17087)
